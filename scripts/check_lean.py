"""Stage the pinned libraries and compile the archived source in isolation."""

import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
import tempfile
from bisect import bisect_right
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECK_VERSION = "1dc99ac3ee5d1f361f8fa54c94412599ee77486686a3d2d81a822a91e101de71"
LATER_COMMIT = "346d49272c4e75ac2fa3cd7c450eb1425545a6d1"
SUPPLEMENTAL_COMMIT = "c660daf760d1c8aed5f8ff31efbf604df996df5e"
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|public|local|scoped|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma)\s+([^\s(:{\[]+)"
)
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s]+)")
ADMISSION = re.compile(r"(?<![\w.])(?:sorry|admit)(?![\w.])")
AXIOM = re.compile(r"(?<![\w.])axiom\s+(?=[\w«])")
AUDIT = """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.map₂.toList do
    if let .thmInfo _ := info then
      if let some ranges ← findDeclarationRanges? name then
        let sig ← liftTermElabM (PrettyPrinter.ppSignature name)
        let axioms ← collectAxioms name
        logInfo ("RELEASE_AUDIT " ++ Json.compress
          (toJson (name.toString, ranges.range.pos.line, sig.fmt.pretty, axioms.map Name.toString)))
"""


def digest(value):
    return hashlib.sha256(value).hexdigest()


def fallback_decls(code):
    rows = []
    lines = [-1, *(match.start() for match in re.finditer("\n", code))]
    ending = re.compile(r":=|\bwhere\b|\n(?=\S)|[(){}\[\]]")
    for match in DECL.finditer(code):
        depth = 0
        end = match.end()
        for marker in ending.finditer(code, end):
            part = marker.group()
            if depth == 0 and part in (":=", "where", "\n"):
                end = marker.start()
                break
            if part in ("(", "{", "["):
                depth += 1
            elif part in (")", "}", "]"):
                depth = max(0, depth - 1)
        sig = code[match.start():end].strip()
        rows.append((match.group(1), bisect_right(lines, match.start()), sig, None))
    return rows


def offline_env():
    env = os.environ.copy()
    env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="protocol.allow",
               GIT_CONFIG_VALUE_0="never", ELAN_NO_UPDATE_CHECK="1")
    env.pop("LEAN_PATH", None)
    return env


def executable(name):
    found = shutil.which(name)
    if found:
        return found
    default = Path.home() / ".elan" / "bin" / name
    if default.is_file():
        return str(default)
    raise RuntimeError(f"Install {name} through elan before rebuilding.")


def module_sources(oma):
    result = {}
    for folder, lib, prefix in (("statements", "OMAStatements", "S_"),
                                ("reductions", "OMAReductions", "R_")):
        for source in sorted((oma / folder).glob("*.lean")):
            name = re.sub("[^A-Za-z0-9]", "_", source.stem)
            result[f"{lib}.{prefix}{name}"] = source
    return result


def unlink_output(path):
    for target in path.parent.glob(path.name + "*"):
        if target.is_file():
            target.unlink()


# Some libraries only ship the submodules used by Mathlib in its cache.
PROBES = ("Mathlib", "Plausible", "Batteries", "Aesop", "Qq", "ProofWidgets.Util",
          "ImportGraph.Tools", "LeanSearchClient")
ROOTS = {m.split(".")[0] for m in PROBES} | {
    "Lean", "Init", "Std", "Lake", "Cli", "OMAStatements", "OMAReductions",
    "FormalConjectures", "FormalConjecturesUtil", "FormalConjecturesForMathlib",
}


class EnvironmentFailure(RuntimeError):
    pass


def environment_error(message):
    if "failed to create thread" in message.lower():
        return "failed to create thread"
    for match in re.finditer(
        r"unknown module prefix '([^']+)'|object file '([^']+)' of module (\S+) does not exist",
        message
    ):
        prefix, path, module = match.groups()
        if (prefix or module).split(".")[0] in ROOTS or (path and ".lake/" in path):
            return match[0]


def stage(oma, fc, scratch, items, jobs):
    project = scratch / "project"
    project.mkdir(exist_ok=True)
    for entry in fc.iterdir():
        if entry.name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(entry, project / entry.name)
        elif entry.name in ("FormalConjectures", "FormalConjecturesUtil",
                             "FormalConjecturesForMathlib", "FormalConjecturesUtil.lean",
                             "FormalConjecturesForMathlib.lean", "scripts"):
            dest = project / entry.name
            if not dest.exists():
                dest.symlink_to(entry, target_is_directory=entry.is_dir())
    local_lake = project / ".lake"
    local_lake.mkdir(exist_ok=True)
    # Lake can write into its dependencies even during a local build.
    packages = local_lake / "packages"
    if packages.is_symlink():
        packages.unlink()
    if not packages.exists():
        with tempfile.TemporaryDirectory(dir=local_lake) as tmp:
            shutil.copytree(fc / ".lake/packages", Path(tmp) / "copy", symlinks=True)
            (Path(tmp) / "copy").rename(packages)
    config = project / "lakefile.toml"
    contents = config.read_text()
    for lib in ("OMAReductions", "OMAStatements"):
        (project / lib).mkdir(exist_ok=True)
        if f'name = "{lib}"' not in contents:
            contents += (f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
                         'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    config.write_text(contents)
    sources = module_sources(oma)
    # Some attempts targeted a later catalogue. Resolve missing modules
    # transitively from the pinned supplemental tree, never a moving branch.
    supplemental = {}
    for revision in (SUPPLEMENTAL_COMMIT, LATER_COMMIT):
        entries = subprocess.check_output(
            ["git", "-C", str(oma), "ls-tree", "-r", "--name-only", revision,
             "--", "reductions", "statements"], text=True, env=offline_env()
        )
        for entry in entries.splitlines():
            if not entry.endswith(".lean"):
                continue
            prefix = "OMAReductions.R_" if entry.startswith("reductions/") else "OMAStatements.S_"
            module = prefix + re.sub("[^A-Za-z0-9]", "_", Path(entry).stem)
            supplemental.setdefault(module, f"{revision}:{entry}")
    requested = {m for item in items for m in item["imports"]
                 if m in sources or m in supplemental or m.startswith(("FormalConjectures.", "FormalConjecturesUtil.",
                                                 "FormalConjecturesForMathlib."))}
    remaining = list(sorted(requested))
    staged = set()
    while remaining:
        module = remaining.pop()
        if module in staged or (module not in sources and module not in supplemental):
            continue
        staged.add(module)
        dest = project.joinpath(*module.split(".")).with_suffix(".lean")
        if module in sources:
            value = sources[module].read_bytes()
        else:
            value = subprocess.check_output(
                ["git", "-C", str(oma), "show", supplemental[module]],
                env=offline_env(),
            )
        if not dest.exists() or dest.read_bytes() != value:
            dest.write_bytes(value)
        remaining.extend(IMPORT.findall(value.decode("utf-8")))
    env = offline_env()
    lake = executable("lake")
    env["LEAN_NUM_THREADS"] = str(jobs)
    run = subprocess.run([lake, "env", "env", "-0"], cwd=project, env=env,
                         timeout=30, capture_output=True)
    if run.returncode:
        raise EnvironmentFailure("Lake environment failed: " + os.fsdecode(run.stderr + run.stdout))
    env = dict(os.fsdecode(part).split("=", 1) for part in run.stdout.split(b"\0") if part)
    env["LEAN_PATH"] = os.pathsep.join(
        str((project / p).absolute()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    )
    lean = shutil.which("lean", path=env["PATH"]) or executable("lean")
    probe = project / "CheckImports.lean"
    probe.write_text("".join(f"import {m}\n" for m in PROBES))
    test = subprocess.run([lean, "-j1", probe.name], cwd=project, env=env,
                          capture_output=True, text=True, timeout=1200)
    if test.returncode:
        raise EnvironmentFailure("Mathlib package preflight failed: " + test.stdout + test.stderr)
    if requested:
        log = scratch / "dependencies.log"
        with log.open("w") as output:
            build = subprocess.run([lake, "build", *sorted(requested)], cwd=project,
                                   env={**offline_env(), "LEAN_NUM_THREADS": str(jobs)},
                                   stdout=output, stderr=subprocess.STDOUT, timeout=1200)
        if build.returncode:
            details = log.read_text(errors="replace")
            cause = environment_error(details) or details[-1500:]
            raise EnvironmentFailure(f"Dependency staging failed (see {log}): {cause}")
    return project, env, lean


def inspect_output(output, audit_line):
    errors, warnings, lemmas = [], [], []
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            continue
        if not isinstance(message, dict) or "pos" not in message or "data" not in message:
            continue
        pos, data = message["pos"]["line"], message["data"].strip()
        if message["severity"] == "error":
            errors.append((pos, data))
        elif message["severity"] == "warning":
            warnings.append(data)
        elif pos >= audit_line and data.startswith("RELEASE_AUDIT "):
            name, (lineno, (signature, axioms)) = json.loads(data.split(" ", 1)[1])
            lemmas.append((name, lineno, signature, axioms))
    return errors, warnings, sorted(lemmas, key=lambda row: (row[1], row[0]))


def run_lean(project, env, lean, directory, item, output, flags, audited, remaining):
    filename = directory / item["name"]
    text = item["text"]
    if audited:
        text += "\n" + AUDIT
    filename.write_text(text, encoding="utf-8")
    args = [lean, "-j1", "-M131072", "--json", f"--root={directory}", *flags]
    if item["needs_output"]:
        args.extend(("-o", str(output)))
    args.append(str(filename))
    file_env = {**env, "LEAN_PATH": str(directory) + os.pathsep + env["LEAN_PATH"]}
    process = subprocess.run(["timeout", "--kill-after=5", f"{remaining:.3f}", *args], cwd=project,
                             env=file_env, text=True, errors="replace", capture_output=True)
    result = inspect_output(process.stdout, item["text"].count("\n") + 2)
    diagnostics = process.stdout if process.returncode else "\n".join(msg for _, msg in result[0])
    problem = environment_error(process.stderr + "\n" + diagnostics)
    if problem:
        raise EnvironmentFailure(problem)
    return process, result


def check_one(project, env, lean, scratch, item, deps, revision):
    directory = scratch / "checks" / item["group"]
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / (item["name"] + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return compile_source(project, env, lean, directory, item, deps, revision)


def compile_source(project, env, lean, directory, item, deps, revision):
    output = directory / (item["name"][:-5] + ".olean")
    cache = directory / (item["name"] + ".json")
    key_data = [revision, item["digest"], item["strict"],
                [(dep["name"], dep["result"]["key"]) for dep in deps]]
    key = digest(repr(key_data).encode())
    dependency_state = [[dep["result"]["compiled"], dep["result"]["issues"]] for dep in deps]
    try:
        old = json.loads(cache.read_text())
    except (FileNotFoundError, ValueError):
        old = None
    if old is not None and environment_error(old["first"]):
        cache.unlink()
        old = None
    if old is not None:
        missing = re.search(r"object file '([^']+)' of module .* does not exist", old["first"])
        module_now_exists = missing is not None and (project / missing[1]).is_file()
        has_output = not item["needs_output"] or not old["compiled"] or output.exists()
        interrupted = old.get("interrupted", False) or old["first"] in {
            "Lean exited with status -9", "Lean exited with status -15"
        }
        saved_source = directory / item["name"]
        if old["first"] == "20-minute limit reached or process killed" and saved_source.is_file():
            interrupted = cache.stat().st_mtime - saved_source.stat().st_mtime < 1190
        prior_dependencies = old.get("dependency_state")
        dependencies_changed = prior_dependencies is not None and prior_dependencies != dependency_state
        if prior_dependencies is None and deps:
            checked_deps = not any(state[1] for state in dependency_state)
            dependencies_changed = ("imports an unchecked sibling" in old["issues"]) == checked_deps
            if prefix := re.search(r"unknown module prefix '([^']+)'", old["first"]):
                dependencies_changed |= (directory / (prefix[1] + ".olean")).is_file()
        if (old["key"] == key and has_output and not module_now_exists and not interrupted
                and not dependencies_changed):
            return old
    unlink_output(output)
    flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if item["strict"] else []
    deadline = time.monotonic() + 1200
    process, (errors, warnings, lemmas) = run_lean(
        project, env, lean, directory, item, output, flags, True, 1200
    )
    audit_line = item["text"].count("\n") + 2
    source_error = next((message for pos, message in errors if 0 < pos < audit_line), None)
    remaining = deadline - time.monotonic()
    if remaining > 0 and errors and all(pos >= audit_line for pos, _ in errors):
        process, (errors, warnings, _) = run_lean(
            project, env, lean, directory, item, output, flags, False, remaining
        )
    compiled = process.returncode == 0 and not errors
    directives = fallback_decls(item["code"])
    audited_lines = {row[1] for row in lemmas}
    if not compiled:
        lemmas = directives
    elif not lemmas:
        lemmas = directives
    else:
        lemmas.extend(row for row in directives if row[1] not in audited_lines
                      and not any(row[0] == name or name.endswith("." + row[0])
                                  for name, *_ in lemmas))
    axioms = {ax for _, _, _, names in lemmas if names is not None for ax in names}
    admissions = bool(ADMISSION.search(item["code"])) or any("uses 'sorry'" in m for m in warnings)
    native = "Lean.ofReduceBool" in axioms or bool(re.search(r"\bnative_decide\b", item["code"]))
    first = ""
    interrupted = process.returncode in (137, -9, -15) and time.monotonic() < deadline - 1
    if interrupted:
        raise EnvironmentFailure("Lean was stopped before the time limit")
    elif process.returncode in (124, 137):
        first = source_error or "20-minute limit reached"
    elif not compiled:
        first = source_error or (errors[0][1] if errors else (process.stderr or process.stdout).strip())
        first = first or f"Lean exited with status {process.returncode}"
    issues = []
    if first:
        issues.append("fails")
    if admissions:
        issues.append("contains sorry/admit")
    if native:
        issues.append("uses native_decide or Lean.ofReduceBool")
    if axioms - ALLOWED:
        issues.append("axioms outside the allowed set")
    if compiled and any(row[3] is None for row in lemmas):
        issues.append("incomplete axiom report")
    if any(dep["result"]["issues"] for dep in deps):
        issues.append("imports an unchecked sibling")
    result = dict(key=key, compiled=compiled, issues=issues, first=first,
                  interrupted=interrupted, dependency_state=dependency_state,
                  lemmas=lemmas, siblings=[dep["name"] for dep in deps])
    pending = cache.with_suffix(".tmp")
    pending.write_text(json.dumps(result, ensure_ascii=False))
    pending.replace(cache)
    return result


def memory_busy():
    # Leave headroom for the running compilers to grow. Fall back to the
    # requested job count on systems without Linux memory accounting.
    try:
        data = Path("/proc/meminfo").read_text()
    except OSError:
        return False
    values = dict(re.findall(r"^(MemTotal|MemAvailable):\s+(\d+)", data, re.M))
    return int(values.get("MemAvailable", 0)) * 3 < int(values.get("MemTotal", 0))


def verify(oma, fc, scratch, items, revision, jobs):
    for retry in range(4):
        try:
            project, env, lean = stage(oma, fc, scratch, items, jobs)
            break
        except EnvironmentFailure as error:
            if retry == 3 or not environment_error(str(error)):
                raise
            if "failed to create thread" in str(error).lower():
                jobs = max(1, jobs // 2)
            print(f"{error} Retrying staging with {jobs} jobs.", flush=True)
            time.sleep(5 * (retry + 1))
    retries = [0] * len(items)
    names = {(item["group"], item["name"][:-5]): i for i, item in enumerate(items)}
    prereqs = [
        {names[item["group"], m] for m in item["imports"]
         if (item["group"], m) in names}
        for item in items
    ]
    followers = [[] for _ in items]
    for i, deps in enumerate(prereqs):
        for index in deps:
            followers[index].append(i)
    for i, item in enumerate(items):
        item["needs_output"] = bool(followers[i])
    ready = [i for i, deps in enumerate(prereqs) if not deps]
    ready.reverse()
    # Several large developments can each consume tens of GiB. Keep room
    # for independent smaller files and other users of the machine.
    large = {i for i, item in enumerate(items) if len(item["text"]) > 400_000}
    # A process killed early may have been competing for memory. Give
    # interrupted files the machine to themselves on their next try.
    isolated = set()
    blocked = {}
    targets = {item["group"]: i for i, item in enumerate(items) if not item.get("support")}
    completed = set()
    with ThreadPoolExecutor(jobs) as pool:
        active = {}
        while ready or active or len(completed) < len(items):
            if not ready and not active:
                # Cyclic imports cannot be compiled as a group. Run each file
                # once so the compiler supplies its own missing-module error.
                ready = sorted(set(range(len(items))) - completed, reverse=True)
            while ready and len(active) < jobs:
                if active and (memory_busy() or isolated.intersection(active.values())):
                    break
                if active and ready[-1] in isolated:
                    break
                if len(large.intersection(active.values())) >= 4:
                    pos = next((j for j in reversed(range(len(ready)))
                                if ready[j] not in large and ready[j] not in isolated), None)
                    if pos is None:
                        break
                    i = ready.pop(pos)
                else:
                    i = ready.pop()
                if i in completed or i in active.values():
                    continue
                deps = [items[d] for d in sorted(prereqs[i] & completed) if "result" in items[d]]
                item = items[i]
                if item["group"] in blocked:
                    if item.get("support"):
                        completed.add(i)
                        continue
                    # Check the submission even after staging failed. Its
                    # failed prerequisite prevents a stale artifact passing.
                    deps = [blocked[item["group"]]]
                future = pool.submit(check_one, project, env, lean, scratch, item, deps, revision)
                active[future] = i
            completed_futures, _ = wait(active, timeout=15, return_when=FIRST_COMPLETED)
            for future in completed_futures:
                i = active.pop(future)
                try:
                    items[i]["result"] = future.result()
                except EnvironmentFailure as error:
                    if retries[i] >= 3:
                        raise EnvironmentFailure(f"{items[i]['path']}: {error} after three retries") from error
                    if "failed to create thread" in str(error):
                        jobs = max(1, jobs // 2)
                    if "stopped before" in str(error):
                        isolated.add(i)
                    retries[i] += 1
                    print(f"{error}, retry {retries[i]} with {jobs} jobs", flush=True)
                    time.sleep(5 * retries[i])
                    # Let unrelated jobs finish before retrying resource failures.
                    ready.insert(0, i)
                    continue
                item = items[i]
                group = item["group"]
                if item.get("support") and not item["result"]["compiled"] and group not in blocked:
                    # Only additional submissions have private support files.
                    # Never skip a published attempt or submission itself.
                    blocked[group] = item
                    running = set(active.values())
                    completed.update(j for j, other in enumerate(items)
                                     if other.get("support") and other["group"] == group and j not in running)
                    ready.append(targets[group])
                elif not item.get("support") and group in blocked:
                    failed = blocked[group]
                    item["result"]["first"] = failed["name"] + " — " + failed["result"]["first"]
                completed.add(i)
                for child in followers[i]:
                    if prereqs[child] <= completed and child not in completed:
                        ready.append(child)
                if len(completed) % 100 == 0 or len(completed) == len(items):
                    print(f"Lean checks complete: {len(completed)}/{len(items)}", flush=True)
