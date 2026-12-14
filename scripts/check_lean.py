"""Stage the pinned libraries and compile the archived source in isolation."""

import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from bisect import bisect_right
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECK_VERSION = "1dc99ac3ee5d1f361f8fa54c94412599ee77486686a3d2d81a822a91e101de71"
SUPPLEMENTAL_COMMIT = "c660daf760d1c8aed5f8ff31efbf604df996df5e"
SUPPLEMENTAL = {
    f"OMAReductions.R_oeis_a259899_R{step}": f"reductions/oeis-a259899.R{step}.lean"
    for step in (1, 2)
}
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


def stage(oma, fc, scratch, items):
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
    # Keep the package tree available through the existing cache. The release
    # libraries and their artifacts are written into this private project.
    if not (local_lake / "packages").exists():
        (local_lake / "packages").symlink_to(fc / ".lake/packages", target_is_directory=True)
    config = project / "lakefile.toml"
    contents = config.read_text()
    for lib in ("OMAReductions", "OMAStatements"):
        (project / lib).mkdir(exist_ok=True)
        if f'name = "{lib}"' not in contents:
            contents += (f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
                         'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
    config.write_text(contents)
    sources = module_sources(oma)
    needed = {module for item in items for module in item["imports"]}
    for module in sorted(needed & SUPPLEMENTAL.keys() - sources.keys()):
        # These reductions are present on the later local submission bases.
        entry = SUPPLEMENTAL[module]
        raw = subprocess.check_output(
            ["git", "-C", str(oma), "show", f"{SUPPLEMENTAL_COMMIT}:{entry}"],
            env=offline_env(),
        )
        dest = project.joinpath(*module.split(".")).with_suffix(".lean")
        if not dest.exists() or dest.read_bytes() != raw:
            dest.write_bytes(raw)
        sources[module] = dest
    requested = {m for item in items for m in item["imports"]
                 if m in sources or m.startswith(("FormalConjectures.", "FormalConjecturesUtil.",
                                                 "FormalConjecturesForMathlib."))}
    remaining = list(sorted(requested))
    staged = set()
    while remaining:
        module = remaining.pop()
        if module in staged or module not in sources:
            continue
        staged.add(module)
        dest = project.joinpath(*module.split(".")).with_suffix(".lean")
        value = sources[module].read_bytes()
        if not dest.exists() or dest.read_bytes() != value:
            dest.write_bytes(value)
        remaining.extend(IMPORT.findall(value.decode("utf-8")))
    env = offline_env()
    lake = executable("lake")
    if requested:
        log = scratch / "dependencies.log"
        with log.open("w") as output:
            try:
                subprocess.run([lake, "build", *sorted(requested)], cwd=project, env=env,
                               stdout=output, stderr=subprocess.STDOUT, timeout=1200)
            except subprocess.TimeoutExpired:
                print("Dependency staging reached its 20-minute limit.", flush=True)
    run = subprocess.run([lake, "env", "env", "-0"], cwd=project, env=env,
                         timeout=30, capture_output=True, check=True)
    env = dict(os.fsdecode(part).split("=", 1) for part in run.stdout.split(b"\0") if part)
    env["LEAN_PATH"] = os.pathsep.join(
        str((project / p).absolute()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    )
    lean = shutil.which("lean", path=env["PATH"]) or executable("lean")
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
    args = [lean, "-j1", "--json", f"--root={directory}", *flags]
    if item["needs_output"]:
        args.extend(("-o", str(output)))
    args.append(str(filename))
    file_env = {**env, "LEAN_PATH": str(directory) + os.pathsep + env["LEAN_PATH"]}
    process = subprocess.run(["timeout", "--kill-after=5", f"{remaining:.3f}", *args], cwd=project,
                             env=file_env, text=True, errors="replace", capture_output=True)
    result = inspect_output(process.stdout, item["text"].count("\n") + 2)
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
        first = source_error or "Lean was stopped before the 20-minute limit"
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


def verify(oma, fc, scratch, items, revision, jobs):
    project, env, lean = stage(oma, fc, scratch, items)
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
    completed = set()
    with ThreadPoolExecutor(jobs) as pool:
        active = {}
        while ready or active or len(completed) < len(items):
            if not ready and not active:
                # Cyclic imports cannot be compiled as a group. Run each file
                # once so the compiler supplies its own missing-module error.
                ready = sorted(set(range(len(items))) - completed, reverse=True)
            while ready and len(active) < jobs:
                i = ready.pop()
                if i in completed or i in active.values():
                    continue
                deps = [items[d] for d in sorted(prereqs[i] & completed)]
                future = pool.submit(check_one, project, env, lean, scratch, items[i], deps, revision)
                active[future] = i
            completed_futures, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in completed_futures:
                i = active.pop(future)
                items[i]["result"] = future.result()
                completed.add(i)
                for child in followers[i]:
                    if prereqs[child] <= completed and child not in completed:
                        ready.append(child)
                if len(completed) % 100 == 0 or len(completed) == len(items):
                    print(f"Lean checks complete: {len(completed)}/{len(items)}", flush=True)
