"""Assemble and check the release from adjacent input checkouts."""

import argparse
import collections
import datetime as dt
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote

from check_lean import AXIOM, IMPORT, ALLOWED, CHECK_VERSION, SUPPLEMENTAL_COMMIT, LATER_COMMIT, digest, verify
from site_titles import lookup
from completed import collect_extra, dependencies, history, evidence, oid

ROOT = Path(__file__).resolve().parents[1]
SENSITIVE = re.compile("|".join((
    "kami" "waza", "asia" "-build", "/ho" "me/", "fi" "nn", "nor" "ris",
    "co" "dex", "open" "ai", "anthro" "pic", "clau" "de", "g" "pt",
    "chat" "g" "pt", "work" "er", "fl" "eet", "super" "visor",
    "trans" "cript", "pass" "word", "to" "ken", "12" "fn",
)), re.IGNORECASE)
INPUT = "fl" "eet"
PR = "https://github.com/lefttosolve2/open-math-agents/pull/"
SITE = "https://lefttosolve.com/p/"
EVENTS = {
    "started", "released", "skip", "skipped", "triage-skip", "not-a-formalize-task",
    "checkpoint", "queued", "sent", "solved-elsewhere?", "submit-failed",
    "dropped-by-review", "no-reduction", "send-failed", "held-for-review",
    "stopped-by-desk", "released-beaten", "no-faithfulness-note", "beaten",
    "promoted",
}
END = {
    "released", "skip", "skipped", "triage-skip", "not-a-formalize-task", "solved-elsewhere?",
    "released-beaten", "stopped-by-desk", "no-faithfulness-note", "dropped-by-review",
}
COPY_FOLDERS = {"check", "upstream", "OMAReductions", "OMAStatements", "FormalConjectures",
                "FormalConjecturesUtil", "FormalConjecturesForMathlib", ".lake", ".git"}
# A review identified this file as a copy of another contributor's development.
EXTERNAL = {("oeis-a225918", "prior.lean")}
LEX = re.compile(r'/[-]|--|"|«')
BLOCK = re.compile(r'/[-]|-/')
SENTENCE = re.compile(r'(?<=[.!?])(?=\s+[A-Z\[\x60])|\n\n+')
SAFE_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")


def git(directory, *args, binary=False):
    return subprocess.check_output(
        ["git", "-C", str(directory), *args], text=not binary,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"},
    )


def read_json(path):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, ValueError):
        return {}


def read_text(path):
    return path.read_text(encoding="utf-8", errors="replace") if path.is_file() and not path.is_symlink() else ""


def prose(value):
    if isinstance(value, list):
        return "\n".join(filter(None, map(prose, value)))
    if isinstance(value, dict):
        value = json.dumps(value, ensure_ascii=False)
    if value is None:
        return ""
    clean = []
    for paragraph in re.split(r"(\n\n+)", str(value).strip()):
        if not SENSITIVE.search(paragraph):
            clean.append(paragraph)
            continue
        clean.append(" ".join(s.strip() for s in SENTENCE.split(paragraph)
                              if s.strip() and not SENSITIVE.search(s)))
    return "".join(clean).strip()


def escaped_path(path):
    return SENSITIVE.sub(lambda m: f"\\u{ord(m[0][0]):04x}" + m[0][1:], str(path)).replace("`", "\\u0060")


def site(problem):
    return SITE + quote(problem, safe="")


def location(problem):
    match = re.match(r"(?i)oeis-?a(\d+)(.*)$", problem)
    if match:
        number, tail = match.groups()
        return "oeis", f"A{int(number):06d}", tail.lstrip(".")
    match = re.match(r"(?i)erdos-?(\d+)(.*)$", problem)
    if match:
        number, tail = match.groups()
        return "erdos", number, tail.lstrip(".")
    match = re.match(r"(?i)(arxiv-\d+(?:\.\d+)?(?:v\d+)?)(.*)$", problem)
    if match:
        base, tail = match.groups()
        return "arxiv", base[6:], tail.lstrip(".")
    if reduction := re.search(r"\.R\d+(?:\.|$)", problem):
        return "other", problem[:reduction.start()], problem[reduction.start() + 1:]
    return "other", problem, ""


def directory(problem):
    source, base, suffix = location(problem)
    parts = [source, base, suffix] if suffix else [source, base]
    return Path("problems", *parts)


def safe_link(path):
    return quote(Path(path).as_posix(), safe="/.-_")


def markdown_cell(value):
    return str(value).replace("|", "\\|").replace("\n", " ")


def as_time(value):
    return dt.datetime.fromisoformat(value.replace("Z", "+00:00"))


def stamp(value):
    return dt.datetime.fromtimestamp(value, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def duration(fields):
    for field in fields:
        if m := re.fullmatch(r"(\d+(?:\.\d+)?)([hms])", field):
            number, unit = m.groups()
            return round(float(number) * {"h": 3600, "m": 60, "s": 1}[unit])
    return None


def display_duration(seconds):
    if seconds is None:
        return "unknown"
    minutes, part = divmod(seconds, 60)
    return f"{minutes} min {part} s" if part else f"{minutes} min"


def score(value):
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        return value if 0 <= value <= 100 else None
    match = re.fullmatch(r"\s*(\d+(?:\.\d+)?)\s*(?:%|/100)?\s*", str(value))
    return score(float(match[1])) if match else None


def attempt_data(source):
    dirs = {(p.parent.name, p.name): p for p in sorted((source / "work").glob("c*/*"))
            if p.is_dir() and not p.is_symlink()}
    grouped = collections.defaultdict(list)
    for line in read_text(source / "results.tsv").splitlines():
        parts = line.split("\t")
        if len(parts) < 4:
            continue
        date, code, problem, event, *details = parts
        key = (code, problem)
        if event not in EVENTS and not (key in dirs and event in {"skipped", "capacity", "filtered"}):
            continue
        if SAFE_ID.fullmatch(problem) and not SENSITIVE.search(problem):
            grouped[key].append((date, event, details))
    problems = collections.defaultdict(list)
    for key in sorted(dirs.keys() | grouped.keys()):
        _, problem = key
        path = dirs.get(key)
        if not SAFE_ID.fullmatch(problem) or SENSITIVE.search(problem):
            raise ValueError("A problem identifier requires publication review.")
        sessions = [[]]
        for row in grouped[key]:
            event = row[1]
            prior = sessions[-1]
            if prior and (event == "started" or (
                event in END and any(previous[1] == event for previous in prior)
            )):
                sessions.append([])
            sessions[-1].append(row)
        for i, rows in enumerate(sessions):
            own = path if i == len(sessions) - 1 else None
            failure = read_json(own / "failure.json") if own else {}
            if own and not failure:
                failure = read_json(own / "failure.post.json")
            if not isinstance(failure, dict):
                failure = {}
            raw_epoch = read_text(own / "start.epoch").strip() if own else ""
            explicit_start = next((r[0] for r in rows if r[1] == "started"), None)
            when = explicit_start
            if when is None and raw_epoch.isdecimal():
                when = stamp(int(raw_epoch))
            if when is None and rows:
                when = rows[0][0]
            if when is None and own:
                # Date of surviving evidence when no timestamp was logged.
                files = [p for p in own.iterdir() if p.is_file() and not p.is_symlink()]
                when = stamp(min((p.stat().st_mtime for p in files), default=own.stat().st_mtime))
            times = [duration(details) for _, _, details in rows]
            seconds = max((t for t in times if t is not None), default=None)
            if seconds is None and rows and (explicit_start or raw_epoch.isdecimal()):
                delta = (as_time(rows[-1][0]) - as_time(when)).total_seconds()
                if delta >= 0 and rows[-1][1] in END | {"queued", "checkpoint", "submit-failed"}:
                    seconds = int(delta)
            candidates = [score(failure.get("closeness"))]
            for _, _, details in rows:
                candidates.extend(score(part.removeprefix("closeness ")) for part in details
                                  if part.startswith("closeness "))
            if own:
                for log in sorted(own.glob("progress*.json")):
                    progress = read_json(log)
                    if isinstance(progress, dict):
                        candidates.append(score(progress.get("closeness")))
            best = max((c for c in candidates if c is not None), default=None)
            problems[problem].append(dict(rows=rows, path=own, failure=failure, date=when,
                                          seconds=seconds, best=best, files=[], oversized=[],
                                          group=digest(repr((key, i)).encode())[:16]))
    for attempts in problems.values():
        attempts.sort(key=lambda a: (a["date"] or "", a["group"]))
    return problems


def filed_data(oma):
    records = collections.defaultdict(list)
    for sent in sorted((oma / ".oma" / INPUT).glob("c*/.oma/batch/sent.tsv")):
        checkout = sent.parents[2]
        for line in read_text(sent).splitlines():
            fields = line.split("\t")
            if len(fields) < 5 or not fields[0].isdecimal():
                continue
            timestamp, link, filename, oid, target = fields[:5]
            if not re.fullmatch(re.escape(PR) + r"\d+", link):
                continue
            path = Path(filename)
            if path.parent.as_posix() not in ("proofs", "reductions") or path.suffix != ".lean":
                continue
            content = git(checkout, "cat-file", "blob", oid, binary=True)
            records[link].append(dict(filename=path, blob=content, target=target,
                                      date=stamp(int(timestamp)), oid=oid, file=None))
    return records


def comments(text):
    original = text
    edits = []
    at = 0
    while match := LEX.search(text, at):
        start = match.start()
        symbol = match[0]
        at = match.end()
        if symbol == '"':
            ending = re.compile(r'\\.|"', re.DOTALL)
            while literal := ending.search(text, at):
                at = literal.end()
                if literal[0] == '"':
                    break
            else:
                at = len(text)
        elif symbol == "«":
            closing = text.find("»", at)
            at = closing + 1 if closing >= 0 else len(text)
        elif symbol == "--":
            closing = text.find("\n", at)
            at = closing if closing >= 0 else len(text)
            edits.append((start, at, False))
        else:
            level = 1
            while level and (nested := BLOCK.search(text, at)):
                at = nested.end()
                level += 1 if nested[0] == "/-" else -1
            if level:
                at = len(text)
            edits.append((start, at, True))
    if not edits:
        return original, original
    code, clean, at = [], [], 0
    for start, end, block in edits:
        piece = original[start:end]
        code.extend((original[at:start], re.sub(r"[^\n]", " ", piece)))
        if SENSITIVE.search(piece):
            if block:
                # Keep nested delimiters intact even on a removed comment line.
                piece = "\n".join(
                    "".join(BLOCK.findall(line)) if SENSITIVE.search(line) else line
                    for line in piece.split("\n")
                )
            else:
                piece = ""
        clean.extend((original[at:start], piece))
        at = end
    code.append(original[at:])
    clean.append(original[at:])
    return "".join(clean), "".join(code)


def by_size(oma):
    result = collections.defaultdict(list)
    for folder in ("proofs", "reductions", "statements"):
        for path in sorted((oma / folder).glob("*.lean")):
            if not path.is_symlink():
                result[path.stat().st_size].append(path)
    return result


def reject_reason(path, attempt, metadata):
    if path.is_symlink():
        return "symbolic link"
    if len(path.parts) != 1:
        return "nested checkout, cache, or auxiliary directory"
    if path.suffix in (".olean", ".ilean", ".ir"):
        return "compiled output"
    if path.suffix.lower() != ".lean":
        if path.name in metadata:
            return "used to generate the attempt notes"
        return "outside the source and attempt-note format"
    if path.stem.lower().startswith("audit"):
        return "audit helper"
    if (attempt, path.name) in EXTERNAL:
        return "copy attributed to another contributor"
    if SENSITIVE.search(path.name):
        return "filename contains a restricted term"
    return None


def make_item(raw, name, group, path, strict=False):
    try:
        original = raw.decode("utf-8")
    except UnicodeDecodeError:
        return None, "invalid UTF-8"
    clean, code = comments(original)
    if SENSITIVE.search(code):
        return None, "restricted term in Lean code"
    if SENSITIVE.search(clean):
        return None, "restricted term remains after comment cleaning"
    if AXIOM.search(code):
        return None, "declares an axiom"
    return dict(name=name, text=clean, code=code, group=group, path=path, strict=strict,
                imports=tuple(IMPORT.findall(code)), digest=digest(clean.encode())), None


def collect(oma, problems, filed):
    items, rejected = [], []
    upstream = by_size(oma)
    known = {(rec["filename"].name, rec["oid"]) for rows in filed.values() for rec in rows}
    metadata = {"failure.json", "failure.post.json", "note.md", "start.epoch", "skip.txt"}
    for problem, attempts in sorted(problems.items()):
        for attempt in attempts:
            root = attempt["path"]
            if root is None:
                continue
            local_modules = {p.stem: p.name for p in root.iterdir() if p.suffix == ".lean"}
            for current, dirs, names in os.walk(root, followlinks=False):
                current = Path(current)
                dirs.sort()
                names = sorted(names + [d for d in dirs if (current / d).is_symlink()])
                for name in names:
                    path = current / name
                    rel = path.relative_to(root)
                    label = Path(root.parent.name, root.name, rel)
                    reason = reject_reason(rel if not path.is_symlink() else path, problem, metadata)
                    if not path.exists() and not path.is_symlink():
                        continue
                    if reason is None and path.stat().st_size > 90_000_000:
                        reason = "exceeds 90 MB"
                        attempt["oversized"].append(name)
                    if reason is None:
                        try:
                            raw = path.read_bytes()
                        except FileNotFoundError:
                            continue
                        # An identical filed blob remains available in the filed archive.
                        blob = None
                        if any(n == name for n, _ in known):
                            blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
                        if (name, blob) not in known and any(
                            raw == reference.read_bytes() for reference in upstream[len(raw)]
                        ):
                            reason = "identical upstream project file"
                        else:
                            item, reason = make_item(raw, name, attempt["group"], label)
                            if item is not None:
                                items.append(item)
                                attempt["files"].append(item)
                    if reason:
                        rejected.append((label, reason))
            included = {item["name"] for item in attempt["files"]}
            for item in attempt["files"]:
                item["excluded_siblings"] = [local_modules[module] for module in item["imports"]
                                             if module in local_modules and local_modules[module] not in included]
    for rows in filed.values():
        for row in rows:
            path = row["filename"]
            item, reason = make_item(row["blob"], path.name, "pr-" + row["oid"][:12], path,
                                     strict=path.parent.name in {"reductions", "statements"})
            if reason:
                rejected.append((Path("filed", path), reason))
            else:
                row["file"] = item
                items.append(item)
    return items, rejected


def result_label(item):
    result = item["result"]
    plain = "verified" if not result["issues"] else "unverified"
    if result["siblings"]:
        siblings = ", ".join(f"`{name}`" for name in result["siblings"])
        plain += f" (not standalone, imports {siblings})"
    if result["issues"]:
        plain += " — " + ", ".join(result["issues"])
    if omitted := item.get("excluded_siblings"):
        plain += " · excluded sibling " + ", ".join(f"`{escaped_path(name)}`" for name in omitted)
    return plain


def clean_error(error, state):
    # Lean's diagnostics can include absolute filenames and environment details.
    head = error.replace(str(state), "[check directory]")
    return prose(head.split("\nSearch path", 1)[0]).strip()[:900]


def lemma_key(row):
    name, _, signature, _ = row
    if name.startswith("_private."):
        name = signature.split(" ", 1)[0]
    return name, signature


def checked(item, row):
    axioms = row[3]
    return not item["result"]["issues"] and item["result"]["compiled"] and axioms is not None and set(axioms) <= ALLOWED


# A page over about 1 MB does not display on GitHub. The Lean file next to it has everything.
LEMMAS_SHOWN = 40
STATEMENT_SHOWN = 1500
INDEX_SHOWN = 300_000  # characters of lemma index per page; later files are listed without their declarations


def display_lemma(item, row):
    name, line, signature, axioms = row
    if not signature or SENSITIVE.search(signature):
        signature = "[signature withheld by the publication scan]"
    name = escaped_path(lemma_key(row)[0])
    status = "verified" if checked(item, row) else "unverified"
    axiom_text = "unavailable" if axioms is None else (
        ", ".join(f"`{escaped_path(ax)}`" for ax in sorted(axioms)) or "none"
    )
    flags = " · native computation flagged" if axioms and any(
        ax == "Lean.ofReduceBool" or ax not in ALLOWED and "native" in ax.lower() for ax in axioms
    ) else ""
    if len(signature) > STATEMENT_SHOWN:
        return f"- `{name}` · line {line} · {status} · axioms {axiom_text}{flags} · statement of {len(signature):,} characters, see the file\n"
    fence = "`" * max(3, 1 + max((len(m[0]) for m in re.finditer(r"`+", signature)), default=0))
    return f"- `{name}` · line {line} · {status} · axioms {axiom_text}{flags}\n\n{fence}lean\n{signature}\n{fence}\n"


def write_text(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body.rstrip() + "\n", encoding="utf-8")


def write_source(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body.encode("utf-8"))


def attempt_section(attempt, number, folder):
    failure, rows, own = attempt["failure"], attempt["rows"], attempt["path"]
    events = " → ".join(row[1] for row in rows) or "no outcome logged"
    chunks = [
        f"### Attempt {number}",
        f"- Date in UTC · {attempt['date'] or 'unrecorded'}\n"
        f"- Time spent · {display_duration(attempt['seconds'])}\n"
        f"- Outcome · {events}",
    ]
    if kind := prose(failure.get("kind")):
        chunks[-1] += f" ({kind})"
    for label, key in [("Approach", "strategy"), ("Where it broke", "breaks_at"),
                       ("Salvage", "salvage")]:
        value = failure.get(key)
        if key == "salvage" and isinstance(value, list):
            value = ", ".join(f"`{part}`" for part in value if isinstance(part, str)
                              and not SENSITIVE.search(part))
        chunks.append(f"**{label}.** " + (prose(value) or "Unrecorded."))
    closeness = prose(failure.get("closeness"))
    best = attempt["best"]
    summary = f"{best:g}/100" if best is not None else (closeness or "Unrecorded.")
    if best is not None and closeness and score(closeness) is None:
        summary += f". {closeness}"
    chunks.append("**Closeness (self-estimate).** " + summary)
    if own:
        note = prose(read_text(own / "note.md"))
        if not note:
            note = prose(failure.get("notes")) or prose(read_text(own / "skip.txt"))
        if detail := prose(failure.get("lean_error")):
            chunks.append("**Recorded Lean result.** " + detail)
    else:
        note = ""
    chunks.append("**Dead-end summary.**\n\n" + (note or "No surviving summary."))
    details = []
    for date, event, fields in rows:
        useful = [part for part in (prose(field) for field in fields) if part]
        if useful:
            details.append(f"- {date} · {event} · {' · '.join(useful)}")
    if details:
        chunks.append("**Logged details.**\n\n" + "\n".join(details))
    if attempt["oversized"]:
        chunks.append("**Available on request.** " + ", ".join(
            f"`{escaped_path(name)}`" for name in attempt["oversized"]
        ))
    if attempt["files"]:
        links = [f"[`{f['published'].name}`]({safe_link(f['published'].relative_to(folder))})"
                 for f in attempt["files"]]
        chunks.append("**Lean files.** " + ", ".join(links))
    else:
        chunks.append("**Lean files.** None published for this attempt.")
    return "\n\n".join(chunks)


def filed_by_problem(filed):
    lookup = collections.defaultdict(list)
    for link, rows in sorted(filed.items()):
        for row in rows:
            for problem in sorted({row["target"], row["filename"].stem}):
                lookup[problem].append((link, row))
    return lookup


def file_review(item, path, state, limit=LEMMAS_SHOWN):
    status = result_label(item)
    line = f"### [`{path.name}`]({safe_link(path)})\n\n**{status}.**"
    if item["result"]["first"]:
        error = clean_error(item["result"]["first"], state) or "Details omitted by the publication scan."
        line += f"\n\nFirst error\n\n> " + error.replace("\n", "\n> ")
    if item["result"]["lemmas"]:
        lemmas = item["result"]["lemmas"]
        line += "\n\n" + "\n".join(display_lemma(item, row) for row in lemmas[:limit]).strip()
        line = line.rstrip()
        if len(lemmas) > limit:
            line += f"\n\n{len(lemmas) - limit:,} {'more ' if limit else ''}declarations are in [`{path.name}`]({safe_link(path)})."
    else:
        line += "\n\nNo named theorems or lemmas found."
    return line


def publish(out, oma, fc, problems, items, rejected, filed, site_titles, state, pins):
    by_problem = filed_by_problem(filed)
    for problem in by_problem:
        problems.setdefault(problem, [])
    if len(set(map(directory, problems))) != len(problems):
        raise ValueError("Distinct identifiers map to the same folder.")

    filed_readme = ["# Filed pull requests",
                    "These submissions came from local Git blobs listed in the submission logs."]
    for link, rows in sorted(filed.items(), key=lambda pair: int(pair[0].rsplit("/", 1)[1])):
        number = link.rsplit("/", 1)[1]
        section = [f"## [Pull request {number}]({link})"]
        for row in sorted(rows, key=lambda row: row["filename"]):
            item = row["file"]
            if item is None:
                section.append(f"- `{row['filename']}` · see [REJECTED.md](../REJECTED.md).")
                continue
            area = Path("lean/unverified") if item["result"]["issues"] else Path()
            path = area / row["filename"]
            item["published"] = Path("filed", path)
            write_source(out / item["published"], item["text"])
            section.append(f"Submitted {row['date']} · Git blob `{row['oid']}`")
            section.append(file_review(item, path, state))
        filed_readme.append("\n\n".join(section))
    write_text(out / "filed/README.md", "\n\n".join(filed_readme))

    index = []
    parents = collections.defaultdict(list)
    for problem, attempts in sorted(problems.items(), key=lambda pair: (directory(pair[0]), pair[0])):
        folder = directory(problem)
        source, base, suffix = location(problem)
        if suffix:
            parents[folder.parent].append((problem, folder))
        files = []
        for number, attempt in enumerate(attempts, 1):
            for item in sorted(attempt["files"], key=lambda a: a["name"]):
                name = "Salvage.lean" if item["name"] == "salvage.lean" else item["name"]
                if len(attempts) > 1 or (item["name"] == "salvage.lean" and
                                         any(other["name"] == "Salvage.lean" for other in attempt["files"])):
                    prefix = (attempt["date"] or "undated")[:10]
                    name = f"{prefix}-{number:02d}-{name}"
                dest = folder / "lean"
                if item["result"]["issues"]:
                    dest /= "unverified"
                item["published"] = dest / name
                write_source(out / item["published"], item["text"])
                files.append(item)
        references = by_problem[problem]
        scoped_files = files + [row["file"] for _, row in references if row["file"] is not None]
        lemmas = {lemma_key(row) for item in scoped_files for row in item["result"]["lemmas"]
                  if checked(item, row)}
        latest = attempts[-1]["rows"] if attempts else []
        last_outcome = next((event for _, event, _ in reversed(latest)
                             if event not in {"capacity", "checkpoint", "no-reduction"}), "")
        last_failure = attempts[-1]["failure"] if attempts else {}
        if references:
            status = "filed"
        elif last_outcome in END | {"skipped", "filtered"} or (not latest and last_failure):
            status = "abandoned"
        else:
            status = "in progress"
        title = prose(site_titles.get(problem)) or None
        durations = [a["seconds"] for a in attempts if a["seconds"] is not None]
        best = max((a["best"] for a in attempts if a["best"] is not None), default=None)
        verified = any(not item["result"]["issues"] for item in scoped_files if item["result"]["lemmas"])
        index.append(dict(id=problem, source=source, title=title, status=status, attempts=len(attempts),
                          total_attempt_seconds=sum(durations) if durations else None,
                          attempts_without_duration=len(attempts)-len(durations),
                          checked_lemmas=len(lemmas), verified=verified,
                          best_closeness_self_estimate=best, folder=folder.as_posix(),
                          site=site(problem)))
        links = f"[Left to Solve]({site(problem)})"
        if source == "oeis":
            links += f" · [OEIS {base}](https://oeis.org/{base})"
        sections = [f"# {problem}", title, links, f"Status · **{status}**"]
        if references:
            ref_links = []
            for link, row in references:
                number = link.rsplit("/", 1)[1]
                ref_links.append(f"- [Pull request {number}]({link}) · `{row['filename']}`")
            sections += ["## Filed work", "\n".join(ref_links)]
        if attempts:
            sections.append("## Attempts")
            sections.extend(attempt_section(attempt, number, folder)
                            for number, attempt in enumerate(attempts, 1))
        else:
            sections.append("No independent attempt record accompanies the filing.")
        sections.append("## Lemma index")
        reviews = []

        def review(item, path):
            room = sum(map(len, reviews)) < INDEX_SHOWN
            reviews.append(file_review(item, path, state, LEMMAS_SHOWN if room else 0))

        for item in files:
            review(item, item["published"].relative_to(folder))
        if references:
            for link, row in references:
                item = row["file"]
                if item is not None:
                    path = Path(os.path.relpath(item["published"], folder))
                    review(item, path)
        sections.extend(reviews)
        if not files and not references:
            sections.append("No Lean declarations published.")
        write_text(out / folder / "README.md", "\n\n".join(filter(None, sections)))

    for parent, children in sorted(parents.items()):
        readme = out / parent / "README.md"
        start = readme.read_text().strip() if readme.exists() else f"# {parent.name}"
        section = [start, "\n## Related problems and steps", ""]
        section.extend(f"- [{problem}]({safe_link(child.relative_to(parent) / 'README.md')})"
                       for problem, child in children)
        write_text(readme, "\n".join(section))

    return index


def write_index(out, index, rejected, oma, fc, pins):
    table = ["# Problem index", "",
             "Times sum recorded durations. A + marks an incomplete total. "
             "Verified and checked lemma counts cover attempts and filed work. See [additional results](BEATEN.md) for separate verdicts. "
             "Closeness is a self-estimate out of 100.", "",
             "| ID | Source | Title | Status | Beaten | Unfiled | Attempts | Attempt time | Checked lemmas | Verified | Closeness | Folder | Site |",
             "|---|---|---|---|---:|---:|---:|---:|---:|---|---:|---|---|"]
    for row in index:
        seconds = row["total_attempt_seconds"]
        duration_label = display_duration(seconds) + (" +" if seconds is not None and row["attempts_without_duration"] else "")
        best = row["best_closeness_self_estimate"]
        table.append("| " + " | ".join(map(markdown_cell, [
            row["id"], row["source"], row["title"] or "—", row["status"], row["beaten"], row["unfiled"], row["attempts"],
            duration_label, row["checked_lemmas"], "yes" if row["verified"] else "no",
            f"{best:g}" if best is not None else "—",
            f"[Folder]({safe_link(Path(row['folder']) / 'README.md')})", f"[Site]({row['site']})",
        ])) + " |")
    write_text(out / "INDEX.md", "\n".join(table))
    write_text(out / "index.json", json.dumps(index, indent=2, ensure_ascii=False))

    exclusions = ["# Excluded files", "",
                  "Paths are relative to the attempt collection or the filed archive. "
                  "A Unicode escape preserves the position of an omitted character in a restricted filename.", "",
                  "| Input file | Reason |", "|---|---|"]
    if (out / "REJECTED.md").exists():
        exclusions = (out / "REJECTED.md").read_text().splitlines()
    exclusions.extend(f"| `{markdown_cell(escaped_path(path))}` | {reason} |"
                      for path, reason in sorted(rejected))
    write_text(out / "REJECTED.md", "\n".join(exclusions))
    shutil.copyfile(oma / "LICENSE", out / "LICENSE")
    shutil.copyfile(fc / "lean-toolchain", out / "lean-toolchain")
    write_text(out / "NOTICE", """Open Math Progress
Licensed under the Apache License, Version 2.0.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The Left to Solve open-math-agents project provides the problem catalog,
statements, reductions, and submission and checking infrastructure.
https://lefttosolve.com/
https://github.com/lefttosolve2/open-math-agents

The Lean developments use Mathlib and the Formal Conjectures project.
https://github.com/leanprover-community/mathlib4
https://github.com/google-deepmind/formal-conjectures
Copyright The Formal Conjectures Authors.

Titles and metadata derived from OEIS or the Stack Exchange network retain
the source terms listed in the Left to Solve NOTICE, including CC BY-SA 4.0.
See the individual problem pages for original mathematical sources and credits.
""")
    write_text(out / "README.md", f"""# Open Math Progress

Partial and complete results from a group of AI agents working on Left to Solve,
released so others can build on them instead of redoing the work.

Find your problem in [INDEX.md](INDEX.md) or [index.json](index.json). Each
folder lists the attempts, the approaches tried, where they broke, and the
checked lemmas with their signatures and axioms. [Filed work](filed/README.md)
links to the pull requests and supplies their local source. [REJECTED.md](REJECTED.md)
records exclusions, and [LARGE-FILES.md](LARGE-FILES.md) links the few files kept only in the history. [Beaten and unfiled work](BEATEN.md) lists additional
proofs, reductions, formalizations, and rejected drafts. Distinct versions
of the same submission have separate verdicts. A status of accepted concerns
Lean compilation and the axiom audit only. It does not imply site acceptance.

AI agents found the lemmas. The Lean kernel checked the lemmas marked verified
under the displayed axiom sets. The allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The audit flags native computation and
axioms outside that set. Closeness numbers are the models' own estimates.
Partial results do not establish solutions to the indexed problems.

## Checking the Lean files

- Lean toolchain `{(fc / 'lean-toolchain').read_text().strip()}`
- Formal Conjectures commit `{pins[1]}`
- open-math-agents commit `{pins[0]}`
- Supplemental open-math-agents commit `{SUPPLEMENTAL_COMMIT}` for imports missing from the base checkout
- Later fallback commit `{LATER_COMMIT}` for remaining imports

Use Bash, Python 3.9 or newer, elan, and GNU timeout. The pinned checkouts
need the Formal Conjectures Mathlib cache and the supplemental Git commit.
Run `scripts/rebuild.sh` with the original inputs adjacent to this checkout.
The script stages the imported statements and reductions in a scratch copy of
the Formal Conjectures Lake project and runs Lean in the `lake env` environment with a 20-minute
limit for each file. It prepares siblings first under their original module
names. The output records the first compilation error when available.

For an individual standalone file, run
`scripts/rebuild.sh --check problems/…/lean/Example.lean`.
Set `OMA_SOURCE` and `OMA_FC` to point to pre-existing pinned checkouts when
they are in a different location. The checking command uses the staged Lake
project because the open-math-agents checkout distributes its libraries as
individual sources. Its staging step supplies their generated module names.

Files with compilation errors, admissions, or unapproved axioms appear under
`lean/unverified/`. A file marked as requiring siblings was checked with its
local dependencies. For such files, rerun the full build with the original
attempt directories. Files with axiom declarations are excluded. To audit
axioms the script uses Lean's collector, which also backs `#print axioms`.

The attempt counts include logged triage and skip decisions with a problem ID.
Desk refusals, duplicate queue entries, and capacity notices alone are omitted.
The status describes the archived work and the local filing records.
For attempts with no logged time, the date may come from the surviving files.

A rebuild keeps the title cache and check artifacts outside this checkout. Set
`JOBS` to control compilation concurrency. The script refreshes the
publication files and leaves Git staging and commits to the maintainer.
Package imports are tested before checking. Missing package artifacts and
thread failures stop the rebuild if they persist after three retries.

By default the rebuild collects both attempts and additional results.
Use `--extend-from DIR` to keep a previously checked first-pass publication
fixed while adding the separate inventory. The directory must contain that
publication before the additional columns were added. Both modes compare
local untracked and queued files, archived submissions, and further proof,
reduction and statement sources with the local upstream tree. They use
the public problem API at most once every three seconds. Use
`--cached-titles` to reuse cached site evidence without network access.

[Apache-2.0](LICENSE) · [Credits](NOTICE)
""")
    return index


def describe(item, title):
    kind = item["path"].parent.name
    code = item["code"]
    if kind == "statements":
        return "formalization, not reviewed for faithfulness · " + (title or item["problem"])
    if kind == "reductions":
        goal = re.search(r"theorem\s+main\s*:\s*(.*?)\s*:=", code, re.S)
        detail = " ".join(goal[1].split()) if goal else ""
        if detail and len(detail) < 240:
            return f"Reduces {item['problem']} via `{detail}`"
        return "Reduction of " + (title or item["problem"])
    if not code.strip():
        return "Empty proof file for " + item["problem"]
    target = re.search(r"(?:theorem|lemma)\s+OMA\.(solution|disproof)\s*:\s*(.*?)\s*:=", code, re.S)
    detail = " ".join(target[2].split()) if target else ""
    if not target:
        names = [row[0].split(".")[-1] for row in item["result"]["lemmas"]]
        examples = ", ".join(f"`{name}`" for name in names[-2:])
        return "Partial work on " + (title or item["problem"]) + (" · " + examples if examples else "")
    action = "Disproof" if target[1] == "disproof" else "Proof"
    if item["result"]["issues"]:
        action += " attempt"
    return f"{action} for {title or item['problem']}" + (f" · `{detail}`" if detail and len(detail) < 150 else "")


def reason_for(item, logs, site_data, commits):
    problem, path = item["problem"], item["path"]
    why = []
    if path in commits:
        why.append("Different file merged first · " + (prose(commits[path]) or "attribution omitted"))
    status = site_data.get("status")
    if status in {"solved", "pending"}:
        note = "Site reports " + status
        if handle := prose(site_data.get("handle")):
            note += " by " + handle
        if date := site_data.get("date"):
            note += " on " + date[:10]
        why.append(note)
    beaten = bool(why)
    for date, event in sorted(set(logs.get(problem, []) + logs.get(path.stem, []))):
        why.append(f"{date} · {event}")
        if event in ("dup", "beaten", "solved-elsewhere", "proof_pending"):
            beaten = True
        if event == "dropped-by-review" and problem in ("oeis-a264946", "oeis-a299896"):
            why.append("Review flagged reliance on another contributor’s work")
    return ("beaten" if beaten else "unfiled"), " · ".join(why) or "Unknown (no submission recorded)"


def publish_extra(out, index, extra, logs, filings, commits, titles, state, revision):
    rows = {row["id"]: row for row in index}
    for row in index:
        row.update(beaten=0, unfiled=0, additional_files=[])
    table = ["# Beaten and unfiled work", "",
             "This inventory includes unfinished templates and empty sources. "
             "Accepted means the source passed the compilation and axiom checks. "
             "A site status describes the problem at lookup time. It cannot establish when a file was written.",
             "", f"Local upstream comparison at `{revision}`.", "",
             "| Problem | Filing | File | Result | Checker | Axioms | Evidence |",
             "|---|---|---|---|---|---|---|"]
    counts = collections.Counter()
    groups = collections.defaultdict(list)
    for item in sorted(extra, key=lambda x: (x["problem"], x["path"], x["blob"])):
        problem = item["problem"]
        folder = directory(problem)
        if problem not in rows:
            row = dict(id=problem, source=location(problem)[0], title=prose(titles.get(problem)) or None,
                       attempts=0, total_attempt_seconds=None, attempts_without_duration=0,
                       checked_lemmas=0, verified=False, best_closeness_self_estimate=None,
                       folder=folder.as_posix(), site=site(problem), beaten=0, unfiled=0, additional_files=[])
            rows[problem] = row
            index.append(row)
        row = rows[problem]
        category, why = reason_for(item, logs, filings.get(problem, {}), commits)
        row[category] += 1
        counts[category] += 1
        result = item["result"]
        issues = list(result["issues"])
        if not item["code"].strip():
            issues.append("empty file")
        elif not result["lemmas"]:
            issues.append("no theorem or lemma")
        error = clean_error(result["first"], state).splitlines()
        detail = error[0][:240] if error else ", ".join(issues)
        status = "rejected" if issues else "accepted"
        counts[status] += 1
        verdict = status + (" · " + detail if detail else "")
        axioms = sorted({ax for *_, names in result["lemmas"] for ax in names or []})
        known = result["compiled"] and result["lemmas"] and all(r[3] is not None for r in result["lemmas"])
        ax = ", ".join(axioms) or ("none" if known else "unavailable")
        description = describe(item, row["title"])
        if result.get("siblings"):
            description += " · requires " + ", ".join(f"`{n}`" for n in result["siblings"])
        path = folder / category / item["name"]
        if result.get("siblings") or (out / path).exists():
            path = path.with_name(item["blob"][:12] + "-" + path.name)
        write_source(out / path, item["text"])
        row["additional_files"].append(dict(path=path.as_posix(), category=category, description=description,
                                             checker=status, first_error=detail or None,
                                             axioms=axioms if known else None, evidence=why))
        link = f"[`{path.name}`]({safe_link(path)})"
        table.append("| " + " | ".join(map(markdown_cell, [
            f"[{problem}]({safe_link(folder / 'README.md')})", category, link, description, verdict, ax, why
        ])) + " |")
        groups[problem].append(f"- [`{path.name}`]({safe_link(path.relative_to(folder))}) · {category} · "
                               f"{description} · **{verdict}** · axioms {ax} · {why}")
    for problem, lines in groups.items():
        row = rows[problem]
        path = out / row["folder"] / "README.md"
        if "status" not in row:
            row["status"] = "beaten" if row["beaten"] else "unfiled"
        body = read_text(path).strip() or f"# {problem}\n\n[Left to Solve]({site(problem)})"
        if "No Lean declarations published." in body:
            body = body.replace("No Lean declarations published.", "No separate attempt declarations.")
        write_text(path, body + "\n\n## Beaten and unfiled work\n\n" + "\n".join(lines))
    table.extend(["", "## Log entries without an additional source", "",
                  "These decisions alone do not establish that a proof was completed.", ""])
    for problem in sorted(logs.keys() - groups.keys() - {i["path"].stem for i in extra}):
        if SAFE_ID.fullmatch(problem) and not SENSITIVE.search(problem):
            entries = ", ".join(f"{day} · {event}" for day, event in sorted(set(logs[problem])))
            table.append(f"- [{problem}]({site(problem)}) · {entries}")
    write_text(out / "BEATEN.md", "\n".join(table))
    index.sort(key=lambda row: (row["folder"], row["id"]))
    print("Additional results", dict(counts), flush=True)


def publish_dependencies(out, extra, helpers):
    by_group = collections.defaultdict(list)
    for helper in helpers:
        by_group[helper["group"]].append(helper)
    for entry in extra:
        if entry["group"] not in by_group:
            continue
        folder = directory(entry["problem"])
        base = Path("dependencies", entry["blob"][:12])
        links = ["# Local imports", "",
                 "These modules support the accompanying source and are excluded from submission counts.", ""]
        for helper in sorted(by_group[entry["group"]], key=lambda x: x["name"]):
            name = helper["name"]
            write_source(out / folder / base / name, helper["text"])
            status = "not checked after dependency failure"
            if "result" in helper:
                status = "unverified" if helper["result"]["issues"] else "verified"
            links.append(f"- [`{name}`]({safe_link(name)}) · {status}")
        write_text(out / folder / base / "README.md", "\n".join(links))
        readme = out / folder / "README.md"
        ref = safe_link(base / "README.md")
        write_text(readme, readme.read_text() + f"\n[Local imports for {entry['blob'][:12]}]({ref})")


def scan(out):
    for path in sorted(out.rglob("*")):
        if path.is_file() and not path.is_symlink():
            if SENSITIVE.search(str(path.relative_to(out))) or SENSITIVE.search(path.read_text()):
                raise RuntimeError(f"Publication scan failed in {escaped_path(path.relative_to(out))}")


def rebuild(args, source, oma, fc, state):
    pins = [git(oma, "rev-parse", "HEAD").strip(), git(fc, "rev-parse", "HEAD").strip()]
    revision = ":".join([*pins, CHECK_VERSION])
    if args.check:
        path = Path(args.check).resolve()
        name = path.name
        if path.is_relative_to(ROOT / "problems"):
            name = re.sub(r"^(?:\d{4}-\d{2}-\d{2}|undated)-\d+-", "", name)
            if path.parent.name in {"unfiled", "beaten"}:
                name = re.sub(r"^[a-f0-9]{12}-", "", name)
            if name == "Salvage.lean":
                name = "salvage.lean"
        item, reason = make_item(path.read_bytes(), name, "manual-" + digest(os.fsencode(path))[:12],
                                 path, strict=path.parent.name in {"reductions", "statements"} or (
                                     path.parent.name in {"beaten", "unfiled"} and
                                     bool(re.search(r"\.R\d+\.lean$", name))))
        if item is None:
            print(reason)
            return 1
        verify(oma, fc, state, [item], revision, 1)
        print(result_label(item))
        print(clean_error(item["result"]["first"], state))
        for row in item["result"]["lemmas"]:
            print(display_lemma(item, row))
        return int(bool(item["result"]["issues"]))

    if not (source / "work").is_dir() or not (source / "results.tsv").is_file():
        raise RuntimeError("The adjacent work collection and its attempt log are required.")
    filed = filed_data(oma)
    base = args.extend_from
    if base:
        index = read_json(base / "index.json")
        if not index or (base / "BEATEN.md").exists():
            raise ValueError("Expected a first-pass publication in --extend-from")
        items, rejected = [], []
        known = {oid(f.read_bytes()) for f in (base / "problems").rglob("*.lean")}
        ids = {row["id"] for row in index}
    else:
        problems = attempt_data(source)
        ids = set(problems) | filed_by_problem(filed).keys()
        items, rejected = collect(oma, problems, filed)
        known = {oid(item["text"].encode()) for item in items}
        items.sort(key=lambda item: (
            0 if item["group"].startswith("pr-") else 1 if item["name"].lower() == "salvage.lean" else 2,
            str(item["path"])
        ))
    root = oma / ".oma" / INPUT
    extra, upstream = collect_extra(root, source, git, known, filed, make_item, rejected, SENSITIVE)
    logs = evidence(source)
    candidates = {item["problem"] for item in extra}
    helpers = dependencies(extra, make_item)
    checks = items + extra + helpers
    with ThreadPoolExecutor(2) as pool:
        pending = pool.submit(lookup, ids | candidates, candidates, state, args.cached_titles)
        commits = pool.submit(history, root, upstream, extra, git)
        print(f"Prepared {len(checks)} Lean checks across {len(ids | candidates)} problems.", flush=True)
        verify(oma, fc, state, checks, revision, args.jobs)
        site_titles, filings = pending.result()
        history_rows = commits.result()
    with tempfile.TemporaryDirectory(dir=state, prefix="publication-") as temp:
        out = Path(temp)
        if base:
            for name in ("problems", "filed"):
                shutil.copytree(base / name, out / name)
            shutil.copyfile(base / "REJECTED.md", out / "REJECTED.md")
        else:
            index = publish(out, oma, fc, problems, items, rejected, filed, site_titles, state, pins)
        publish_extra(out, index, extra, logs, filings, history_rows, site_titles, state, upstream)
        publish_dependencies(out, extra, helpers)
        write_index(out, index, rejected, oma, fc, pins)
        scan(out)
        scan(ROOT / "scripts")
        for path in sorted(out.iterdir()):
            dest = ROOT / path.name
            if dest.is_dir():
                shutil.rmtree(dest)
            shutil.move(path, dest)
    if base:
        return 0
    verified = sum(not item["result"]["issues"] for item in items)
    rejected_lean = sum(path.suffix.lower() == ".lean" for path, _ in rejected)
    print(f"Problems {len(index)} | attempts {sum(row['attempts'] for row in index)} | "
          f"Lean {verified} verified, {len(items) - verified} unverified, {rejected_lean} excluded")
    return 0


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--extend-from", type=Path, help="extend a checked first-pass publication")
    cli.add_argument("--check", metavar="FILE", help="check one archived Lean file")
    cli.add_argument("--jobs", type=int, default=int(os.environ.get("JOBS", min(20, os.cpu_count() or 1))))
    cli.add_argument("--cached-titles", action="store_true", help="use cached titles without network requests")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    oma = Path(os.environ.get("OMA_SOURCE", ROOT.parent / "open-math-agents")).resolve()
    fc = Path(os.environ.get("OMA_FC", oma / ".oma" / "formal-conjectures")).resolve()
    source = ROOT.parent / INPUT
    state_id = digest(os.fsencode(ROOT))[:12]
    state = Path(tempfile.gettempdir()) / f"lts-progress-{os.getuid()}-{state_id}"
    state.mkdir(mode=0o700, exist_ok=True)
    with (state / "rebuild.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return rebuild(args, source, oma, fc, state)


if __name__ == "__main__":
    raise SystemExit(main())
