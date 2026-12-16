"""Collect unsubmitted sources from local checkouts and submission records."""

import collections
import hashlib
import re
from pathlib import Path

KINDS = {"proofs", "reductions", "statements"}
MAIN = "refs/remotes/upstream/main"
EXTERNAL = Path("reductions/oeis-a243374.R1.lean")
PROOF = re.compile(rb"(?m)^\s*(?:theorem|lemma)\s+OMA\.(solution|disproof)\b")
REVIEW = re.compile(r"dup|beaten|solved-elsewhere|dropped-by-review|held-for-review", re.I)


def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def evidence(source):
    result = collections.defaultdict(list)
    for line in (source / "results.tsv").read_text().splitlines():
        fields = line.split("\t")
        if len(fields) < 4:
            continue
        date, _, problem, event = fields[:4]
        if event == "desk-refused" and "proof_pending" in line:
            event = "proof_pending"
        elif match := REVIEW.search("\t".join(fields[3:])):
            event = match[0].lower()
        else:
            continue
        result[problem].append((date[:10], event))
    return result


def sources(root, source, git, known):
    pending = []
    paths = {}
    for checkout in sorted(root.iterdir()):
        if not (checkout / ".git").exists():
            continue
        status = git(checkout, "status", "--short", "--untracked-files=all", "-z")
        for entry in status.split("\0"):
            if not entry.startswith("?? "):
                continue
            path = Path(entry[3:])
            if path.parts[0] in KINDS and path.suffix == ".lean":
                pending.append((path, checkout / path))
        batch = checkout / ".oma/batch"
        for table in ("queue.tsv", "sending.tsv", "sent.tsv"):
            manifest = batch / table
            if not manifest.is_file():
                continue
            for line in manifest.read_text().splitlines():
                fields = line.split("\t")
                for path, blob in zip(fields, fields[1:]):
                    if Path(path).parent.as_posix() in KINDS and re.fullmatch("[0-9a-f]{40}", blob):
                        paths[blob] = Path(path)
        for f in sorted((batch / "files").rglob("*")):
            if f.is_file() and not f.is_symlink():
                pending.append((paths.get(f.name), f))
    for base in (source / "archive-stale-1214", source / "work"):
        for f in sorted(base.rglob("*.lean")):
            if f.is_symlink() or not f.is_file():
                continue
            parts = f.relative_to(base).parts
            if f.parent.name in KINDS:
                pending.append((Path(*parts[-2:]), f))
            elif base.name == "work" and len(parts) == 3 and parts[0].startswith("c"):
                raw = f.read_bytes()
                if oid(raw) in known:
                    continue
                problem = parts[1]
                if PROOF.search(raw):
                    pending.append((Path("proofs", problem + ".lean"), f))
                elif match := re.search(rb"(?m)^namespace OMA\.R_(\w+)_R(\d+)$", raw):
                    normalized = re.sub("[^A-Za-z0-9]", "_", problem).encode()
                    if match[1] == normalized and re.search(rb"(?m)^theorem main\b", raw):
                        pending.append((Path("reductions", problem + ".R" + match[2].decode() + ".lean"), f))
                elif f.stem.lower() == "statement":
                    pending.append((Path("statements", problem + ".lean"), f))
    # An orphaned batch blob may still have a named copy in the archive.
    blobs = []
    for path, f in pending:
        if f.is_symlink():
            continue
        raw = f.read_bytes()
        blob = oid(raw)
        if path:
            paths[blob] = path
        blobs.append((path, blob, raw, f))
    for path, blob, raw, f in blobs:
        path = path or paths.get(blob)
        if not path:
            if f.parent.parent.name in KINDS:
                path = Path(f.parent.parent.name, f.name)
            else:
                raise ValueError(f"Missing path for queued blob {blob}")
        yield path, blob, raw, f


def collect_extra(root, source, git, known, filed, make_item, rejected, sensitive):
    checkout = root / "c11"
    revision = git(checkout, "rev-parse", MAIN).strip()
    tree = git(checkout, "ls-tree", "-r", revision, "--", *sorted(KINDS))
    upstream = {Path(path): meta.split()[-1] for meta, path in
                (line.split("\t", 1) for line in tree.splitlines())}
    sent = {rec["oid"] for rows in filed.values() for rec in rows}
    counts = collections.Counter()
    seen = set()
    extra = []
    for path, blob, raw, f in sources(root, source, git, known):
        if f.parent.name not in KINDS and f.is_relative_to(source / "work"):
            cleaned, _ = make_item(raw, path.name, "", path)
            if cleaned and oid(cleaned["text"].encode()) in known:
                continue
        counts["found"] += 1
        if path == EXTERNAL or (f.parent.name, f.name) == ("oeis-a225918", "prior.lean"):
            counts["external"] += 1
            continue
        if upstream.get(path) == blob:
            counts["identical"] += 1
            continue
        if (path, blob) in seen:
            counts["duplicate"] += 1
            continue
        seen.add((path, blob))
        if blob in sent:
            counts["filed"] += 1
            continue
        item, reason = make_item(raw, path.name, "extra-" + blob, path,
                                 strict=path.parent.name != "proofs")
        if sensitive.search(str(path)):
            reason = "restricted term in filename"
        if reason:
            counts["excluded"] += 1
            rejected.append((Path("additional", blob[:12], path), reason))
            continue
        problem = path.stem
        if path.parent.name == "reductions":
            problem = re.sub(r"\.R\d+$", "", problem)
        item.update(problem=problem, blob=blob, upstream=path in upstream)
        if f.is_relative_to(source / "work") and f.parent.name not in KINDS:
            item["attempt"] = f.parent
        extra.append(item)
    print("Additional sources", dict(counts), "to check", len(extra), flush=True)
    return extra, revision


def history(root, revision, extra, git):
    return {path: git(root / "c11", "log", "-1", "--format=%h %an %ad", revision,
                      "--", str(path)).strip()
            for path in sorted({item["path"] for item in extra if item["upstream"]})}


def dependencies(extra, make_item):
    helpers = []
    for entry in extra:
        if "attempt" not in entry:
            continue
        seen = set()
        stack = list(entry["imports"])
        while stack:
            name = stack.pop()
            path = entry["attempt"] / (name + ".lean")
            if name in seen or not path.is_file() or path.is_symlink() or "/" in name:
                continue
            seen.add(name)
            item, reason = make_item(path.read_bytes(), path.name, entry["group"], path)
            if not reason:
                item["support"] = True
                helpers.append(item)
                stack.extend(item["imports"])
    return helpers
