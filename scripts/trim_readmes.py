"""Apply rebuild.py's display limits to the lemma indexes already published. Text outside the lemma index is never touched.

usage: trim_readmes.py README.md ...
"""
import re
import sys
from pathlib import Path

from rebuild import INDEX_SHOWN, LEMMAS_SHOWN, STATEMENT_SHOWN

ENTRY = re.compile(r"^- `[^\n]*` · line \d+ · [^\n]*\n\n(`{3,})lean\n(.*?)\n\1$", re.M | re.S)


def trim_section(section, limit):
    link = re.match(r"### (\[`[^`]+`\]\([^)]+\))", section)
    entries = list(ENTRY.finditer(section))
    if not link or not entries:
        return section
    out, at = [], 0
    for number, entry in enumerate(entries):
        out.append(section[at:entry.start()])
        at = entry.end()
        if number >= limit:
            continue
        head, statement = entry[0].split("\n", 1)[0], entry[2]
        out.append(f"{head} · statement of {len(statement):,} characters, see the file" if len(statement) > STATEMENT_SHOWN else entry[0])
    text = re.sub(r"\n{3,}", "\n\n", "".join(out)).rstrip()
    if len(entries) > limit:
        text += f"\n\n{len(entries) - limit:,} {'more ' if limit else ''}declarations are in {link[1]}."
    return text + "\n\n" + section[at:].lstrip("\n")


def trim(text):
    head, mark, index = text.partition("\n## Lemma index\n")
    index, tail_mark, tail = index.partition("\n## ")
    parts = re.split(r"(?m)^(?=### \[`)", index)
    done = []
    for part in parts:
        done.append(trim_section(part, LEMMAS_SHOWN if sum(map(len, done)) < INDEX_SHOWN else 0))
    return head + mark + "".join(done).rstrip() + "\n" + (tail_mark and "\n" + tail_mark.lstrip("\n") + tail)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        path = Path(name)
        old = path.read_text(encoding="utf-8")
        new = trim(old)
        if len(new) < len(old):
            path.write_text(new, encoding="utf-8")
            print(f"{len(old):>10,} -> {len(new):>9,}  {name}")
