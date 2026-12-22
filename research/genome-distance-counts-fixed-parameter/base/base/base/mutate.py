"""Each run makes its changes only in a temporary subdirectory."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

base = Path("certificates")
with TemporaryDirectory(dir=".") as temp:
    folder = Path(temp)
    for src in base.iterdir():
        if src.is_file():
            (folder/src.name).write_bytes(src.read_bytes())

    def trial(name, change, reason, checker="check.py"):
        file = folder / name
        data = file.read_text()
        mutated = change(data)
        if data == mutated:
            raise RuntimeError("mutation was ineffective")
        file.write_text(mutated)
        outcome = run([sys.executable, checker, str(folder)], capture_output=True, text=True)
        if outcome.returncode != 1 or not outcome.stderr.startswith("REJECT ") or reason not in outcome.stderr:
            raise RuntimeError((name, outcome))
        print(checker, name, outcome.stderr.strip(), flush=True)
        file.write_text(data)

    def shift(n):
        def corrupt(data):
            rows = data.splitlines()
            cells = list(map(int, rows[n-1].split()))
            cells[-1] -= 1
            cells[-2] += 1
            rows[n-1] = " ".join(map(str, cells))
            return "\n".join(rows)+"\n"
        return corrupt

    for k,n in [(14,14), (15,13), (16,15), (17,14)]:
        trial(f"A2646{k}.txt", shift(n), "row mismatch")
    trial("A264614.txt", lambda s: s.replace("2 1 0\n", "2 1\n", 1), "published prefix")
    trial("A264617.txt", lambda s: s[:s.rfind("64 1 ")], "row count")
    trial("cycles.tsv", lambda s: s.replace("3\t3\t1\t4\n","3\t3\t1\t5\n"), "cycle count")
    trial("cycles.tsv", lambda s: s.replace("2\t2\t0\t1\n",""), "cycle count")
    trial("cycles.tsv", lambda s: s.replace("3\t3\t1\t4\n","3\t3\t1\t5\n"),
          "direct cycle count", "direct.py")
    if "--deep" in sys.argv:
        trial("A264617.txt", shift(64), "row mismatch")
    print("PASS mutation tests")
