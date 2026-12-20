"""Run after compiling build/check. Never writes the original certificates."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

files = {f: (Path("cert") / f).read_text() for f in ("cover", "lift", "G")}

def reject(label, filename, mutation, reason):
    with TemporaryDirectory(dir="build") as tmp:
        for f, text in files.items():
            (Path(tmp) / f).write_text(mutation if filename == f else text)
        result = run(["build/check",tmp],capture_output=True,text=True)
        if result.returncode != 1 or result.stderr.strip() != "REJECT " + reason:
            raise RuntimeError(f"{label}: unexpected result {result}")
        print(label, result.stderr.strip(), flush=True)

rows = files["G"].splitlines()
rows[0] = rows[1]
reject("dependent rows","G","\n".join(rows)+"\n","generator matrix minimum")

lines = files["cover"].splitlines()
n, m = map(int, lines[0].split())
# Change the first (identity) map to an invertible shear-independent
# rescaling of the height that has the wrong image.
field = lines[n+1].split()
if field[2] != "100010001":
    raise ValueError("unexpected first coverage matrix")
field[2] = "100010002"
altered = lines.copy()
altered[n+1] = " ".join(field)
reject("wrong invertible map","cover","\n".join(altered)+"\n","incorrect projectivity")
# Omit a nonroot, keeping the declared number consistent.
removed = lines.copy()
removed[0] = f"{n} {m-1}"
removed.pop(n+2)
reject("incomplete catalogue","cover","\n".join(removed)+"\n",
       "cover misses a planar configuration")

text = files["lift"]
i = next(i for i,c in enumerate(text) if c in "23456")
reject("understated obstruction","lift",text[:i]+str(int(text[i])-1)+text[i+1:],
       "lift threshold too small or a lift exists")
i = text.index("1")
reject("overstated obstruction","lift",text[:i]+"2"+text[i+1:],
       "lift threshold too large")

# The alternate computation reads only the roots. Substitute a duplicate
# for root 0 and keep everything well-formed.
other = lines.copy()
other[1] = other[2]
result = run(["build/single"],input="\n".join(other)+"\n",capture_output=True,text=True)
if (result.returncode, result.stderr.strip(), result.stdout) != (
        1, "single projection verification failed", ""):
    raise RuntimeError("alternate computation missed absent representative")
print("missing root REJECT (alternate coverage)")
