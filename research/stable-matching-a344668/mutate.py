"""Run the unmodified checker on good data and on deliberately damaged copies."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

def exercise(label,filename=None,row=-1,column=-1):
    with TemporaryDirectory(dir=".") as scratch:
        for name in ("counts.txt","graphs.txt","subtotals.txt"):
            data = (Path("cert")/name).read_text().splitlines()
            if name == filename:
                if column is None:
                    del data[row]
                else:
                    fields = data[row].split()
                    fields[column] = str(int(fields[column])+1)
                    data[row] = " ".join(fields)
            (Path(scratch)/name).write_text("\n".join(data)+"\n")
        result = run([sys.executable,"check.py",scratch],capture_output=True,text=True)
        if filename is None:
            passed = result.returncode == 0 and result.stdout.endswith("ACCEPT\n")
        else:
            passed = result.returncode == 1 and result.stderr.startswith("REJECT:")
        if not passed:
            raise SystemExit(f"failed {label}: {result}")
        print(label, result.stderr.strip() or "ACCEPT", flush=True)


exercise("control")
exercise("fifth term + 1", "counts.txt", -1, 2)
exercise("altered probability", "counts.txt", -1, 4)
exercise("wrong class weight", "graphs.txt", -1, -2)
exercise("wrong graph mask", "graphs.txt", -1, 2)
exercise("altered graph count", "graphs.txt")
exercise("missing graph", "graphs.txt", -1, None)
exercise("wrong subtotal", "subtotals.txt")
