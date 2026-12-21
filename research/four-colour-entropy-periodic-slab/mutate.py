"""Expect failure on valid-format but false numerical certificates."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

def corrupt(program, name, expected):
    with TemporaryDirectory(dir=".") as d:
        for src in Path("cert").iterdir():
            target = Path(d, src.name)
            if name == src.name:
                lines = src.read_text().splitlines()
                if name == "moments":
                    # Change the first claimed Rayleigh numerator by one.
                    x, y = lines[0].split()
                    lines[0] = f"{int(x)+1} {y}"
                else:
                    # Lower a valid positive vector component, keeping it positive.
                    lines[0] = str(int(lines[0])//2)
                target.write_text("\n".join(lines)+"\n")
            else:
                target.symlink_to(Path("..")/src)
        result = subprocess.run(["./"+program, d], capture_output=True, text=True)
        if result.returncode != 1 or expected not in result.stderr:
            raise RuntimeError((name, result.returncode, result.stdout, result.stderr))
        print(f"{name} mutation detected. {result.stderr.strip()}", flush=True)

for file in ("F2", "W5", "W7"):
    corrupt("check_free", file+".0", file+" inequality")
corrupt("check_free", "moments", "W9 moments at step 0")
corrupt("check_diag", "D7.0", "upper inequality")
