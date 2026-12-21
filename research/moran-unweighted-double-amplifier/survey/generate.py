"""Untrusted optional experiment. Run from the project root."""
from pathlib import Path
import subprocess, sys
if len(sys.argv) != 2:
    sys.exit("usage: python3 survey/generate.py OUTPUT_DIRECTORY")
dest = Path(sys.argv[1])
dest.mkdir(exist_ok=True)
for leaf, lengths in [(1,[*range(121),150,180,200,240,300]),(0,range(121))]:
    for length in lengths:
        with (dest/f"{leaf}_{length}").open("wb") as out:
            slack = "2e-12" if length in (103,104) else "1e-11"
            for sign in [slack,"-"+slack]:
                subprocess.run(["./solve","2",str(leaf),str(length),"3","10000000000000",sign],
                               stdout=out,check=True)
