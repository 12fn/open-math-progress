#!/usr/bin/env python3
"""Negative tests for both standalone checkers. Run from the result directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

def reject(args,reason):
    result = subprocess.run(args, text=True, capture_output=True,
                            env={**os.environ,"OMP_NUM_THREADS":"1"})
    if result.returncode != 1 or "REJECT  "+reason not in result.stderr:
        raise RuntimeError(f"{args!r} did not reject as expected\n{result.stdout}\n{result.stderr}")
    print("PASS", result.stderr.strip().splitlines()[-1])

with TemporaryDirectory(dir=".") as tmp:
    d=Path(tmp)
    colour=d/"changed"
    w=Path("seven.txt").read_text()
    for b,reason in [("2","monochromatic edge"),("3","signature collision")]:
        colour.write_text(w[0]+b+w[2:])
        reject([sys.executable,"check.py",str(colour)],reason)

    src=Path("certificate")
    for f in src.glob("*.txt"):
        shutil.copyfile(f,d/f.name)

    gen=d/"generators.txt"
    lines=gen.read_text().splitlines()
    p=lines[0].split()
    p[0],p[1]=p[1],p[0]
    lines[0]=" ".join(p)
    gen.write_text("\n".join(lines)+"\n")
    reject(["./verify",tmp,"0"],"not an automorphism")
    shutil.copyfile(src/gen.name,gen)

    first=d/"00.txt"
    first.unlink()
    reject(["./verify",tmp,"0"],"missing first orbit")
    lines=(src/first.name).read_text().splitlines()
    first.write_text("\n".join(lines[:-1])+"\n")
    reject(["./verify",tmp,"0"],"second case missing or mistyped")
    shutil.copyfile(src/first.name,first)

    leaf=d/"07.txt"
    lines=leaf.read_text().splitlines()
    i=next(i for i in range(1,len(lines)) if int(lines[i].split()[-1])>0)
    fields=lines[i].split()
    fields[-1]=str(int(fields[-1])+1)
    lines[i]=" ".join(fields)
    leaf.write_text("\n".join(lines)+"\n")
    reject(["./verify",tmp,"7"],"tally")
