"""Leaves out the steps of an LRAT certificate that the empty clause does not need, and numbers the others anew.
Usage: python3 trim.py formula.cnf raw.lrat > small.lrat"""
import sys

m = int(open(sys.argv[1]).readline().split()[3])
steps = []
for line in open(sys.argv[2]):
    name, rest = line.split(" ", 1)
    if not rest.startswith("d"):
        steps.append((int(name), rest))
        if rest.startswith("0 "):
            break
needed = {steps[-1][0]}
for name, rest in reversed(steps):
    if name in needed:
        words = rest.split()
        needed.update(int(h) for h in words[words.index("0") + 1:-1] if int(h) > m)
new = {}
for name, rest in steps:
    if name in needed:
        words = rest.split()
        cut = words.index("0") + 1
        new[name] = str(m + len(new) + 1)
        print(new[name], *words[:cut], *(new[int(h)] if int(h) > m else h for h in words[cut:-1]), "0")
