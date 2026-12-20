#!/usr/bin/env python3
"""Re-verify the labellings printed in Mella-Pasotti (arXiv 2410.04782v1 p.16 / CCO 11(3) p.734-735), transcribed
from the PDF text. '_' = unlabelled. Checks: length n, distinct labels, a 0 present, every vertex covered,
and #labels == ceil((n+3)/2)."""
T = {
 4:"3 1 0 2", 5:"3 1 _ 2 0", 7:"6 0 2 _ 1 3 _", 8:"_ _ 3 1 4 2 0 6", 9:"3 6 0 2 4 1 _ _ _",
 11:"_ _ 5 3 1 4 2 _ _ 7 0", 12:"0 10 _ 5 3 1 4 2 _ _ 7 _", 13:"_ 5 _ _ 1 4 6 3 0 2 _ 9 _",
 14:"7 _ _ _ 2 4 6 3 5 1 _ 0 _ 8", 15:"_ _ _ _ 1 3 5 7 4 _ 0 2 _ 6 8", 16:"_ 9 _ _ 1 3 5 7 4 _ _ 2 _ 6 8 0",
 17:"8 _ _ _ 2 5 3 _ 7 4 6 0 _ 1 _ _ 9", 18:"8 10 _ _ 2 5 3 _ 7 4 6 _ _ 1 _ _ 9 0",
 19:"_ _ _ 13 _ 3 6 4 1 8 5 7 2 0 _ _ 10 _ _", 20:"_ _ _ 13 9 3 6 4 1 8 5 7 2 _ _ _ 10 _ _ 0",
 21:"_ 10 _ _ _ 1 _ 5 7 9 3 8 2 4 6 _ 0 12 _ _ _", 22:"_ _ _ _ _ _ 4 7 5 3 9 6 8 2 _ _ _ 1 11 10 12 0",
 23:"12 _ _ _ _ 3 0 4 8 10 5 7 9 1 6 2 _ _ _ _ 11 _", 24:"12 _ _ _ _ 3 _ 4 8 10 5 7 9 1 6 2 _ _ _ 13 11 _ 0",
 25:"_ 12 _ _ _ _ 3 _ 4 8 10 5 7 9 1 6 2 _ _ _ 13 11 _ 0",
 26:"14 12 _ _ _ _ 4 1 _ 6 9 11 5 8 10 3 7 _ 2 _ _ _ _ _ 13 0"}
def check(n, s):
    L = [None if t == "_" else int(t) for t in s.split()]
    issues = []
    if len(L) != n: issues.append(f"length {len(L)} != {n}")
    lab = {v: l for v, l in enumerate(L) if l is not None}
    if len(set(lab.values())) != len(lab): issues.append("repeated label")
    if 0 not in lab.values(): issues.append("no 0")
    unc = [w for w in range(len(L)) if not any(abs(v - w) == l for v, l in lab.items())]
    if unc: issues.append(f"uncovered {unc}")
    if len(lab) != (n + 4) // 2: issues.append(f"{len(lab)} labels, expected {(n+4)//2}")
    return issues
for n, s in sorted(T.items()):
    iss = check(n, s); print(f"P{n}: {'OK' if not iss else '; '.join(iss)}")
# P23 repair attempts: insert one blank somewhere
s = T[23].split()
fixes = [i for i in range(len(s) + 1) if not check(23, " ".join(s[:i] + ["_"] + s[i:]))]
print("P23 printed with 22 entries; inserting one '_' at index i gives a valid 13-labelling for i in", fixes)
# Repair search for the short rows: insert one token (blank or any label 0..n-1) anywhere.
for n in (23, 24, 25):
    s = T[n].split(); good = []
    for i in range(len(s) + 1):
        for tok in ["_"] + [str(l) for l in range(n)]:
            t = s[:i] + [tok] + s[i:]
            L = [None if x == "_" else int(x) for x in t]
            lab = {v: l for v, l in enumerate(L) if l is not None}
            if len(set(lab.values())) == len(lab) and 0 in lab.values() and \
               all(any(abs(v - w) == l for v, l in lab.items()) for w in range(n)):
                good.append((i, tok, len(lab)))
    print(f"P{n}: single-token insertions giving a valid labelling (index, token, #labels):", good)
