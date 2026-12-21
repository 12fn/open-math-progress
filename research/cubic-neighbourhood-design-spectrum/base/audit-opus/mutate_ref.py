"""Mutation tests: every corruption must be rejected by refcheck.check."""
import random, sys
sys.path.insert(0, "audit-opus")
from refcheck import check
base = open("cert/34.txt").read().strip().split("\n")
assert check("\n".join(base))[0] == []
hdr, E, X = base[0], base[1:52], base[52:]
def run(name, lines):
    errs = check("\n".join(lines))[0]
    ok = bool(errs)
    print(("REJECTED " if ok else "ACCEPTED!! ") + name, errs[:1]); return ok
res = []
res.append(run("header 33", ["33"] + E + X))
res.append(run("drop last extra block", [hdr] + E + X[:-1]))
res.append(run("duplicate an extra block", [hdr] + E + X[:-1] + [X[0]]))
res.append(run("extra block = a closed nbhd", [hdr] + E + X[:-1] + ["0 13 21 32"]))
res.append(run("repeated point in block", [hdr] + E + ["6 6 10 8"] + X[1:]))
res.append(run("out of range label", [hdr] + E + ["6 4 10 34"] + X[1:]))
res.append(run("extra fifth point", [hdr] + E + ["6 4 10 8 9"] + X[1:]))
res.append(run("duplicate edge", [hdr] + E[:-1] + [E[0]] + X))
res.append(run("loop edge", [hdr] + E[:-1] + ["5 5"] + X))
# point swaps between two extra blocks preserving replication
rng = random.Random(1); cnt = 0
for _ in range(300):
    Y = [list(map(int, l.split())) for l in X]
    i, j = rng.sample(range(len(Y)), 2)
    a = rng.choice(Y[i]); b = rng.choice(Y[j])
    if a == b or b in Y[i] or a in Y[j]: continue
    Y[i][Y[i].index(a)] = b; Y[j][Y[j].index(b)] = a
    cnt += 1
    if not check("\n".join([hdr] + E + [" ".join(map(str, y)) for y in Y]))[0]:
        print("ACCEPTED!! swap", i, j); res.append(False)
print("replication-preserving swaps tried:", cnt)
# edge 2-switches preserving cubicity
cnt = 0
for _ in range(300):
    F = [list(map(int, l.split())) for l in E]
    i, j = rng.sample(range(len(F)), 2)
    (a, b), (c, d) = F[i], F[j]
    if len({a, b, c, d}) < 4: continue
    F[i], F[j] = [a, d], [c, b]; cnt += 1
    if not check("\n".join([hdr] + [" ".join(map(str, f)) for f in F] + X))[0]:
        print("ACCEPTED!! 2-switch"); res.append(False)
print("degree-preserving edge 2-switches tried:", cnt)
print("ALL MUTATIONS REJECTED" if all(res) else "SOME MUTATION ACCEPTED")
