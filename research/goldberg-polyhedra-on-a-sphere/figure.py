"""Writes figure.svg into the current folder from gp21.csv: the polyhedron seen from far away (orthographic view).
Black, white and grey. Standard library only."""
import csv
import math
from itertools import combinations

R, C = 200, 215                                     # radius of the sphere and place of the centre in the picture
TILT, SPIN = math.radians(24), math.radians(-90)    # the pentagon at the top is turned towards the reader

with open("gp21.csv", encoding="utf-8") as f:
    rows = list(csv.DictReader(f))
X = [tuple(float(r[c]) for c in "xyz") for r in rows]
adj = [[int(r["neighbour%d" % i]) - 1 for i in (1, 2, 3)] for r in rows]


def view(p):
    """Turn about the z-axis, then tilt. The reader looks along the third axis."""
    x = p[0] * math.cos(SPIN) - p[1] * math.sin(SPIN)
    y = p[0] * math.sin(SPIN) + p[1] * math.cos(SPIN)
    return x, y * math.cos(TILT) + p[2] * math.sin(TILT), -y * math.sin(TILT) + p[2] * math.cos(TILT)


def faces():
    """The corners in the plane through a corner and two of its neighbours."""
    seen = set()
    for v in range(len(X)):
        for a, b in combinations(adj[v], 2):
            p, q = [[X[k][i] - X[v][i] for i in range(3)] for k in (a, b)]
            n = (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])
            h = [sum(s * t for s, t in zip(n, x)) for x in X]
            f = frozenset(i for i in range(len(X)) if abs(h[i] - h[v]) < 1e-8)
            if f in seen:
                continue
            seen.add(f)
            ring = [min(f)]
            while len(ring) < len(f):
                ring.append(next(i for i in adj[ring[-1]] if i in f and i not in ring))
            yield ring


Y = [view(p) for p in X]
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 430 430" width="430" height="430">',
       "<title>Goldberg polyhedron of icosahedral type (2,1) with all corners on a sphere</title>",
       '<rect width="430" height="430" fill="white"/>',
       f'<circle cx="{C}" cy="{C}" r="{R}" fill="none" stroke="#999999" stroke-width="0.8"/>']
for ring in faces():
    pts = [(C + R * Y[i][0], C - R * Y[i][1]) for i in ring]
    middle = [sum(Y[i][k] for i in ring) for k in range(3)]
    a, b, c = (Y[i] for i in ring[:3])
    p, q = [b[k] - a[k] for k in range(3)], [c[k] - b[k] for k in range(3)]
    n = (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])
    if n[2] * sum(s * t for s, t in zip(n, middle)) <= 0:       # the face looks away from the reader
        continue
    text = " ".join("%.1f,%.1f" % p for p in pts)
    fill = "#bdbdbd" if len(ring) == 5 else "white"
    out.append(f'<polygon points="{text}" fill="{fill}" stroke="black" stroke-width="2" stroke-linejoin="round"/>')
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("figure.svg written")
