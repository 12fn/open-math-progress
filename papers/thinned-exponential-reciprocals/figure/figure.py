"""Draws terms.tikz (paper) and terms.svg (README). Exact integers, standard library only.
  python3 figure.py          writes the two files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from math import comb, log10

N, M, KMAX, FLOOR = 40, 250, 4, -20.0


def lg(x):
    x = abs(x)
    k = max(0, x.bit_length() - 60)
    return log10(x >> k) + k * log10(2)


def conv(a, b):
    return [sum(comb(n, k) * a[k] * b[n - k] for k in range(n + 1) if a[k] and b[n - k]) for n in range(M + 1)]


def curves():
    """For k = 1..KMAX: pieces (sign, [(n, log10 of |n! [x^n] e^x h^k| / c_n)]), cut at FLOOR."""
    h = [0] * N + [comb(i, N) - sum(comb(i, o) for o in range(N + 1, i + 1, 2)) for i in range(N, M + 1)]
    one, power, c = [1] * (M + 1), [1] + [0] * M, [1]
    for n in range(1, M + 1):
        c.append(1 + sum(comb(n, k) * h[k] * c[n - k] for k in range(N, n + 1)))
    out = []
    for k in range(1, KMAX + 1):
        power = conv(power, h)
        d = conv(one, power)
        pieces = []
        for n in range(k * N, M + 1):
            y = lg(d[n]) - lg(c[n]) if d[n] else FLOOR - 1
            if y < FLOOR:
                pieces.append((0, []))
                continue
            sign = 1 if d[n] > 0 else -1
            if not pieces or pieces[-1][0] != sign:
                pieces.append((sign, []))
            pieces[-1][1].append((n, y))
        out.append([p for p in pieces if len(p[1]) > 1])
    return out


STYLE = {1: "black", 2: "blue!70!black", 3: "red!75!black", 4: "green!45!black"}
COLOUR = {1: "#111111", 2: "#1f3fbf", 3: "#b3261e", 4: "#1b6e2e"}
LABEL = {1: (56, -1.6), 2: (118, -1.6), 3: (165, -1.6), 4: (212, -1.6)}


def tikz(cs):
    fx, fy = lambda n: (n - N) * 0.066, lambda y: y * 0.2
    o = [r"\begin{tikzpicture}[line cap=round,font=\small]",
         rf"\draw[->] (0,{fy(FLOOR):.2f}) -- ({fx(M) + .4:.2f},{fy(FLOOR):.2f}) node[right] {{$n$}};",
         rf"\draw[->] (0,{fy(FLOOR):.2f}) -- (0,0.45);", rf"\draw[gray!50] (0,0) -- ({fx(M):.2f},0);"]
    for n in range(40, M + 1, 40):
        o.append(rf"\draw ({fx(n):.2f},{fy(FLOOR):.2f}) -- +(0,-.08) node[below] {{${n // N}N$}};")
    for y in (0, -10, -20):
        o.append(rf"\draw (0,{fy(y):.2f}) -- +(-.08,0) node[left] {{$10^{{{y}}}$}};")
    for k, pieces in enumerate(cs, 1):
        for sign, pts in pieces:
            path = " -- ".join(f"({fx(n):.3f},{fy(y):.3f})" for n, y in pts)
            o.append(rf"\draw[{STYLE[k]},{'thick' if sign > 0 else 'thick,densely dotted'}] {path};")
        n, y = LABEL[k]
        o.append(rf"\node[{STYLE[k]}] at ({fx(n):.2f},{fy(y):.2f}) {{$D_{k}$}};")
    return "\n".join(o + [r"\end{tikzpicture}"]) + "\n"


def svg(cs):
    fx, fy = lambda n: 60 + (n - N) * 3.1, lambda y: 30 - y * 13
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 750 325" font-family="sans-serif" font-size="14">',
         '<rect width="750" height="325" fill="white"/>',
         f'<path d="M60 20V{fy(FLOOR)}H{fx(M) + 20}" fill="none" stroke="#333"/>',
         f'<path d="M60 {fy(0)}H{fx(M)}" stroke="#ccc"/>']
    for n in range(40, M + 1, 40):
        o.append(f'<path d="M{fx(n):.1f} {fy(FLOOR)}v5" stroke="#333"/><text x="{fx(n):.1f}" y="{fy(FLOOR) + 22}" '
                 f'text-anchor="middle">{n}</text>')
    o.append(f'<text x="{fx(M) + 26:.1f}" y="{fy(FLOOR) + 5}">n</text>')
    for y in (0, -10, -20):
        o.append(f'<text x="52" y="{fy(y) + 5}" text-anchor="end">10<tspan dy="-6" font-size="10">{y}</tspan></text>')
    for k, pieces in enumerate(cs, 1):
        for sign, pts in pieces:
            path = " ".join(f"{fx(n):.1f},{fy(y):.1f}" for n, y in pts)
            dash = "" if sign > 0 else ' stroke-dasharray="2 5"'
            o.append(f'<polyline points="{path}" fill="none" stroke="{COLOUR[k]}" stroke-width="2.5"{dash}/>')
        n, y = LABEL[k]
        o.append(f'<text x="{fx(n):.1f}" y="{fy(y) + 5:.1f}" text-anchor="middle" fill="{COLOUR[k]}">term {k}</text>')
    return "\n".join(o + ["</svg>"]) + "\n"


here = os.path.dirname(os.path.abspath(__file__))
cs = curves()
for name, text in (("terms.tikz", tikz(cs)), ("terms.svg", svg(cs))):
    path = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.exists(path) or open(path, encoding="utf-8").read() != text:
            raise SystemExit(f"FAIL: figure/{name} differs from the drawing")
        print(f"figure/{name} is up to date")
    else:
        open(path, "w", encoding="utf-8").write(text)
