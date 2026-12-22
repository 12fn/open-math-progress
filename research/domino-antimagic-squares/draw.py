"""Draw the boards of LAYOUTS.md as SVG files in boards/."""
from pathlib import Path
import re
PIPS = {0: [], 1: [(0, 0)], 2: [(-1, -1), (1, 1)], 3: [(-1, -1), (0, 0), (1, 1)],
        4: [(-1, -1), (-1, 1), (1, -1), (1, 1)],
        5: [(-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1)],
        6: [(-1, -1), (-1, 0), (-1, 1), (1, -1), (1, 0), (1, 1)]}
C, M = 40, 40                                    # cell size, margin
def draw(n, body):
    lines = body.splitlines()
    grid = [l.split('|')[0].split() for l in lines[:n]]
    rows = [l.split('|')[1].strip() for l in lines[:n]]
    cols, diag = lines[-2].split(), lines[-1].split()[1:]
    size = n*C+2*M
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {size} {size}" width="{size}" height="{size}" '
         f'font-family="Helvetica, Arial, sans-serif" font-size="15" text-anchor="middle" role="img" '
         f'aria-label="Domino antimagic square of order {n}">',
         f'<rect width="{size}" height="{size}" fill="#ffffff"/>']
    tiles = {}
    for r in range(n):
        for c in range(n):
            x, y = M+c*C, M+r*C
            o.append(f'<rect x="{x}" y="{y}" width="{C}" height="{C}" fill="#e9e6df" stroke="#ffffff"/>')
            if grid[r][c] != '..': tiles.setdefault(grid[r][c][0], []).append((r, c, int(grid[r][c][1])))
    for (r, c, a), (R, D, b) in tiles.values():
        x, y = M+c*C+2, M+r*C+2
        w, h = (D-c)*C+C-4, (R-r)*C+C-4
        o.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="6" fill="#fffdf7" stroke="#333333" stroke-width="1.6"/>')
        mx, my = M+D*C, M+R*C
        o.append(f'<line x1="{mx+(0 if D > c else 7)}" y1="{my+(7 if D > c else 0)}" x2="{mx+(0 if D > c else C-7)}" '
                 f'y2="{my+(C-7 if D > c else 0)}" stroke="#999999"/>')
        for i, j, k in ((r, c, a), (R, D, b)):
            for u, v in PIPS[k]:
                if D > c: u, v = v, u             # turn the pips with the tile
                o.append(f'<circle cx="{M+j*C+C//2+9*u}" cy="{M+i*C+C//2+9*v}" r="3.4" fill="#333333"/>')
    for i in range(n):
        o.append(f'<text x="{M+n*C+18}" y="{M+i*C+C//2+5}" fill="#1f5f99">{rows[i]}</text>')
        o.append(f'<text x="{M+i*C+C//2}" y="{M+n*C+22}" fill="#1f5f99">{cols[i]}</text>')
    o.append(f'<text x="{M+n*C+18}" y="{M+n*C+22}" fill="#a33b2b">{diag[0]}</text>')
    o.append(f'<text x="{M-18}" y="{M+n*C+22}" fill="#a33b2b">{diag[1]}</text>')
    return '\n'.join(o+['</svg>', ''])
here = Path(__file__).parent
text = (here/'LAYOUTS.md').read_text()
(here/'boards').mkdir(exist_ok=True)
for n, body in re.findall(r'## Order (\d+) .*?```\n([^`]+)```', text, re.S):
    (here/'boards'/f'order-{n}.svg').write_text(draw(int(n), body))
