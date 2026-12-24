"""Draws picture.svg from the example of the README; all numbers come from check_smallest_example.py.
  draw_picture.py          draws it again and compares it with picture.svg
  draw_picture.py write    writes picture.svg"""
import sys
from pathlib import Path
if not __debug__: sys.exit("do not run with -O")
if sys.argv[1:] not in ([], ["write"]): sys.exit("unknown argument: use nothing, or write")
write = sys.argv[1:] == ["write"]; del sys.argv[1:]          # the imported program takes no arguments
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_smallest_example import path_of_the_rule, everything, LOAD

INK, SOFT, OLD, NEW, GOOD = "#1f2933", "#66727f", "#9fb3c8", "#d9822b", "#2f855a"
out = []
def text(x, y, s, size=15, fill=INK, anchor="middle", weight="normal"):
    out.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" font-weight="{weight}">{s}</text>')

W, H, PW, BOX = 920, 560, 215, 26
def panel(x, y, c, before, value, frame):
    """three columns of squares, one square for each machine; the machine just added is coloured"""
    out.append(f'<rect x="{x}" y="{y}" width="{PW-30}" height="190" rx="8" fill="#ffffff" stroke="{frame}" stroke-width="{1.2 if frame == SOFT else 3}"/>')
    n = 0
    for i, m in enumerate(c):
        cx = x + 38 + 55 * i
        for k in range(m):
            fresh = before is not None and k >= before[i]
            out.append(f'<rect x="{cx-BOX/2:.1f}" y="{y+100-(BOX+4)*k:.1f}" width="{BOX}" height="{BOX}" rx="4" fill="{NEW if fresh else OLD}"/>'); n += 1
        text(cx, y + 145, LOAD[i], 13, SOFT)
    text(x + (PW - 30) / 2, y + 163, "workload", 12, SOFT)
    text(x + (PW - 30) / 2, y + 183, "%.3f" % (100000 * value), 15, INK, weight="bold")
    return n

path, steps = path_of_the_rule(); best = everything(6); squares = 0
text(20, 32, "The rule: one machine at a time, where the throughput rises most", 18, INK, "start", "bold")
for j, (c, v) in enumerate(path):
    x = 20 + PW * j + 5 * j
    squares += panel(x, 72, c, path[j - 1][0] if j else None, v, SOFT if j < 3 else NEW)
    text(x + (PW - 30) / 2, 62, f"{sum(c)} machines: ({c[0]},{c[1]},{c[2]})", 14)
    if j: out.append(f'<path d="M{x-30} 167 h18 m-7 -6 l7 6 l-7 6" fill="none" stroke="{INK}" stroke-width="2"/>')
x = 20 + (PW + 5) * 3; good = (2, 2, 2)
squares += panel(x, 330, good, None, best[good], GOOD)
text(x + (PW - 30) / 2, 320, "6 machines: (2,2,2)", 14)
text(x - 25, 385, "Better: two machines at every station", 18, INK, "end", "bold")
text(x - 25, 412, "The rule cannot get here. With 5 machines it has already", 14, INK, "end")
text(x - 25, 432, "put three at the slow station, and it never takes one back.", 14, INK, "end")
text(20, 540, "Bold numbers: jobs finished per 100000 units of time when 3 jobs circulate. Orange square: the machine just added.", 13, SOFT, "start")
assert squares == 3 + 4 + 5 + 6 + 6 and good not in dict(path) and best[good] > path[-1][1] == best[path[-1][0]]
svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica, Arial, sans-serif" role="img">\n'
       '<title>The path of the rule for three stations and three jobs, and the better allocation</title>\n'
       f'<rect width="{W}" height="{H}" fill="#f7f9fb"/>\n' + "\n".join(out) + "\n</svg>\n")
target = Path(__file__).resolve().parent.parent / "picture.svg"
if write: target.write_text(svg, encoding="utf-8"); print("written")
else:
    assert target.read_text(encoding="utf-8") == svg, "picture.svg is not the drawing"
    print("picture.svg is the drawing of the computed example"); print("CHECK PASSED")
