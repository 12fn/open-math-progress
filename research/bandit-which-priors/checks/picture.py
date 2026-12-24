"""Draws figures/example.svg: the two decision trees of the worked example. Every number comes from example.py. usage: picture.py OUT.svg"""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv) != 2 or sys.argv[1].startswith("-"): sys.exit(__doc__)
from example import total, left, good, plan, likeliest
W, H = 860, 640; out = []; add = out.append
GREEN, RED, INK = "#1b7f5c", "#b0492f", "#222"
def text(x, y, s, size=15, anchor="start", fill=INK, weight="normal"): add(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" fill="{fill}" font-weight="{weight}">{s}</text>')
def line(x1, y1, x2, y2, win): add(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{GREEN if win else RED}" stroke-width="2.5"/>')
def box(x, y, arm, lost):
    g, n = good(lost), sum(left(lost).values())
    add(f'<rect x="{x}" y="{y}" width="210" height="122" rx="8" fill="#f4f6f8" stroke="#8593a0"/>')
    text(x+105, y+21, f"play machine {arm}", 15, "middle", "#123a63", "bold"); text(x+105, y+39, f"{n} tickets left", 13, "middle", "#555")
    for j in (1, 2, 3):
        yy = y+46+24*(j-1); w = 130*g[j]/n
        text(x+16, yy+13, str(j), 14, "middle"); add(f'<rect x="{x+28}" y="{yy}" width="{w:.2f}" height="16" fill="{"#2f6fad" if j == arm else "#b9c4ce"}"/>')
        text(x+34+w, yy+13, f"{g[j]}/{n}", 13)
def tree(y, first, title):
    second, wins = plan(first); second = second[0]; a = good(())[first]; n1 = total-a; b = good((first,))[second]; assert a+b == wins and n1 == sum(left((first,)).values())
    text(20, y, title, 17, weight="bold")
    box(20, y+22, first, ()); box(370, y+92, second, (first,))
    line(230, y+60, 620, y+42, True); text(425, y+38, "win", 14, "middle", GREEN); text(630, y+47, f"{a} tickets", 15, fill=GREEN, weight="bold")
    line(230, y+110, 370, y+152, False); text(290, y+152, "loss", 14, "middle", RED)
    line(580, y+130, 650, y+112, True); text(612, y+110, "win", 14, "middle", GREEN); text(660, y+117, f"{b} tickets", 15, fill=GREEN, weight="bold")
    line(580, y+175, 650, y+195, False); text(612, y+206, "loss", 14, "middle", RED); text(660, y+200, f"{n1-b} tickets", 15, fill=RED, weight="bold")
    text(20, y+246, f"Wins with {a} + {b} = {wins} of {total} tickets.", 16, weight="bold")
add(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif" role="img" aria-label="Two decision trees for three machines and two plays. Starting with the likeliest machine wins with {plan(1)[1]} of {total} tickets, starting with machine 2 wins with {plan(2)[1]} of {total}.">')
add(f'<rect width="{W}" height="{H}" fill="#ffffff"/>')
assert likeliest() == [1] and plan(2)[1] == max(plan(i)[1] for i in (1, 2, 3)) > plan(1)[1]
tree(32, 1, "The rule: start with the machine most likely to be good"); add(f'<line x1="20" y1="303" x2="{W-20}" y2="303" stroke="#c9d1d8"/>')
tree(336, 2, "Better: start with machine 2")
text(20, 620, "Bars: on how many of the tickets that are still possible each machine is good. Blue: the machine that is played.", 13, fill="#444")
add("</svg>")
with open(sys.argv[1], "w") as f: f.write("\n".join(out)+"\n")
