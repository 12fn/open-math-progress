"""Draws picture.svg: the clearing of K_{2,3} with two lions that move together.
Standard Python only. Run: python3 picture.py > picture.svg"""
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 330" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two lions clear the graph K 2,3 in three steps</title>
<desc id="d">Four pictures of the graph with the vertices x, y on the left and 1, 2, 3 on the right. A ring is a lion.
Start: lions on x and 1, only these are clean. After step 1: lions on 2 and y, clean are 1, 2, y.
After step 2: lions on x and 3, clean are x, y, 2, 3. After step 3: lions on 1 and y, everything is clean.
Arrows show the two moves that led to the picture.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#c6c6c6;stroke-width:1.5}
.clean{fill:#257de0}.dirty{fill:#d9c3ae}.on{fill:#fff}.ond{fill:#191919}.lion{fill:none;stroke:#c2570c;stroke-width:4}
.go{stroke:#c2570c;stroke-width:3;fill:none}.tip{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.edge{stroke:#4c4c4c}
.clean{fill:#3f8fe8}.dirty{fill:#6b5848}.ond{fill:#efefef}.lion{stroke:#f08a42}.go{stroke:#f08a42}.tip{fill:#f08a42}}
</style>
<rect class="bg" width="900" height="330"/>
<defs><marker id="a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path class="tip" d="M0 0L10 5L0 10z"/></marker></defs>''')
place = {"x": (0, 45), "y": (0, 135), "1": (110, 0), "2": (110, 90), "3": (110, 180)}
frames = [("Start", "x1", "x1", ()), ("After step 1", "2y", "12y", ("x2", "1y")),
          ("After step 2", "x3", "xy23", ("2x", "y3")), ("After step 3: all clean", "1y", "xy123", ("x1", "3y"))]
for f, (title, lions, clean, moves) in enumerate(frames):
    X, Y = 50 + 222 * f, 85
    add(f'<text class="ink" x="{X - 20}" y="40" font-weight="600">{title}</text>')
    for p in "xy":
        for q in "123":
            (a, b), (c, d) = place[p], place[q]
            add(f'<path class="edge" d="M{X + a} {Y + b}L{X + c} {Y + d}"/>')
    for u, v in moves:
        (a, b), (c, d) = place[u], place[v]
        s = 24 / ((a - c) ** 2 + (b - d) ** 2) ** .5
        a, c, b, d = a + (c - a) * s, c - (c - a) * s, b + (d - b) * s, d - (d - b) * s
        add(f'<path class="go" marker-end="url(#a)" d="M{X + a:.1f} {Y + b:.1f}L{X + c:.1f} {Y + d:.1f}"/>')
    for name, (a, b) in place.items():
        good = name in clean
        add(f'<circle class="{"clean" if good else "dirty"}" cx="{X + a}" cy="{Y + b}" r="15"/>')
        if name in lions:
            add(f'<circle class="lion" cx="{X + a}" cy="{Y + b}" r="19"/>')
        add(f'<text class="{"on" if good else "ond"}" x="{X + a}" y="{Y + b + 5}" text-anchor="middle" font-weight="600">{name}</text>')
add('<text class="sub" x="30" y="312">Blue: clean. Brown: dirty. Ring: a lion. Arrows: the two moves of the step, made at the same time.</text>')
add("</svg>")
print("\n".join(out))
