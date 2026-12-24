"""Draws picture.svg: the graph K(1,2,3) and the proof that no route a d x can be added.
Standard Python only. Run: python3 picture.py > picture.svg"""

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 430" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Six crossings where only shortest routes are possible, although the graph is not bipartite</title>
<desc id="d">Left: the complete tripartite graph with the parts d; a, b; x, y, z. Two vertices are joined exactly if they lie in
different parts. Right: suppose that the route a, d, x is added. Line 1: the shortest route z, a, x becomes z, a, d, x, so z, a, d
is a route. Line 2: the shortest route x, a, y becomes x, d, a, y, so d, a, y is a route. Line 3: the shortest route z, d, y becomes
z, a, d, y and then z, a, d, a, y. This visits a twice and is not a path.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#a9a9a9;stroke-width:1.8}.rule{stroke:#dcdcdc}
.d{fill:#8a4fc9}.a{fill:#257de0}.x{fill:#c2570c}.on{fill:#fff}.hot{fill:none;stroke:#191919;stroke-width:2.5}.bad{fill:#c62828}
.lnk{stroke:#8a8a8a;stroke-width:2.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.edge{stroke:#6a6a6a}.rule{stroke:#383838}
.d{fill:#b48ae6}.a{fill:#4a9bf0}.x{fill:#ea7a2f}.on{fill:#191919}.hot{stroke:#efefef}.bad{fill:#ff7b72}}
</style>
<rect class="bg" width="900" height="430"/>''')
PART = {"d": "d", "a": "a", "b": "a", "x": "x", "y": "x", "z": "x"}


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x}" y="{y}"{extra}>{s}</text>')


def dot(x, y, v, r):
    add(f'<circle class="{PART[v]}" cx="{x}" cy="{y}" r="{r}"/>')
    text(x, y + 5, v, "on", ' text-anchor="middle" font-weight="700"')


BOLD = ' font-size="16" font-weight="600"'
text(30, 34, "The graph K(1, 2, 3)", "ink", BOLD)
place = {"d": (60, 200), "a": (175, 120), "b": (175, 280), "x": (300, 90), "y": (300, 200), "z": (300, 310)}
for u in place:
    for v in place:
        if u < v and PART[u] != PART[v]:
            (p, q), (r, s) = place[u], place[v]
            add(f'<path class="edge" d="M{p} {q}L{r} {s}"/>')
for v, (p, q) in place.items():
    dot(p, q, v, 19)
text(30, 378, "Every vertex is joined to all vertices", "sub")
text(30, 398, "of the other two colours.", "sub")
add('<path class="rule" d="M362 20V410"/>')


def chain(x, y, word, hot=""):
    """a route; the positions in hot have a ring"""
    add(f'<path class="lnk" d="M{x} {y}H{x + 38 * (len(word) - 1)}"/>')
    for i, v in enumerate(word):
        dot(x + 38 * i, y, v, 13)
        if str(i) in hot:
            add(f'<circle class="hot" cx="{x + 38 * i}" cy="{y}" r="17"/>')


def arrow(x, y, word):
    text(x, y + 5, "\u2192", "sub", ' text-anchor="middle" font-size="20"')
    text(x, y - 12, word, "sub", ' text-anchor="middle" font-size="11.5"')


text(390, 34, "Suppose that the route a, d, x is added", "ink", BOLD)
text(390, 57, "A part of a route may be replaced by a route with the same ends.", "sub", ' font-size="13"')
for y, row in ((110, ("zax", "zadx", "2", "zad", "use a d x")), (190, ("xay", "xday", "1", "day", "use x d a"))):
    chain(402, y, row[0])
    arrow(532, y, row[4])
    chain(578, y, row[1], row[2])
    arrow(733, y, "drop x")
    chain(776, y, row[3])
chain(402, 270, "zdy")
arrow(532, 270, "use z a d")
chain(578, 270, "zady", "1")
chain(578, 340, "zaday", "13")
arrow(532, 340, "use d a y")
text(755, 337, "visits a twice:", "bad", ' font-weight="600"')
text(755, 357, "not allowed", "bad", ' font-weight="600"')
add('<path class="rule" d="M390 376H870"/>')
text(390, 400, "The other routes round a triangle lead to the same contradiction.", "ink", ' font-size="13"')
add("</svg>")
print("\n".join(out))
