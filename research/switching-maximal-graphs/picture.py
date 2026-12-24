"""Draws picture.svg: the example with seven people, and the numbers of people for which there is an example.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import cos, pi, sin

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 520" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Seven people, and what happens when one of them leaves</title>
<desc id="d">Left: seven people on a ring. Neighbours on the ring are strangers (7 dashed lines), all other pairs are friends (14 lines).
Middle: person 7 has left. Between the group 2, 4, 6 and the group 1, 3, 5 there are 4 friendships and 5 pairs of strangers.
Right: after the group 2, 4, 6 has switched, there are 5 friendships and 4 pairs of strangers between the groups. Bottom: the numbers
1 to 20. Examples exist for 7, 9, 11, 13, 14, 15 and all larger numbers, and not for 1 to 6, 8, 10, 12.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.f{stroke:#257de0;stroke-width:2.5}.s{stroke:#c2570c;stroke-width:2.5;stroke-dasharray:3 5}
.p{fill:#fff;stroke:#666;stroke-width:1.5}.g{fill:#191919}.on{fill:#fff}.yes{fill:#257de0}.no{fill:#fff;stroke:#8a8a8a;stroke-width:1.5}
.rule{stroke:#dcdcdc}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.f{stroke:#4a9bf0}.s{stroke:#ea7a2f}
.p{fill:#191919;stroke:#a5a5a5}.g{fill:#efefef}.on{fill:#191919}.yes{fill:#4a9bf0}.no{fill:#191919;stroke:#7a7a7a}.rule{stroke:#383838}}
</style>
<rect class="bg" width="900" height="520"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def line(p, q, cls):
    add(f'<path class="{cls}" d="M{p[0]:.1f} {p[1]:.1f}L{q[0]:.1f} {q[1]:.1f}"/>')


def person(p, name, group=False):
    add(f'<circle class="{"g" if group else "p"}" cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="15"/>')
    text(p[0], p[1] + 5, name, "on" if group else "ink", ' text-anchor="middle" font-weight="600"')


BOLD = ' font-size="16" font-weight="600"'
strangers = [{i, i % 7 + 1} for i in range(1, 8)]

text(40, 34, "Seven people", "ink", BOLD)
ring = {i: (160 + 108 * sin(2 * pi * (i - 1) / 7), 176 - 108 * cos(2 * pi * (i - 1) / 7)) for i in range(1, 8)}
for a in range(1, 8):
    for b in range(a + 1, 8):
        line(ring[a], ring[b], "s" if {a, b} in strangers else "f")
for i in ring:
    person(ring[i], i)
text(40, 322, "14 friendships, 7 pairs of strangers")
text(40, 342, "No switching gives more than 14.", "sub")

for x0, title, flip in ((350, "Person 7 has left", False), (630, "2, 4, 6 have switched", True)):
    text(x0, 34, title, "ink", BOLD)
    place = {k: (x0 + 40 + 75 * i, 100 if top else 250) for top, ks in ((True, (1, 3, 5)), (False, (2, 4, 6)))
             for i, k in enumerate(ks)}
    count = 0
    for a in (1, 3, 5):
        for b in (2, 4, 6):
            friend = ({a, b} not in strangers) != flip
            count += friend
            line(place[a], place[b], "f" if friend else "s")
    for k in place:
        person(place[k], k, k % 2 == 0)
    text(x0, 322, f"{count} friendships between the groups")
    text(x0, 342, f"with 3 + 3 inside the groups: {count + 6}", "sub")

add('<path class="f" d="M350 372H386"/><path class="s" d="M480 372H516"/>')
text(394, 377, "friends", "sub")
text(524, 377, "strangers", "sub")
add('<path class="rule" d="M40 398H860"/>')
text(40, 428, "For how many people is there such an example?", "ink", BOLD)
for n in range(1, 21):
    yes = n in (7, 9, 11) or n >= 13
    x = 56 + 39 * (n - 1)
    add(f'<circle class="{"yes" if yes else "no"}" cx="{x}" cy="466" r="15"/>')
    text(x, 471, n, "on" if yes else "ink", ' text-anchor="middle" font-weight="600"')
text(832, 471, "\u2026 yes", "sub")
text(40, 504, "Filled: there is an example. Empty: there is none.", "sub")
add("</svg>")
print("\n".join(out))
