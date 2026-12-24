"""Draws picture.svg: a triangle in a circle, and the mirror images of two points in its sides.
Standard Python only. Run: python3 picture.py > picture.svg
The coordinates are those of check.out, part 1."""
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 520" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Mirror images of a point in the sides of a triangle</title>
<desc id="d">Both parts show the circle with radius 5 around (0, 0) and the triangle with the corners (0, 5), (-4, -3), (4, -3).
Left: the point x = (0, 1). Its mirror image in the lower side, (0, -7), is outside the circle. The mirror images in the two
other sides, (3.2, 2.6) and (-3.2, 2.6), are inside. Right: the point x = (0, -1), where the three heights of the triangle meet.
Its three mirror images (0, -5), (4.8, 1.4) and (-4.8, 1.4) are all on the circle.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.disc{fill:#eef4fb;stroke:#8a8a8a;stroke-width:1.5}
.tri{fill:none;stroke:#191919;stroke-width:2.5;stroke-linejoin:round}.way{stroke:#8a8a8a;stroke-width:1.5;stroke-dasharray:4 4}
.x{fill:#191919}.in{fill:#257de0}.no{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.disc{fill:#1f2a36;stroke:#7a7a7a}
.tri{stroke:#efefef}.way{stroke:#a5a5a5}.x{fill:#efefef}.in{fill:#4a9bf0}.no{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="520"/>''')
S = 30


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def part(cx, head, sub, x, images):
    def at(p): return cx + S * p[0], 246 - S * p[1]
    text(cx, 32, head, "ink", ' text-anchor="middle" font-size="16" font-weight="600"')
    text(cx, 56, sub, "sub", ' text-anchor="middle"')
    add(f'<circle class="disc" cx="{cx}" cy="246" r="{5 * S}"/>')
    add('<path class="tri" d="M%g %gL%g %gL%g %gZ"/>' % (*at((0, 5)), *at((-4, -3)), *at((4, -3))))
    for p, cls, dx, dy, anchor in images:
        add('<path class="way" d="M%g %gL%g %g"/>' % (*at(x), *at(p)))
    for p, cls, dx, dy, anchor in images:
        u, v = at(p)
        add(f'<circle class="{cls}" cx="{u:g}" cy="{v:g}" r="7"/>')
        name = "(%g, %g)" % p
        text(u + dx, v + dy, name.replace("-", "\u2212"), "ink", f' text-anchor="{anchor}"')
    u, v = at(x)
    add(f'<circle class="x" cx="{u:g}" cy="{v:g}" r="6"/>')
    text(u + 12, v + (-6 if x[1] > 0 else 20), "x", "ink", ' font-weight="600"')


part(230, "One mirror image leaves the circle, two stay", "x = (0, 1)", (0, 1),
     [((0, -7), "no", 14, 5, "start"), ((3.2, 2.6), "in", 72, -14, "middle"), ((-3.2, 2.6), "in", -72, -14, "middle")])
part(670, "For this point all three stay", "x = (0, \u22121), where the heights meet", (0, -1),
     [((0, -5), "in", 14, 22, "start"), ((4.8, 1.4), "in", 14, 0, "start"), ((-4.8, 1.4), "in", -14, 0, "end")])
add('<circle class="in" cx="284" cy="496" r="7"/>')
text(298, 501, "mirror image in the circle or on it")
add('<circle class="no" cx="566" cy="496" r="7"/>')
text(580, 501, "outside")
add("</svg>")
print("\n".join(out))
