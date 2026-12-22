"""Render record 8. The interval proof is in check.py."""
from pathlib import Path
from cmath import exp, pi

row = Path("witnesses.txt").read_text().splitlines()[7].split()
assert row[:4] == ["5", "4", "1", "0"]
reps = [complex(float(x), float(y)) for x,y in zip(row[4::2], row[5::2])]
colors = ["#17467a", "#bf4419", "#008375", "#7b529e"]
print("""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 440" width="840" height="440">
<title>Twenty bodies in four pentagons and a test for reflection</title>
<desc>Each color marks one orbit. Reflecting the innermost pentagon in the horizontal axis of the blue one sends a point to the empty circle.</desc>
<rect width="840" height="440" rx="12" fill="#fbfaf6"/>
<path d="M420 22V418" stroke="#c5ced5"/>
<g fill="#19324b" font-family="sans-serif" font-size="18" font-weight="bold" text-anchor="middle">
<text x="210" y="35">Four orbits of five bodies</text>
<text x="630" y="35">One candidate mirror</text>
</g>""")
for cx, scale, count in [(210,65,4),(630,81,2)]:
    def point(z):
        return f"{cx+scale*z.real:.2f},{235-scale*z.imag:.2f}"

    if count == 2:
        print('<path d="M448 235H812" stroke="#334c62" stroke-width="2" stroke-dasharray="7 5"/>')
        a = reps[1]
        print(f'<path d="M{point(a)} L{point(a.conjugate())}" stroke="{colors[1]}" stroke-dasharray="3 3" stroke-width="2"/>')
        x,y = point(a.conjugate()).split(',')
        print(f'<circle cx="{x}" cy="{y}" r="7" stroke="{colors[1]}" stroke-width="2.5" fill="white"/>')
    for z,color in zip(reps[:count],colors):
        poly = [point(z*exp(2j*pi*j/5)) for j in range(5)]
        print(f'<polygon points="{" ".join(poly)}" fill="none" stroke="{color}" stroke-width="1.5" opacity="0.6"/>')
        for pair in poly:
            x,y = pair.split(',')
            print(f'<circle cx="{x}" cy="{y}" r="7" fill="{color}" stroke="white" stroke-width="1.4"/>')
print("</svg>")
