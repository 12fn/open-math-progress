"""Draws four of the 18 partitions as partitions.svg, in black and white. Standard library only.

The circles come from the search in check.py. Each circle has its own kind of line,
and each grid point carries the number of its circle.
"""
import sys

sys.path.insert(0, ".")
import check  # noqa: E402

SHOW = [("abccba bdeedb ceffec ceffec bdeedb abccba", "A. The concentric partition"),
        ("abcabc adcadc baaccb deeffd ebfebf edfedf", "B. Six circles with six points each"),
        ("aabbcc aaddcc bdeedb bdffdb efddfe efbbfe", "C. Two unit squares in the corners"),
        ("abccba bdeedb decced aeffea baeeab dbffbd", "D. Sizes 8, 8, 6, 6, 4, 4")]
LINES = [("2.4", ""), ("1.8", "9 4"), ("2.4", "1 4.5"), ("1.0", ""), ("1.8", "12 4 2 4"), ("1.2", "3.5 3")]
UNIT, LEFT, TOP, WIDE, HIGH = 46, 1.3, 1.6, 7.6, 9.5


def main():
    where, solutions = check.solve_fast(6, 6, 6)
    named = {check.picture(s, 6, 6): s for s in check.classes(solutions, 6, 6)}
    w, h = round(2 * WIDE * UNIT), round(2 * HIGH * UNIT)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="Helvetica, Arial, sans-serif">',
           f'<title>Four partitions of the 6 x 6 grid into six circles</title><rect width="{w}" height="{h}" fill="white"/>']
    for number, (text, title) in enumerate(SHOW):
        x0, y0 = (number % 2 * WIDE + LEFT) * UNIT, (number // 2 * HIGH + TOP) * UNIT
        sets = sorted(named[text], key=lambda s: s & -s)          # in the order of the letters a, b, c, ...
        for c, (width, dash) in zip(sets, LINES):
            row, col, r2 = where[c]
            d = f' stroke-dasharray="{dash}"' if dash else ""
            cap = ' stroke-linecap="round"' if dash.startswith("1 ") else ""
            out.append(f'<circle cx="{x0 + float(col) * UNIT:.2f}" cy="{y0 + float(row) * UNIT:.2f}" r="{float(r2) ** .5 * UNIT:.2f}" '
                       f'fill="none" stroke="black" stroke-width="{width}"{d}{cap}/>')
        for i, letter in enumerate(text.replace(" ", "")):
            x, y = x0 + i % 6 * UNIT, y0 + i // 6 * UNIT
            out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="10.5" fill="white" stroke="black" stroke-width="1"/>'
                       f'<text x="{x:.2f}" y="{y + 5:.2f}" font-size="14" font-weight="bold" text-anchor="middle">{"abcdef".index(letter) + 1}</text>')
        out.append(f'<text x="{x0 + 2.5 * UNIT:.2f}" y="{y0 + 7.55 * UNIT:.2f}" font-size="17" text-anchor="middle">{title}</text>')
    out.append("</svg>")
    with open("partitions.svg", "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print("partitions.svg written")


main()
