"""Draw figure.svg for the README: GP(3,1) and GP(9,3) with the labels of the table."""
from math import cos, sin, pi
from graphs import petersen, coprime

def draw(n, s, lab, cx, cy, ro, ri, caption):
    assert coprime(lab, petersen(n, s), max(lab))
    at = [(cx+q*sin(2*pi*i/n), cy-q*cos(2*pi*i/n)) for q in (ro, ri) for i in range(n)]
    out = [f'<line x1="{at[a][0]:.1f}" y1="{at[a][1]:.1f}" x2="{at[b][0]:.1f}" y2="{at[b][1]:.1f}" stroke="#555" stroke-width="1.6"/>'
           for a, b in petersen(n, s)]
    for (x, y), l in zip(at, lab):
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="15" fill="{"#cfd8e6" if l % 2 == 0 else "#fff"}" stroke="#222" stroke-width="1.6"/>')
        out.append(f'<text x="{x:.1f}" y="{y+5:.1f}" text-anchor="middle">{l}</text>')
    return out+[f'<text x="{cx}" y="{cy+ro+(48 if n > 3 else 2)}" text-anchor="middle">{caption}</text>']

body = draw(3, 1, [2, 1, 3, 5, 4, 7], 170, 215, 145, 60, '6 points, largest number 7')
body += draw(9, 3, [2, 9, 16, 1, 10, 17, 3, 8, 15, 5, 14, 21, 4, 11, 20, 7, 13, 19], 510, 180, 150, 95, '18 points, largest number 21')
print('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 700 395" width="700" height="395" font-family="Helvetica,Arial,sans-serif" font-size="15">')
print('<rect width="700" height="395" fill="#fff"/>')
print('\n'.join(body))
print('</svg>')
