"""The picture of the scheme on the 8 x 8 board. The boards come from the game played in check/scheme.py.
Writes scheme.svg (README) and scheme.tikz (paper). Black, white and grey. Standard library only."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'check'))
from game import play
from scheme import even_board

M = N = 8
moves = even_board(M, N)[0].moves
boards = list(play(M, N, moves))
last = len(moves)
panels = [(last - 30, 'the staircase starts'), (last - 18, 'two columns wider'), (last - 6, 'two columns wider'), (last, 'six more tiles: lost')]
FILL = {1: 1.0, 2: 0.8, 3: 0.0}

C, GAP, TOP = 22, 24, 8
W, H = 4 * (N * C + GAP) + GAP - 8, TOP + M * C + 50
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       '<title>Four moments of a shortest lost game on the 8 by 8 board</title>', f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ['% written by figure/figure.py', r'\begin{tikzpicture}[x=0.0195cm,y=-0.0195cm]']
for p, (k, words) in enumerate(panels):
    x0 = 16 + p * (N * C + GAP)
    for r in range(M):
        for c in range(N):
            t = boards[k - 1][r][c]
            x, y = x0 + c * C, TOP + r * C
            if not t:
                svg.append(f'<rect x="{x}" y="{y}" width="{C}" height="{C}" fill="none" stroke="#bbbbbb" stroke-width="0.6"/>')
                tikz.append(rf'\draw[black!25,line width=0.3pt] ({x},{y}) rectangle ({x + C},{y + C});')
    for r in range(M):
        for c in range(N):
            t = boards[k - 1][r][c]
            x, y = x0 + c * C, TOP + r * C
            if t:
                g = round(255 * FILL[t])
                svg.append(f'<rect x="{x}" y="{y}" width="{C}" height="{C}" fill="rgb({g},{g},{g})" stroke="black" stroke-width="1"/>')
                svg.append(f'<text x="{x + C / 2}" y="{y + C / 2 + 5}" font-size="14" text-anchor="middle"' + (' fill="white" font-weight="bold"' if t == 3 else '') + f'>{2 ** t}</text>')
                tikz.append(rf'\draw[line width=0.4pt,fill=black!{round(100 * (1 - FILL[t]))}] ({x},{y}) rectangle ({x + C},{y + C});')
                tikz.append(rf'\node[inner sep=0pt,font=\footnotesize{",text=white" if t == 3 else ""}] at ({x + C / 2},{y + C / 2}) {{{2 ** t}}};')
    x, y = x0 + N * C / 2, TOP + M * C
    svg.append(f'<text x="{x}" y="{y + 20}" font-size="14" font-weight="bold" text-anchor="middle">{k} tiles dropped</text>')
    svg.append(f'<text x="{x}" y="{y + 38}" font-size="13" text-anchor="middle">{words}</text>')
    tikz.append(rf'\node[inner sep=0pt,font=\small] at ({x},{y + 18}) {{{k} drops}};')
svg.append('</svg>')
tikz.append(r'\end{tikzpicture}%')
for name, lines in (('scheme.svg', svg), ('scheme.tikz', tikz)):
    with open(os.path.join(here, name), 'w') as f:
        f.write('\n'.join(lines) + '\n')
print('drops at the four moments:', *(k for k, _ in panels))
