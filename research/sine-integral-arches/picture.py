"""Draws picture.svg. Pure Python; the values come from check.py."""
import sys, math
sys.argv = ['check.py', 'quick']
import check
def si(x):
    s = 0; t = x; n = 1
    while abs(t) > 1e-18 or n < x: s += t / n; t *= -x * x / ((n + 1) * (n + 2)); n += 2
    return s - math.pi / 2
ONE = 1 << check.M
vals = [ONE] + [check.zero_value('si', k)[0] for k in range(1, 28)]
A = [vals[k] + vals[k + 1] for k in range(27)]
D = [sum((-1) ** j * math.comb(m, j) * A[j] for j in range(m + 1)) / ONE for m in range(26)]
zeros = [0.0] + [(k - .5) * math.pi + math.asin(vals[k] / ONE) for k in range(1, 7)]
W, HH = 760, 520; o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HH}" font-family="sans-serif" font-size="14">', f'<rect width="{W}" height="{HH}" fill="#ffffff"/>']
T = lambda x, y, s, a='middle', c='#222222', z=14: o.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{a}" fill="{c}" font-size="{z}">{s}</text>')
X = lambda x: 50 + 34.5 * x; Y = lambda y: 78 - 88 * y
T(50, 24, 'The arches of the sine integral si(x) and their areas', 'start', z=16)
for k in range(6):
    a, b = zeros[k], zeros[k + 1]; P = [a + (b - a) * i / 60 for i in range(61)]
    o.append('<polygon fill="%s" stroke="none" points="%s"/>' % ('#f3b27a' if k == 0 else '#a9c8e8', ' '.join(f'{X(x):.1f},{Y(si(x) if 0 < i < 60 or (k == 0 and i == 0) else 0):.1f}' for i, x in enumerate(P)) + (f' {X(0):.1f},{Y(0):.1f}' if k == 0 else '')))
o.append('<polyline fill="none" stroke="#1d4f7c" stroke-width="2" points="%s"/>' % ' '.join(f'{X(i / 20):.1f},{Y(si(i / 20)):.1f}' for i in range(0, 401)))
o.append(f'<line x1="{X(0):.1f}" y1="{Y(0):.1f}" x2="{X(20):.1f}" y2="{Y(0):.1f}" stroke="#222222"/>'); o.append(f'<line x1="{X(0):.1f}" y1="{Y(.15):.1f}" x2="{X(0):.1f}" y2="{Y(-1.65):.1f}" stroke="#222222"/>')
T(X(1.5), Y(-.95), f'|A₀| = {A[0] / ONE:.3f}', "start")
for k in range(1, 6): T(X((zeros[k] + zeros[k + 1]) / 2), Y(0) + (48 if k % 2 else -36), f'|A{"₀₁₂₃₄₅"[k]}| = {A[k] / ONE:.3f}')
T(50, 268, 'Differences of order 10 to 25 of the sequence |A₀|, |A₁|, |A₂|, …', 'start', z=16)
y0 = 420; sc = 1000
o.append(f'<line x1="50" y1="{y0}" x2="740" y2="{y0}" stroke="#222222"/>')
for i, m in enumerate(range(10, 26)):
    d = D[m]; x = 62 + 43 * i; hgt = abs(d) * sc; c = '#4a86bd' if d > 0 else '#c8452c'
    o.append(f'<rect x="{x}" y="{y0 - hgt if d > 0 else y0:.1f}" width="28" height="{max(hgt, 1.5):.1f}" fill="{c}"/>')
    T(x + 14, y0 + 18 if d > 0 else y0 - 8, m, c=c)
T(62 + 43 * 7 + 14, y0 - 44, 'order 17: −0.000349', 'start', '#c8452c'); o.append(f'<line x1="{62 + 43 * 7 + 14}" y1="{y0 - 40}" x2="{62 + 43 * 7 + 14}" y2="{y0 - 24}" stroke="#c8452c"/>')
o.append('</svg>'); open('picture.svg', 'w').write('\n'.join(o) + '\n')
print([round(d, 5) for d in D])
