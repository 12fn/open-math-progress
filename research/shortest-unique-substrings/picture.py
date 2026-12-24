"""Draws picture.svg: the shortest unique substrings between two tags of the six-letter word with v = 3.
Standard Python only. Run: python3 picture.py > picture.svg"""
v, k = 3, 6
word, kind = [], []
for K in (37, 38):
    s = format(K, "06b")
    word += [*s[:v], *(s[i] + s[i + v] for i in range(v)), *s[v:]]
    kind += ["a"] * v + ["t"] * v + ["b"] * v
W, X0, Y0 = 44, 54, 92
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Twelve shortest unique substrings on nine letters</title>
<desc id="d">Two blocks of a word with six letters, for the numbers 37 = 100101 and 38 = 100110. Each block has the three binary digits
of the first half, then three pairs of digits, then the three digits of the second half. Bars below the word show the shortest unique
substrings: the three pairs of a block, six longer ones that start or end at such a triple, and five of length six between the triples.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.one{fill:#efefef}.pair{fill:#cfe2f8}.num{stroke:#b9b9b9}
.tag{fill:#257de0}.ext{fill:#8fbdf0}.mid{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.one{fill:#2c2c2c}.pair{fill:#1d3e63}
.num{stroke:#5c5c5c}.tag{fill:#4a9bf0}.ext{fill:#2f618f}.mid{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="480"/>''')
for b, K in enumerate((37, 38)):
    x = X0 + 9 * W * b
    add(f'<path class="num" d="M{x + 3} 56H{x + 9 * W - 3}"/>')
    add(f'<text class="ink" x="{x + 4.5 * W:.0f}" y="44" text-anchor="middle" font-weight="600">block of {K} = {K:06b}</text>')
for i, (c, t) in enumerate(zip(word, kind)):
    add(f'<rect class="{"pair" if t == "t" else "one"}" x="{X0 + i * W + 2}" y="{Y0 - 26}" width="{W - 4}" height="38" rx="5"/>')
    add(f'<text class="ink" x="{X0 + (i + .5) * W:.0f}" y="{Y0 - 2}" text-anchor="middle" font-weight="600">{c}</text>')
bars = [("tag", 3, 6), ("tag", 12, 15)] + [("ext", 3, 6 + d) for d in (1, 2, 3)] + [("ext", 12 - d, 15) for d in (3, 2, 1)]
bars += [("mid", i, i + k) for i in range(4, 9)]
y = Y0 + 32
for i, (c, a, b) in enumerate(bars):
    if c == "tag" and a == 12:
        y -= 20
    if c != "tag" and bars[i - 1][0] != c:
        y += 8
    if c == "ext" and a < 12 and a > 3:
        if a == 9:
            y -= 60
    add(f'<rect class="{c}" x="{X0 + a * W + 2}" y="{y}" width="{(b - a) * W - 4}" height="12" rx="4"/>')
    y += 20
y += 26
for c, s in (("tag", "one for each triple of pairs: length 3"), ("ext", "six that start or end at a triple: lengths 4, 5, 6"),
             ("mid", "five in the middle: length 6")):
    add(f'<rect class="{c}" x="{X0}" y="{y - 11}" width="28" height="12" rx="4"/><text class="ink" x="{X0 + 38}" y="{y}">{s}</text>')
    y += 24
add(f'<text class="sub" x="{X0}" y="{y + 4}">From one triple to the next there are 9 letters and 1 + 6 + 5 = 12 shortest unique substrings.</text>')
add("</svg>")
print("\n".join(out))
