"""Print the table of 30 rows as it stands in the paper, one row per line: t, regular digits, last digits or -."""
import re, sys
rows = {}
for t, a, b in re.findall(r'(\d+)&\d+&\\ro\{(\d{6})\}&(\\ro\{\d{6}\}|--)', open(sys.argv[1]).read()):
    rows[int(t)] = (a, re.sub(r'\D', '', b) or '-')
assert sorted(rows) == list(range(30))
for t in range(30): print(t, *rows[t])
