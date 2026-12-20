"""Write Lean data as binary numerals, with the first column at bit zero."""
from pathlib import Path

rows = Path('family.txt').read_text().splitlines()
if len(rows) != 288 or any(len(r) != 36 or set(r)-set('+-') for r in rows):
    raise ValueError('malformed family')
print('-- First column on the right. A set bit means minus one.')
print('def certificate : List (List Nat) := [')
for start in range(0, len(rows), 36):
    print('  [' + ',\n   '.join('0b' + r[::-1].translate(str.maketrans('+-', '01'))
                                for r in rows[start:start+36]) +
          ('],' if start < len(rows)-36 else ']'))
print(']')
