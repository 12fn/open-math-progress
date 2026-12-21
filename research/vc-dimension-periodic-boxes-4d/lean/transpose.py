"""Reformat endpoint numerators as bit columns for Lean. Run from lean/."""
from pathlib import Path
import sys

def transpose(path):
    rows = [bytes.fromhex(line) for line in path.read_text().splitlines()]
    if len(rows) != 65536 or any(len(row) != 8 or max(row) >= 64 for row in rows):
        raise ValueError("expected 65536 rows of eight six-bit endpoints")
    lines = ['import Planes', '', 'namespace Periodic', '']
    for j in range(8):
        name = ('a' if j % 2 == 0 else 'b') + str(j // 2)
        words = []
        for k in range(6):
            bits = ''.join(str((row[j] >> k) & 1) for row in reversed(rows))
            words.append('0x' + format(int(bits, 2), 'x'))
        lines.append('def ' + name + ' : List ℕ := [\n  ' + ',\n  '.join(words) + ']\n')
    lines.append('end Periodic\n')
    return '\n'.join(lines)

if __name__ == '__main__':
    output = Path('Data.lean')
    source = Path('../cert/boxes.hex')
    if sys.argv[1:] == ['--check']:
        if output.read_bytes() != transpose(source).encode():
            raise ValueError('Data.lean differs from the transposed certificate')
    else:
        output.write_text(transpose(Path(sys.argv[1]) if len(sys.argv) > 1 else source))
