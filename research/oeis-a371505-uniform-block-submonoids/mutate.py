#!/usr/bin/env python3
"""Negative tests against the standalone checker as a command-line program."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def exercise(k, temp):
    lines = Path(f'cert/{k}.txt').read_text().splitlines()
    m = int(lines[0].split()[2])

    def reject(edits, diagnostic):
        rows = lines.copy()
        for i, line in edits.items():
            rows[i] = line
        temp.write_text('\n'.join(rows) + '\n')
        proc = subprocess.run([sys.executable, "check.py", str(k), str(temp)],
                              capture_output=True, text=True)
        if proc.returncode != 1 or 'ValueError: ' + diagnostic not in proc.stderr:
            raise RuntimeError((edits, proc.returncode, proc.stdout, proc.stderr))
        print(f'k={k} rejected {diagnostic}')

    reject({0: f'order {k + 1} {m}'}, 'header')
    reject({2: "down 1 1"}, 'order relation at 1')
    reject({m + 2: lines[m + 1]}, 'first-member list')
    total = int(lines[-1].split()[1])
    reject({-1: f'total {total + 1}'}, 'sum including empty antichain')
    # Change two nontrivial terms, keeping their sum AND the total intact.
    edits = {}
    for pos, delta in [(m + 18, 1), (m + 19, -1)]:
        _, x, c = lines[pos].split()
        edits[pos] = f'first {x} {int(c) + delta}'
    reject(edits, 'first-member count at ' + lines[m + 18].split()[1])


if __name__ == '__main__':
    with TemporaryDirectory(dir='.') as folder:
        for order in (15, 16):
            exercise(order, Path(folder) / 'bad.txt')
