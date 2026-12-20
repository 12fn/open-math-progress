"""Check the local exclusion sets and mutate their numerators."""
from pathlib import Path
import os
import subprocess
import tempfile


def verify(exe, data):
    result = subprocess.run([exe], input=data, check=True, text=True, capture_output=True)
    outputs = result.stdout.splitlines()
    if len(outputs) != 4:
        raise RuntimeError("wrong number of rows")
    lists = [[7,7,1,7,3,7,4,7,5,7,6], [7,7,1,7,2,7,3,7,4,7,5],
             [3,3,2], [5,3,1,5,2]]
    for target, (line, expected) in enumerate(zip(outputs, lists), 1):
        if list(map(int, line.split())) != expected:
            raise ValueError(f"bad exclusion list at row {target}: {line}")
    return outputs


def run():
    rows = Path('mixed.txt').read_text().splitlines()
    if rows != ['7 8 3 2 11', '7 16 17 49 61', '3 4 3 6 11', '5 16 7 4 11']:
        raise ValueError("expected the rows specified in the proof")
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as folder:
        exe = Path(folder) / 'mixed'
        subprocess.run(['g++', '-O3', '-std=c++20', 'mixed.cpp', '-o', exe],
                       check=True, env=dict(os.environ, TMPDIR=folder))
        for line in verify(exe, '\n'.join(rows) + '\n'):
            print("Verified", line)
        for i in range(4):
            bad = rows.copy()
            fields = bad[i].split()
            fields[3] = str(int(fields[3])-1)
            bad[i] = ' '.join(fields)
            try:
                verify(exe, '\n'.join(bad) + '\n')
            except ValueError as error:
                print("Rejected mutation", error)
            else:
                raise RuntimeError("mutation survived")


if __name__ == '__main__':
    run()
