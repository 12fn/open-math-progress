"""Expand only the two printed tables in proof.md. No search dependencies."""
from pathlib import Path
import re


def expand(document):
    def table(tag, rows, columns):
        block = document.split('~~~'+tag+'\n')[1].split('\n~~~')[0]
        lines = block.splitlines()
        if len(lines)!=rows or any(not re.fullmatch(' '.join(['[01]{10}']*columns), line)
                                   for line in lines):
            raise ValueError("table size or alphabet")
        return [line.split() for line in lines]

    def pos(index, t):
        return 5*(index//5)+(index-t)%5

    fixed = table('fixed',9,2)
    reps = table('reps',10,3)
    output = []
    for rows in fixed:
        output.append(''.join(rows[i//5][pos(j,i)] for i in range(10) for j in range(10)))
    for col in zip(*reps):
        for t in range(5):
            for a in (col, list(zip(*col))):
                output.append(''.join(a[pos(i,t)][pos(j,t)] for i in range(10) for j in range(10)))
    return ''.join(x+'\n' for x in output).encode()


def verify(document, expected):
    if expand(document) != expected:
        raise ValueError("table mismatch")


if __name__=="__main__":
    verify(Path('proof.md').read_text(),Path('cert/mofs39').read_bytes())
    print('PASS printed tables reproduce cert/mofs39')
