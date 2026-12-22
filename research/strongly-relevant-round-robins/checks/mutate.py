"""Exercise the standalone checker on valid data and corruptions."""
import subprocess
import sys
from pathlib import Path
import tempfile
import shutil
import struct
from itertools import combinations

def run(n, source, mutual, binary="./check"):
    def check(path, reason=None):
        proc = subprocess.run([binary, str(n), str(path)]+(['mutual'] if mutual else []), capture_output=True, text=True)
        if reason is None:
            if proc.returncode != 0:
                raise RuntimeError(proc.stderr)
            print(proc.stdout.strip())
        elif proc.returncode != 1 or proc.stderr.strip() != 'REJECT ' + reason:
            raise RuntimeError((reason, proc.returncode, proc.stderr,proc.stdout))
        else:
            print('caught', reason)
    check(source)
    size = Path(source).stat().st_size
    with open(source,"rb") as src:
        data = src.read(32)
    with tempfile.TemporaryDirectory(dir='.') as d:
        path = Path(d) / 'damaged'
        shutil.copyfile(source, path)
        def damage(offset, replacement, reason):
            with path.open('r+b') as f:
                f.seek(offset)
                original=f.read(len(replacement))
                f.seek(offset)
                f.write(replacement)
            check(path, reason)
            with path.open('r+b') as f:
                f.seek(offset)
                f.write(original)
        damage(8, data[9:10], 'unavailable game')
        damage(10, bytes(4), 'inconsistent successor')
        damage(14, data[15:16], 'invalid permutation')
        damage(14+n, b'\xff'*4, 'bad leaf')
        # Corrupt the second outcome at a deep node by
        # replacing its destination by root (without touching the permutation).
        stride = 10+2*n
        for start in range(size-stride, 7, -stride):
            pos=start+6+n
            with path.open('rb') as handle:
                handle.seek(pos)
                pointer = handle.read(4)
            if pointer!=b'\xff'*4:
                damage(pos, bytes(4), 'inconsistent successor')
                break
        else:
            raise RuntimeError('no deep branch')
        # Replace the initial path by one with a runaway leader and a
        # winless player, keeping their mutual match until the end.
        # Fresh second destinations avoid any state conflict on this prefix.
        games = []
        for i,j in combinations(range(n),2):
            if i==0 and j==n-1:
                continue
            if i==0 or j==n-1 or j-i>(n-2)//2:
                games.append((j,i))
            else:
                games.append((i,j))
        games.append((n-1,0))
        prefix=bytearray()
        for z,game in enumerate(games):
            prefix.extend(game)
            for dest in (z+1,z+len(games)):
                prefix.extend(struct.pack('<I',dest))
                prefix.extend(range(n))
        damage(8, prefix, 'irrelevant participant')
        with path.open('r+b') as f:
            f.truncate(size-1)
        check(path, 'truncated')

if __name__ == "__main__":
  for s in sys.argv[1:]:
    run(int(s.removeprefix('mutual')), s+'.dag', s.startswith('mutual'))
