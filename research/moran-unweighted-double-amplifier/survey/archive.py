"""Optional certificate codec. Decoded files are checked from scratch by verify.py.
Use arm exchange, matrix symmetry, sixth differences and xz. When compressing
we choose one representative per orbit, even for last-digit solver discrepancies.
"""
import lzma
import sys
from array import array
from itertools import accumulate
from pathlib import Path

pack = sys.argv[1]=="pack"
if not pack and sys.argv[1]!="unpack":
    sys.exit("usage: python3 survey/archive.py pack|unpack DIRECTORY")
folder = Path(sys.argv[2])
archive = Path(__file__).resolve().parent.parent/"cert/survey.xz"
folder.mkdir(exist_ok=True)


def convert(f, leaf, length):
    p = 1+leaf
    a = length+3
    n = p+2*a
    path = folder/f"{leaf}_{length}"
    with path.open("rb" if pack else "wb") as g:
        for _ in range(4):
            if pack:
                rows = [list(map(int,g.readline().split())) for i in range(n)]
            else:
                rows = [[0]*n for i in range(n)]
            for i in range(p+a):
                ids = list(range(i))
                if i>=p:
                    ids.extend(range(p+a,i+a+1))
                if pack:
                    seq = [rows[i][j] for j in ids]
                    for k in range(6):
                        seq = [t-u for t,u in zip(seq,[0]+seq)]
                    chunk = array("q",seq)
                    if sys.byteorder!="little":
                        chunk.byteswap()
                    f.write(chunk.tobytes())
                else:
                    chunk = array("q")
                    chunk.frombytes(f.read(8*len(ids)))
                    if sys.byteorder!="little":
                        chunk.byteswap()
                    seq = list(chunk)
                    for k in range(6):
                        seq = list(accumulate(seq))
                    for j,t in zip(ids,seq,strict=True):
                        rows[i][j]=rows[j][i]=t
                        if i>=p:
                            u = j if j<p else j+a if j<p+a else j-a
                            rows[i+a][u]=rows[u][i+a]=t
            if not pack:
                for row in rows:
                    g.write((" ".join(map(str,row))+"\n").encode())


with lzma.open(archive,"wb" if pack else "rb",preset=2 if pack else None) as f:
    for leaf,lengths in [(1,[*range(121),150,180,200,240,300]),(0,range(121))]:
        for length in lengths:
            convert(f,leaf,length)
    if not pack and f.read(1):
        sys.exit("unexpected trailing data")
