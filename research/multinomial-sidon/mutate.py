"""Exercise both certificate checkers on semantically false claims."""
from pathlib import Path
import sys, subprocess, tempfile
from math import comb

def rejected(args, reason):
    r = subprocess.run(args,capture_output=True,text=True)
    if r.returncode != 1 or reason not in r.stderr:
        raise RuntimeError(f"unexpected mutation result: {r}")
    print("rejected:", reason)

def test(n, binary, folder):
    w = Path(f'certs/{n}.txt').read_text().split()
    bad = folder/'bad.txt'
    args = [sys.executable,'check_lower.py',str(n),str(len(w)),str(bad)]
    bad.write_text(' '.join(w[:-1]+w[:1]))
    rejected(args,'duplicate or outside')
    # A lifted collision (10,20,30) from order 5. Use values in the
    # correct universe, keep the requested size and keep them distinct.
    triple = [str(x*comb(n,5)) for x in (10,20,30)]
    bad.write_text(' '.join(triple+[x for x in w if x not in triple][:len(w)-3]))
    rejected(args,'repeated positive difference')
    a = list(map(int,Path(f'certs/{n}.ub').read_text().split()))
    # Move the jump immediately preceding the first plateau one
    # position to the right. The sequence still has valid increments.
    p = next(i for i in range(1,len(a)) if a[i]==a[i-1])
    a[p-1] -= 1
    bad.write_text(' '.join(map(str,a)))
    rejected([binary,str(n),str(a[-1]),str(bad)],'prefix admits forbidden cardinality')

if __name__ == '__main__':
    if len(sys.argv)==3:
        rejected([sys.argv[2],"--mutate"],"bad byte truth table")
    with tempfile.TemporaryDirectory(dir='.') as d:
        bad = Path(d)/"counts.txt"
        fields = Path("certs/instances.txt").read_text().splitlines()
        fields[0] = "17 193 189 4085"
        bad.write_text("\n".join(fields))
        rejected([sys.executable,"check_data.py",str(bad)],"wrong instance statistics")
        for n in range(17,21):
            print('Order',n)
            test(n,sys.argv[1],Path(d))
