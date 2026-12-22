"""Generate kernel proof scripts from cyclic certificates only."""
from pathlib import Path
import sys
rows=[23,27,31,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191]
def pack(q):
    d=0
    for a,b,i,j in reversed(q):
        d=(d<<34)+a+(b<<8)+(i<<16)+(j<<25)
    return f'({len(q)},{d})'

def write(v,ss,name):
    seen=set()
    with open(name+'.lean','w') as out:
        def put(x): print(x,file=out)
        put(f'import Verify\nopen DCW\nnamespace {name}\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000')
        def witness(a,b):
            m=b*(a-1)//4
            if a==0 or m==0:return f'(DCW.empty {a} {b})'
            label=f'has{a}_{b}'
            if (a,b) not in seen:
                seen.add((a,b))
                data=Path(f'../bases/{a}-{b}').read_text().splitlines()
                g,w,t=map(int,data[0].split())
                q=[list(map(int,l.split())) for l in data[1:]]
                hole=witness(w,t)
                ds=',\n'.join(pack(q[i:i+32]) for i in range(0,len(q),32))
                put(f'private def d{a}_{b} : List (ℕ × ℕ) := [\n{ds}]')
                put(f'theorem {label} : Has {a} {b} {m} :=\n  DCW.extend ⟨{g},{(a-w)//g},{(b-t)//g},{w},{t}⟩ d{a}_{b} (n:={m}) {hole} (by decide) (by decide +kernel) (by decide +kernel)')
            return label
        for b in ss:
            term=witness(v,b)
            put(f'theorem opt{v}_{b} : Optimal {v} {b} := DCW.optimal (by decide) {term}')
        put(f'#print axioms opt{v}_{ss[-1]}\nend {name}')

if __name__=='__main__':
    for v in map(int,sys.argv[1:]):
        write(v,range(v,v*2,2),f'Row{v}')
