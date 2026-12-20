"""Write the repetitive Boolean inequalities and their instantiations."""
import json
from pathlib import Path
from search import cells
root = Path(__file__).resolve().parents[1]
G=json.loads((root/'lean/Graphs.lean').read_text().split('def exampleG')[1].splitlines()[1])
m=root/'lean/Minimum.lean'
mark='-- Local certificates'
prefix=m.read_text().split(mark)[0]
assert prefix.endswith('\n')
out = [prefix,mark]
lemmas=[]
def join(f,ids):return ' '.join(f(v) for v in ids)
def args(ids):return join(lambda i:'x'+str(i), ids)
def gate(v):return 'ok i x'+str(v)+' ('+' || ('.join('x'+str(i) for i in G[v])+' || false'+')'*len(G[v])
def cost(ids):return ' + '.join('x'+str(i)+'.toNat' for i in ids)
prev=[]
for j,(c,nxt) in enumerate(cells((0,2,1,1,0,1,0))):
    ended=sorted(set(c)-set(nxt))
    scope=sorted(set(c+prev))
    charge=sorted(c if j==0 else c[1:-1])
    lhs=f'P{j} i '+args([c[0],c[-1]]+prev) if j else 'target i'
    rhs=cost(charge)
    if nxt:
        v=c.index(nxt[0])
        prev=[c[v-1],c[v+2]]
        rhs+=f' + P{j+1} i '+args(list(nxt)+prev)
    out.extend(['',f'theorem cell{j} : ∀ (i {args(scope)} : Bool),'])
    out.extend('    '+gate(v)+' →' for v in ended)
    out.extend([f'    {lhs} ≤ {rhs} := by','  decide +kernel'])
    lemmas.append(f'  have t{j} := cell{j} i '+join(lambda v:f'(f {v})',scope)+'\n    '+join(lambda v:f'(h {v})',ended))
out.extend(['','set_option maxHeartbeats 3000000 in','theorem lower (i : Bool) (f : Fin 38 → Bool) (h : valid exampleG i f) :',
            '    target i ≤ weight f := by',*lemmas,'  rw [weightEq]',
            '  change target i ≤ ([' + ', '.join(f'f {i}' for i in range(38))+'].map Bool.toNat).sum', '  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]',
            "  simpa only [Nat.add_zero, Nat.add_assoc] using", "    "+ "".join(f"splice t{j} (" for j in range(8))+"t8"+")"*8,"", "end Hex",""])
m.write_text('\n'.join(out))
