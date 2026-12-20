"""Rebuild both certificates. Run from the project root. Verification never imports this."""
import json
from tree import apply,closure,leaf
from quotient import cls
from branch import potential

labels=['0ABCTLRD','0ABCLRDablr']
h=closure()
print(len(h), 'reachable pairs')
data={'p':None,'modes':[]}

def tab(xs,key):
    if len(xs)==1: return xs[0]
    def chain(lo,hi):
        if lo+1==hi:return xs[lo]
        k=(lo+hi)//2
        return f'(if {key}.val < {k} then {chain(lo,k)} else {chain(k,hi)})'
    return chain(0,len(xs))
def table(xss):
    return 'fun a b =>\n    '+tab([tab([str(y) for y in xs],'b') for xs in xss],'a')

with open('lean/Tables.lean','w') as out:
 def write(s): print(s,file=out)
 write('''import Machine

-- Finite certificate from discovery/make.py. Every entry used for the
-- proof is subject to the kernel checks in Checks.lean.
namespace HexTree
''')
 for i,(name,m) in enumerate(zip('GI',labels)):
    s=sorted({p[i] for p in h})
    d={}
    def move(z,*v):
        y,b=apply(i,z,*v)
        key=z+''.join(cls(i,x) for x in v)
        val=cls(i,y),b
        assert d.setdefault(key,val)==val
        return (s.index(y),b+len(v)-1)
    n=len(s)
    one=[[move(z,x) for x in s] for z in 'ASR']
    fork=[[move('F',x,y) for y in s] for x in s]
    ind=lambda x:m.index(cls(i,x))
    def small(z,*v):
        a,b=d[z+''.join(v)]
        return (m.index(a),b+len(v)-1)
    grone=[[small(z,a) for a in m] for z in 'ASR']
    grfork=[[small('F',a,b) for b in m] for a in m]
    rows=[[x+1 for x in v]+[0]*i for v in s]
    data['modes'].append(dict(labels=m,profiles=[[cls(i,x),*x] for x in s],
        unary=[[list(d[z+a]) for z in 'ASR'] for a in m],
        binary=[[list(d['F'+a+b]) for b in m] for a in m]))
    for what,k,tip,u,f in [('Raw',n,s.index(leaf[i]),one,fork),('Small',len(m),0,grone,grfork)]:
        write(f'def {name}{what} : Machine (Fin {k}) where\n  tip := {tip}\n  one := {table(u)}\n  fork := {table(f)}\n')
    write(f'''def {name} : System (Fin {n}) (Fin {len(m)}) where
  raw := {name}Raw
  compact := {name}Small
  row := {table(rows)}
  label := fun a => {tab([str(ind(x)) for x in s],"a")}
  finalCost := fun a => if a.val == {m.index("C")} then 1 else 2
''')
 pot=potential(data["modes"],7,1,0)
 data["p"]=pot
 write(f'def p : Fin 8 → Fin 11 → Nat := {table(pot)}\n\nend HexTree')
 data['q']=potential(data['modes'],8,2,3)
 with open('lean/ExtraTable.lean','w') as aux:
    print('import Tables\nnamespace HexTree\n',file=aux)
    print(f'def q : Fin 8 → Fin 11 → Nat := {table(data["q"])}\n\nend HexTree',file=aux)
with open('certificate.json','w') as out:json.dump(data,out,separators=(',',':'));out.write('\n')
