"""Emit one Lean source, keeping the base read-only. No trust in this generator is required."""
import sys
from pathlib import Path
sys.path.insert(0,'.')
import formulas as f
import certify

def base(test=False):
    # Select base definitions, common lemmas and the three already sharp cases.
    src=Path('base/lean/Main.lean').read_text().splitlines()
    parts=[(1,62),(319,859)] if test else [(1,925),(940,951),(1003,1016),(1088,1101),(1155,1160)]
    for a,b in parts:
        for line in src[a-1:b]:
            print(line.replace('D+2*L ≤ s+1','D+2*L ≤ s+2'))
    if not test:print('end Cyclic')
    print(Path('lean/Color.lean').read_text())

def aff(x,y):
    d=y-x
    assert x>=0 and d>=0,(x,y)
    return str(x) if d==0 else f'({d}*u+{x})'

def combine(terms,prefix='p'):
    for i,term in enumerate(terms):
        print(f'  have {prefix}{i} := {term}')
    def tree(a,b):
        if a+1==b:return prefix+str(a)
        m=(a+b)//2
        return '('+tree(a,m)+'.plus '+tree(m,b)+')'
    return tree(0,len(terms))

def near():
    print('''
namespace Cyclic
open Finset
variable {v k N : ℕ}
set_option maxHeartbeats 4000000

def nearEnd (v N d : ℕ) : Inventory :=
  fun w => R w d + single (d+1) w + R (flat v N w) (2*(d+1))
def nearMid (d N : ℕ) : Inventory := fun w => R w N - R w d - single (d+1) w''')
    for start in range(1,6):
        b=start%4
        def data(u):
            s=start+(4*u if start>1 else 0)
            runs,pairs=f.near_scheme(*divmod(s,4)) if s>1 else ([],f.near(1))
            return [(x-1,y-x+1-2*L,L) for x,y,L in runs+[(x,y,1) for x,y in pairs]]
        s=aff(start,start+4*(start>1))
        d=aff(start-1,start-1+4*(start>1))
        typ='(u : ℕ)' if start>1 else ''
        print(f'''
theorem near{start} {typ} (eq : v = 2*(N+2*{s})+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N {d}) := by''')
        terms=[]
        for left,right in zip(data(0),data(1),strict=True):
            x,D,L=[aff(i,j) for i,j in zip(left,right)]
            terms.append(f'Pack.runRows (X := {x}) (D := {D}) (L := {L}) eq lo (by omega) (by omega)')
        term=combine(terms)
        print(f'''  refine {term}.change ?_
  intro w
  unfold nearEnd run single
  rw [RP w {d}]''')
        if b<2:
            print(f'''  have h := hook eq (by omega) w
  rw [show 2*{s}-1 = {aff(2*start-1,2*start-1+8*(start>1))} by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]''')
        else:
            print('''  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring''')
    print('''
theorem nearEnding (d : ℕ) (eq : v = 2*(N+2*(d+1))+1) (lo : k ≤ N+1) :
    Pack v k (nearEnd v N d) := by
  have h : d=0 ∨ d=4*((d-1)/4)+1 ∨ d=4*((d-1)/4)+2 ∨ d=4*((d-1)/4)+3 ∨
      d=4*((d-1)/4)+4 := by omega
  rcases h with h|h|h|h|h <;> rw [h] at eq ⊢
  · exact near1 eq lo
  · exact near2 _ eq lo
  · exact near3 _ eq lo
  · exact near4 _ eq lo
  · exact near5 _ eq lo

theorem nearComplete {d N : ℕ} (eq : v = 2*(N+2*(d+1))+1)
    (lo : k ≤ N+1) (mid : Pack v k (nearMid d N)) :
    ∃ S : STS (Fin v), Good S (Equiv.refl _) k := by
  have p := mid.plus (nearEnding _ eq lo)
  apply p.design _ (by omega)
  intro i hi hi'
  unfold nearMid nearEnd
  rw [flat_sum eq]
  have e : R (hit i) (N+2*(d+1))=1 := by
    unfold R hit
    rw [sum_eq_single_of_mem (i-1) (by rw [mem_range]; omega)]
    · rw [if_pos (by omega)]
    · intro j _ hn
      rw [if_neg (by omega)]
  omega
end Cyclic
''')

def data(r,t0,step,u):
    t=t0+step*u
    n,h=divmod(t,2)
    X,Y,M,J,pairs=f.middle(r,t,n,h,t%6,not step)
    s=t-int(r in (1,13))
    v=18*t+r
    k=(5*v+19)//18; N=v//2-2*s
    bands=[]
    e=int(M=='C')
    for a,b in ((0,t+1-e),(t+1-e,2*t+1)):
        holes=[j for j in J if a<=j<b]
        for lo,hi in zip([a]+[j+1 for j in holes],holes+[b]):
            if lo==hi:continue
            x,y=f.row(t,X,Y,M,lo)
            xx,yy=f.row(t,X,Y,M,hi-1)
            if M=='B':bands.append(('rising',x-1,y-1,hi-lo))
            if M=='A':bands.append(('sloping',x-1,yy-1,hi-lo))
            if M=='C':bands.append(('sloping',y-1,xx-1,hi-lo))
    return (v,k,s-(r==1),N),bands,[(x-1,y-1,x+y-1) for x,y in pairs]

def name(r,t0,step):
    return 'order'+str(18*t0+r)+('plus' if step else '')

def emit(r,t0,step):
    a,b=[data(r,t0,step,u) for u in (10,11)]
    def expr(x,y):
        return aff(x-10*(y-x),x-9*(y-x))
    def args(x,y):
        return [expr(i,j) for i,j in zip(x,y,strict=True)]
    v,k,s,N=args(a[0],b[0])
    ty='(u : ℕ)' if step else ''
    start=f'nearComplete (d := {s})' if r==1 else f'complete (s := {s})'
    print(f'''
namespace Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
theorem {name(r,t0,step)} {ty} :
    ∃ S : STS (Fin {v}), Good S (Equiv.refl _) {k} := by
  apply {start} (N := {N}) (by omega) (by omega){'' if r==1 else ' (by omega)'}
  have odd : {v}%2=1 := by omega''')
    terms=[]
    if r in (9,15):
        print(f'  have dvd : {v}%3=0 := by omega')
        D=certify.family(r,t0,step)
        def val(x):
            return aff(x.b-1,x.b+x.a-1)
        single=' + '.join(f'single {val(d)} w' for d in D)
        color=[]
        for x,y,z,i in f.decode(r,t0%6 if step else -t0,D):
            j=(i+x.b)%3
            l=i if x+y==z else (i+x.b+y.b)%3
            color.append(f'CP.row (k := {k}) (x := {val(x)}+1) (y := {val(y)}+1) (z := {val(z)}+1) (i := {i}) (j := {j}) (l := {l}) odd dvd (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by split <;> omega)')
        joined=combine(color,'c')
        print(f'''  have col : Pack {v} {k} (fun w => {single}) := by
    refine {joined}.forget ?_
    intro w
    simp only [single_eq]
    ac_rfl''')
        terms.append('col')
    for left,right in zip(a[1],b[1],strict=True):
        assert left[0]==right[0]
        x,y,L=args(left[1:],right[1:])
        terms.append(f'{left[0]} (k := {k}) (X := {x}) (Y := {y}) (L := {L}) odd (by omega) (by omega)')
    for x,y in zip(a[2],b[2],strict=True):
        i,j,z=args(x,y)
        terms.append(f'insertRow (k := {k}) (x := {i}) (y := {j}) (z := {z}) odd (by omega) (by omega) (by omega) (by omega)')
    term=combine(terms)
    extras=('rise,' if a[1][0][0]=='rising' else 'slope,') if a[1] else ''
    print(f'''  refine {term}.change ?_
  intro w
  simp only [{ 'nearMid' if r==1 else 'middle'},{extras}single,RP]
  ring_nf
end Cyclic''')

if __name__=='__main__':
    test='test' in sys.argv
    base(test)
    near()
    for fam in ([(1,2,2),(13,2,0),(9,8,6),(9,5,6)] if test else f.families):emit(*fam)
    if not test:
        from finish import finish
        finish()
