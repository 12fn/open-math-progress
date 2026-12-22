from pathlib import Path
def pack(s,bits):
    return hex(sum(x<<(bits*i) for i,x in enumerate(s)))
print('''import Balance
open Circle
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000''')
def emit(n,s,loops):
    key='full' if loops else 'order'+str(n)
    flag=str(loops).lower()
    print(f'def {key} := digit 6 {pack(s,6)}')
    for d in [1,2,3]:
        inv=[0]*(n*n)
        for i,a in enumerate(s):
            inv[a*n+s[(i+d)%len(s)]]=i
        print(f'def {key}I{d} : Nat := {pack(inv,11)}')
        print(f'theorem {key}T{d} : test {n} {flag} {key} {d} {key}I{d} = true := by decide +kernel')
    print(f'''theorem {key}Exists : ∃ s, Balanced {n} {flag} s := by
  refine ⟨{key}, certify (fun d => if d = 1 then {key}I1 else if d = 2 then {key}I2 else {key}I3) ?_⟩
  intro d h e
  have cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases cases with rfl|rfl|rfl
  · exact {key}T1
  · exact {key}T2
  · exact {key}T3
#print axioms {key}Exists''')
for line in Path('../rows.txt').read_text().splitlines():
    n,*r=map(int,line.split())
    emit(n,[u for j in range(n-1) for u in [n-1]+[(x+j)%(n-1) for x in r]],False)
emit(27,list(map(int,Path('../strong.txt').read_text().split())),True)

def emit_perm(q,f):
    n=q*q
    p=list(map(int,Path('../'+f+'.txt').read_text().split()))
    def inv(a):
        b=[0]*len(a)
        for i,x in enumerate(a):
            b[x]=i
        return pack(b,10)
    z='p'+str(q)
    print(f'def {z} := digit 10 {pack(p,10)}')
    tour=[0]
    for _ in range(n-1):tour.append(p[tour[-1]])
    print(f'theorem {z}Cycle : tourTest {n} {z} {pack(tour,10)} {inv(tour)} = true := by decide +kernel')
    print(f'#print axioms {z}Cycle')
    def h(i,l):
        return sum((i//j%3 + l*(i//q//j%3))%3*j for j in (1,3,9) if j<q)
    for l in range(3):
        for r in range(l+1):
            a=[q*h(i,l)+h(p[i],r) for i in range(n)]
            print(f'theorem {z}Proj{l}{r} : permTest {n} (projection {q} {z} {l} {r}) {inv(a)} = true := by decide +kernel')
            print(f'#print axioms {z}Proj{l}{r}')
    a=p[0]
    d=p[a]
    opp=sum((-(a//i%3))%3*i for i in [1,3,9,27,81,243] if i<n)
    print(f'theorem {z}Signs : {z} 0 = {a} ∧ {z} {a} = {d} ∧ opposite {q} {a} = {opp} ∧ {opp} ≠ {a} ∧ {opp} ≠ {d} := by decide +kernel')
    print(f'#print axioms {z}Signs')

emit_perm(9,'nine')
emit_perm(27,'join')
print('''theorem agreement : every (fun i => every (fun j =>
    decide (order27 (675+i) = order27 (675+j) ↔ full (82+i) = full (82+j))) 15) 15 = true := by decide +kernel
#print axioms agreement''')
