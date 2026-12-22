"""Write Table.lean from ../upper, ../ranges.csv and the definitions in States.lean."""
import json,csv,pathlib
P=pathlib.Path(__file__).resolve().parent
D=P.parent
s=(P/'States.lean').read_text().split('def diagram11')[0]
s+=r"""
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Height is in millionths, rounded down. The geometric inequality
-- implies h < 6000000 * (b - 1).
def bound (h : Nat) := h / 6000000 + 2

theorem use_bound (b h : Nat) (ineq : h < 6000000 * (b-1)) :
    bound h ≤ b := by
  unfold bound
  omega

structure Row where
  code : Nat
  oldLo : Nat
  oldHi : Nat
  h : Nat

def gains (rs : List Row) : Nat :=
  (rs.filter fun r => r.oldLo < bound r.h).length

def closed (rs : List Row) : List Nat :=
  (rs.filter fun r => r.oldHi == bound r.h).map Row.code

"""
rows=list(csv.DictReader((D/'ranges.csv').open()))
def code(k):return int(k[:2])*1000+int(k[4:])
for path in sorted((D/'upper').glob('*.json')):
    k=path.stem;idx=code(k)
    u=json.loads(path.read_text());p=u['pd']
    if 'mask' not in u:continue
    m=u['mask'];adj={x:[] for x in range(1,25)}
    for i,(a,b,c,d) in enumerate(p):
        if m>>i&1:b,d=d,b
        for x,y in [(a,b),(c,d)]:adj[x].append(y);adj[y].append(x)
    cs=[]
    while adj:
        x=min(adj);c=[]
        while x in adj:
            c.append(x)
            l,r=adj.pop(x)
            x=l if l in adj else r
        cs.append(c)
    s+=f"""
def p{idx} : PD := {list(map(tuple,p))}
def c{idx} : List (List Nat) := {cs}
theorem state{idx} : Witness p{idx} {m} c{idx} := by
  refine ⟨?_, unsort (fun a b => a ≤ b) ?_, unsort beforeEdge ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms state{idx}
"""
s+='\ndef rows : List Row := [\n'+',\n'.join('  ⟨%d,%s,%s,%s⟩'%(code(r['knot']),r['lower'],r['upper'],r['H_lower_micro']) for r in rows)+']\n'
closed=[11179,12113,12140,12201,12206,12227,12266,12364,12365,12669,12671,12682,12698,12766,12771,12781,12788,12819,12847,12865,12882,12883]
s+="""
theorem size : rows.length = 573 := by decide +kernel
theorem gain_count : gains rows = 572 := by decide +kernel
theorem exact_codes : closed rows = """+str(closed)+""" := by decide +kernel

#print axioms size
#print axioms gain_count
#print axioms exact_codes
#print axioms use_bound
end Crosscap
"""
(P/'Table.lean').write_text(s)
