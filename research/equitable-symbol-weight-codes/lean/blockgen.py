from pathlib import Path
W=[list(map(int,x.split())) for x in Path("cert/D31.txt").read_text().splitlines()]
L=[]
for j in range(154):
    P=[x for x in range(155) if W[x][j]==0]
    r=sum(x%31 for x in P)%31
    L.append(sum(2**(31*(x//31)+(5*(x%31)-r)%31) for x in P))
out=Path('lean/BlockTemplate').read_text()+f"""
def stored : List Nat := {L}
def validate (a : Nat) : Bool :=
  population a == 5 && signat a == stored[a]!
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def part (i : Nat) := testAll (fun k => validate (11*i+k)) 11
""" + ''.join(f'theorem check{j} : part {j} = true := by decide +kernel\n' for j in range(14))
out+='theorem valOK : testAll part 14 = true := by simp [testAll,'+','.join('check'+str(i) for i in range(14))+']\n'
out+='''theorem uniqOK : stored.Nodup := by decide +kernel
#print axioms valOK
#print axioms uniqOK
end D31
'''
Path('lean/BlockData.lean').write_text(out)
