from pathlib import Path
for m in [21,26]:
    W=[list(map(int,r.split())) for r in Path(f'cert/D{m}.txt').read_text().splitlines()]
    B=[[[i for i,w in enumerate(W) if w[0]==r] for r in range(m)]]
    E=[[i for i,w in enumerate(W) if w[c]==0] for c in range(m,5*m-1)]
    s=Path('lean/D25.lean').read_text()
    s=s[s.index('set_option'):s.index('def layers')].replace('125',str(5*m)).replace('25',str(m)).replace('B.length == 2','B.length == 1').replace('E.length == 74','E.length == '+str(len(E)))
    s=s[:s.index('def minus')]+f'def minus (x y : Nat) := (x%{m}+{m}-y%{m})%{m}\n'+s[s.index('def hor'):]
    Path(f'lean/D{m}.lean').write_text(f"""import Frame
namespace Cycle{m}
open Fr
def B : List (List Block) := {B}
def E : List Block := {E}
{s}
def code (b : Block) (x : Nat) := (b.map fun y => 2^(hor y x)).sum
def simpleCheck :=
  unique ((B.flatten.flatMap fun b => (b.filter (fun x => x/{m} == b[0]!/{m})).map (code b)) ++ E.map (fun b => code b b[0]!))
theorem parts : shape = true := by decide +kernel
theorem freq : rowCheck = true := by decide +kernel
theorem pairs : (List.range 5).all meetCheck = true := by decide +kernel
theorem distinct : simpleCheck = true := by decide +kernel
#print axioms parts
#print axioms freq
#print axioms pairs
#print axioms distinct
end Cycle{m}
""")
# Two starter columns at m=20 and additive group Z5 x Z2 x Z2
m=20
W=[list(map(int,r.split())) for r in Path('cert/D20.txt').read_text().splitlines()]
B=[[[i for i,w in enumerate(W) if w[c]==r] for r in range(m)] for c in [0,20]]
E=[[i for i,w in enumerate(W) if w[c]==0] for c in range(40,99)]
s=Path('lean/D21.lean').read_text().replace('Cycle21','Cycle20')
s=s[:s.index('def B :')]+f'def B : List (List Block) := {B}\ndef E : List Block := {E}\n'+s[s.index('set_option'):]
s=s[:s.index('def minus')]+'''def minus (x y : Nat) := (x%5+5-y%5)%5 + 5*((x/5%2+y/5%2)%2) + 10*((x/10%2+y/10%2)%2)
'''+s[s.index('def hor'):]
i=s.index('def hor')
s=s[:i]+s[i:].replace('105','100').replace('21','20').replace('B.length == 1','B.length == 2').replace('E.length == 83','E.length == 59')
Path('lean/D20.lean').write_text(s)
