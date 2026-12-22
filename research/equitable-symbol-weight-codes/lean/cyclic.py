from pathlib import Path
for p,B,c in [(31,[1,2,4,8,16],11),(61,[1,33,5,16,8],52)]:
    K=sorted({x**5%p for x in range(1,p)})
    Path(f'lean/Field{p}.lean').write_text(f'''import Std
set_option maxHeartbeats 0
namespace F{p}
def p := {p}
def B : List Nat := {B}
def K : List Nat := {K}
def c := {c}
def full (L : List Nat) (r : Nat) : Bool :=
  L.length == (p-1)*r && (List.range (p-1)).all (fun i => L.count (i+1) == r)
def differences : List Nat :=
  B.flatMap fun x => (B.filter (· != x)).flatMap fun y => K.map fun k => ((x+p-y)*k)%p
def test : Bool :=
  (List.range (p-2)).all (fun i => p%(i+2) != 0) &&
  B.length == 5 && B.all (fun x => x > 0 && x < p) &&
  K.all (fun k => k > 0 && k < p) && c > 0 && c < p &&
  full (B.flatMap fun x => K.map fun k => x*k%p) 1 &&
  full (B.flatMap fun x => K.map fun k => ((x+p-c)*k)%p) 1 &&
  full differences 4 &&
  K.all (fun k => K.all (fun l => k == l ||
    (List.range p).all (fun a =>
      (B.map fun x => (k*x+a)%p).all (fun y => (B.map fun x => (l*x)%p).contains y) == false)))
theorem checked : test = true := by decide +kernel
#print axioms checked
end F{p}
''')
