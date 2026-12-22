import TwinData
namespace Twin
open Fr
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def minus (x y : Nat) := (x%5+5-y%5)%5 + 5*((x/5%5+5-y/5%5)%5)
def hor (x y : Nat) := x/25*25 + minus x y
def shape :=
  B.length == 2 && B.all (fun col =>
    col.length == 25 && hist col.flatten == hist (List.range 125) &&
    col.all (fun b => b.length == 5 && b.all (· < 125))) &&
  E.length == 74 && E.all (fun b => b.length == 5 && b.zipIdx.all fun (x,j) => x < 125 && x/25 == j)
def rowCheck :=
  let w := B.flatMap fun col => col.zipIdx.flatMap fun (b,r) => b.map fun x => hor x r
  let v := w ++ E.flatten
  let h := hist v
  (List.range 125).all fun i =>
    let c := (h / 2^(12*i)) % 4096
    c == 4 || c == 5
def meetCheck (j : Nat) :=
  let d := (B.flatten ++ E).flatMap fun b =>
    b.flatMap fun x => if x/25 == j then (b.filter (· != x)).map (fun y => hor y x) else []
  hist d == 4 * hist ((List.range 125).filter (· != 25*j))
def layers (b : Block) := b.map (· / 25)
def anchor (b : Block) :=
  let tags := layers b
  ((List.range 5).filter (fun j => tags.count j == 1)).headD 5
def simpleCheck :=
  let all := B.flatten ++ E
  all.all (fun b => anchor b < 5) &&
  unique (all.map fun b =>
    let x := (b.filter (fun i => i/25 == anchor b)).headD 0
    (b.map fun y => 2^(hor y x)).sum)
theorem parts : shape = true := by decide +kernel
theorem freq : rowCheck = true := by decide +kernel
theorem pairs : (List.range 5).all meetCheck = true := by decide +kernel
theorem distinct : simpleCheck = true := by decide +kernel
#print axioms parts
#print axioms freq
#print axioms pairs
#print axioms distinct
end Twin
