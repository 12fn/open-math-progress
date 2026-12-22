import Std
set_option maxHeartbeats 0
namespace F61
def p := 61
def B : List Nat := [1, 33, 5, 16, 8]
def K : List Nat := [1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60]
def c := 52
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
end F61
