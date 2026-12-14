import Mass
namespace A262954.Pack

def cut (D a b X Y Z H : ℕ) :=
  series 10 fourth X (Nat.log 2 X + 1) *
    (series 10 tri Y (Nat.log 2 Y + 1) *
      (series 10 (fun i => (i+a)^2-D) Z (Nat.log 2 Z + 1) +
       series 10 (fun i => 8*(i+b)^2-D) H (Nat.log 2 H + 1)))

def verify (D a b L U X Y Z H T : ℕ) : Prop :=
  let A := cut D a b X Y Z H + 510 * unitSum 10 U
  let M := 512 * (unitSum 10 U - unitSum 10 L)
  X*Y*(Z+H) + 510*U ≤ score T A ∧ A &&& M = M

end A262954.Pack
