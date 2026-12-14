import R6cj
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


def reduced (w U X Y Z H : ℕ) :=
  series w fourth X (Nat.log 2 X + 1) *
    ((series w tri Y (Nat.log 2 Y + 1) *
      (series w quad Z (Nat.log 2 Z + 1) + series w plus H (Nat.log 2 H + 1))) %
        (1 <<< (w*U)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked25000001 : checkBits 20 16777217 25000001 (reduced 20 25000001 71 7071 5001 1768) := by
  unfold checkBits
  decide +kernel

end Pack


