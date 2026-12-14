import J67
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

open A239428.Basis (defect)

def tower : ℕ → ℕ
  | 0 => 2^150
  | j+1 => 2^(tower j)

theorem tower_large (j : ℕ) : 2^150 ≤ tower j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [tower]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shrink (hn : n ≤ (tower (j+1))^3) :
    2^127*(2^116+(order n)^2) ≤ (tower j)^3 := by
  rw [tower,← pow_mul] at hn
  have ht : order n ≤ tower j*3 := (Nat.log_mono_right hn).trans
    (Nat.log_pow (by decide : 1 < 2) _).le
  have hh := tower_large j
  have hm : 2^116 ≤ tower j^2 := (show 2^116 ≤ tower j by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 2^127*(tower j^2 + (tower j*3)^2) := by gcongr
    _ = 2^127*10 * tower j^2 := by ring
    _ ≤ tower j * tower j^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm

set_option exponentiation.threshold 600 in
theorem iterated (hn : n ≤ (tower j)^3) : defect n ≤ 2048+cost*j := by
  induction j generalizing n with
  | zero =>
    rw [tower,← pow_mul] at hn
    have ht : order n ≤ 150*3 := (Nat.log_mono_right hn).trans
      (Nat.log_pow (by decide : 1 < 2) _).le
    exact (Coarse.initial (by omega)).trans (Nat.le_add_right ..)
  | succ j ih =>
    by_cases h : 53 ≤ n
    · obtain ⟨m,_,_,hm,he⟩ := reduce h
      rw [Nat.mul_succ,← add_assoc]
      exact he.trans (Nat.add_le_add_right (ih (hm.trans (shrink hn))) _)
    simp [defect,h]

end
end A239428.Spread
