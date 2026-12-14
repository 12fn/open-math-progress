import R6by
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

set_option exponentiation.threshold 2500
set_option maxRecDepth 8000

theorem adjusted (hj : Flex.atLeast K s ≤ j) (hm : m ≤ p^2*cutoff j^(4*s)) :
    16*(m*Joint.budget K s j) ≤ p^2*cutoff j^(4*s+498) := by
  have hz : 2 ≤ cutoff j := cutoff_le j
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hz 4) (Nat.mul_le_mul hm (Flex.budget_le hj)))
  rw [show (4*s+498) = 4*s+1+4+493 by omega,pow_add,pow_add,pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
    (pow_pos (by omega : 0 < cutoff j) 493)))
  exact le_of_eq (by ring)

set_option maxHeartbeats 500000 in
theorem bound_start (g : Room n H p j K s) (f : branch c n (cutoff j) p)
    (hj : Flex.atLeast K s ≤ j) (hs : 10000 ≤ s) (hn : cutoff j^(120*s) ≤ 8*n+1)
    (hh : (8*n+1)^249 ≤ H^1000) (hp : 0 < m) (hm : m ≤ p^2*cutoff j^(4*s)) :
    16 ≤ start H m K s j ∧ (8*n+1)^14 ≤ (start H m K s j)^1000 := by
  have hb : 0 < Joint.budget K s j := by unfold Joint.budget MainWeight.cap; positivity
  have ht := adjusted hj hm
  have hw : 16 ≤ start H m K s j :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hp hb)).mpr (ht.trans g.length)
  refine ⟨hw,?_⟩
  let W := start H m K s j
  have hu : H ≤ W * (p^2*cutoff j^(4*s+498)) := by
    apply le_trans (Nat.lt_mul_div_succ H (Nat.mul_pos hp hb)).le
    change _*(W+1) ≤ _
    apply le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [mul_comm W,mul_comm 16,mul_assoc (m*_)]
    exact Nat.mul_le_mul_left _ (by unfold W;omega)
  have he := hh.trans (Nat.pow_le_pow_left hu 1000)
  rw [mul_pow] at he
  have h₁ := he.trans (Nat.mul_le_mul_left _ (total_step f hs (cutoff_le j) hn))
  rw [show 249 = 14+235 by rfl,pow_add] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (pow_pos (Nat.succ_pos (8*n)) 235)

end
end Divide

end A262954
