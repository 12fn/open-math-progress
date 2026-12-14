import R6bx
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

set_option exponentiation.threshold 5200
set_option maxRecDepth 8000

theorem large_H (hy : 2 ≤ Y) (hs : Y^10000 ≤ M) (hh : M ≤ (16*Y*H)^4) :
    M^249 ≤ H^1000 := by
  have ht : (16*Y)^1000 ≤ M := by
    have hu : 16*Y ≤ Y^5 := by
      rw [pow_succ];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy 4)
    apply (Nat.pow_le_pow_left hu 1000).trans
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by decide)) hs
  have hY : 0 < Y := by omega
  have hp : 0 < M := lt_of_lt_of_le (pow_pos hY _) hs
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← pow_succ']
  apply (Nat.pow_le_pow_left hh 250).trans
  rw [← pow_mul,mul_pow]
  exact Nat.mul_le_mul_right _ ht

theorem branch.le (f : branch c n Z p) : (p^2)^1000 ≤ (8*n+1)^201 := by
  rcases f with rfl|⟨_,f⟩
  · rw [one_pow,one_pow]; exact Nat.one_le_pow _ _ (by omega)
  have hp := f.prime.pos
  rw [← pow_mul]
  have h : (p:ℝ)^2000 ≤ (↑(8*n+1:ℕ):ℝ)^201 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have ht := f.hi
    unfold unit at ht
    linarith only [ht,Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)]
  exact_mod_cast h

theorem total_step (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) :
    (p^2 * Z^(4*s+498))^1000 ≤ (8*n+1)^235 := by
  rw [mul_pow,← pow_mul Z,show 235=201+34 by rfl,pow_add (8*n+1) 201 34]
  refine Nat.mul_le_mul f.le (le_trans ?_ (Nat.pow_le_pow_left hn 34))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem room_length (f : branch c n Z p) (hs : 10000 ≤ s)
    (hz : 1 < Z) (hn : Z^(120*s) ≤ 8*n+1) (hh : (8*n+1)^249 ≤ H^1000) :
    p^2*Z^(4*s+498) ≤ H := by
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  exact (total_step f hs hz hn).trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans hh)

end
end Divide

end A262954
