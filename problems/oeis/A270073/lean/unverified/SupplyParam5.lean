import SupplyBuild5
namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

lemma parameter {p : ℕ} (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ p≤L^100 ∧ L^100≤2^100*p := by
  have hh : ∃ k : ℕ, p≤k^100 := ⟨p,Nat.le_self_pow (by decide) _⟩
  let L := Nat.find hh
  have h : p≤L^100 := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega] at h;norm_num at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · rw [h₁,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : (L-1)^100<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have ht := Nat.pow_le_pow_left (show L≤2*(L-1) by omega) 100
  rw [mul_pow] at ht
  exact ht.trans (Nat.mul_le_mul_left _ h₂.le)

lemma giant (hl : 0<L) (he : 100≤log L) : 10^10≤L := by
  have ht : log (10:ℝ)≤9 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  by_contra! h
  have hh := log_le_log (show 0<(L:ℝ) by positivity) (show (L:ℝ)≤10^10 by exact_mod_cast h.le)
  rw [log_pow] at hh
  norm_num at hh
  linarith

lemma param_log {p : ℕ} (hp : 0<p) (hl : 0<L) (h : L^100≤2^100*p) :
    100*log L≤log p+70 := by
  have hh := log_le_log (show 0<(L:ℝ)^100 by positivity)
    (show (L:ℝ)^100≤2^100*p by exact_mod_cast h)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  linarith [log_two_lt_d9]

lemma power_room {p : ℕ} (hl : 10^10≤L) (h : L^100≤2^100*p) :
    L^60≤p := by
  have hh : 2^100≤L^40 := (by decide : 2^100≤(10^10:ℕ)^40).trans (Nat.pow_le_pow_left hl _)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^100 by positivity)
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [← pow_add];exact h)

end FourSquareRefinement.Window
