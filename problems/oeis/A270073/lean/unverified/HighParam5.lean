import HighSupply5
namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma initial {p : ℕ} (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ p≤L^256 ∧ L^256≤2^256*p := by
  have hh : ∃ k : ℕ, p≤k^256 := ⟨p,Nat.le_self_pow (by decide) _⟩
  let L := Nat.find hh
  have h : p≤L^256 := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega] at h;norm_num at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · rw [h₁,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : (L-1)^256<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have ht := Nat.pow_le_pow_left (show L≤2*(L-1) by omega) 256
  rw [mul_pow] at ht
  exact ht.trans (Nat.mul_le_mul_left _ h₂.le)


lemma parameter (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ 100^256*p≤L^256 ∧ L^256≤200^256*p := by
  obtain ⟨k,hk,h₁,h₂⟩ := initial hp
  refine ⟨100*k,by positivity,?_,?_⟩
  · rw [mul_pow]; exact Nat.mul_le_mul_left _ h₁
  rw [mul_pow,show (200:ℕ)=100*2 by decide,mul_pow 100 2, mul_assoc]
  exact Nat.mul_le_mul_left _ h₂

lemma giant (hl : 0<L) (he : 30≤log L) : 10^7≤L := by
  have ht : log (10:ℝ)≤3 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)≤2^4)
    rw [log_pow] at hh
    norm_num at hh
    linarith [log_two_lt_d9]
  by_contra! h
  have hh := log_le_log (show 0<(L:ℝ) by positivity) (show (L:ℝ)≤10^7 by exact_mod_cast h.le)
  rw [log_pow] at hh
  norm_num at hh
  linarith

lemma param_log (hp : 0<p) (hl : 0<L) (h : L^256≤200^256*p) :
    256*log L≤log p+1500 := by
  have hh := log_le_log (show 0<(L:ℝ)^256 by positivity)
    (show (L:ℝ)^256≤200^256*p by exact_mod_cast h)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  have hu := log_le_log (by norm_num : (0:ℝ)<200) (by norm_num : (200:ℝ)≤2^8)
  rw [log_pow] at hu
  norm_num at hh hu
  linarith [log_two_lt_d9]

lemma power_room (hl : 10^7≤L) (h : L^256≤200^256*p) :
    L^144≤p := by
  have hh : 200^256≤L^112 :=
    (by decide : 200^256≤(10^7:ℕ)^112).trans (Nat.pow_le_pow_left hl _)
  apply Nat.le_of_mul_le_mul_left _ (show 0<200^256 by positivity)
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [← pow_add];exact h)

end FourSquareRefinement.High
