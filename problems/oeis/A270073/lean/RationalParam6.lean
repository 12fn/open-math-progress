import RationalFinish6
namespace FourSquareRefinement.RationalSum
open Real
variable {L p : ℕ}
set_option exponentiation.threshold 600 in
lemma initial {p : ℕ} (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ p≤L^512 ∧ L^512≤2^512*p := by
  have hh : ∃ k : ℕ, p≤k^512 := ⟨p,Nat.le_self_pow (by decide) _⟩
  let L := Nat.find hh
  have h : p≤L^512 := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega] at h;norm_num at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · rw [h₁,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : (L-1)^512<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have ht := Nat.pow_le_pow_left (show L≤2*(L-1) by omega) 512
  rw [mul_pow] at ht
  exact ht.trans (Nat.mul_le_mul_left _ h₂.le)



set_option exponentiation.threshold 600 in
lemma big (hl : 0<L) (he : 10^24≤log L) (h : L^512≤2^512*p) : 
    6400≤p ∧ 1000≤L ∧ L^270<p := by
  have hg := High.giant hl (by linarith)
  have hh : 2^512<L^242 := (show 2^512<(10^7:ℕ)^242 by decide).trans_le
    (Nat.pow_le_pow_left hg _)
  have hu : L^270<p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^512)
    apply lt_of_lt_of_le _ h
    rw [show L^512=L^242*L^270 by rw [← pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hh (by positivity)
  have ht := Nat.le_self_pow (by decide : 270≠0) L
  omega

set_option exponentiation.threshold 600 in
lemma logs (hp : 0<p) (hl : 0<L) (h : L^512≤2^512*p) :
    512*log L≤log p+512 := by
  have hh := log_le_log (show 0<(L:ℝ)^512 by positivity)
    (show (L:ℝ)^512≤2^512*p by exact_mod_cast h)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  linarith [log_two_lt_d9]

end FourSquareRefinement.RationalSum
