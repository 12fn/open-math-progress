import LongBand6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


lemma root (hp : 0<p) (hd : 0<d) :
    ∃ L : ℕ, 0<L ∧ p≤L^d ∧ d*log L≤log p+d := by
  have hh : ∃ k : ℕ, p≤k^d := ⟨p,Nat.le_self_pow hd.ne' _⟩
  let L := Nat.find hh
  have h : p≤L^d := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega,zero_pow hd.ne'] at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · have := log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)
    simp [h₁];positivity
  have h₂ : (L-1)^d<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have : 0<L-1 := by omega
  have hv := log_le_log (show 0<((L-1:ℕ):ℝ)^d by positivity)
    (show ((L-1:ℕ):ℝ)^d≤p by exact_mod_cast h₂.le)
  have ht := log_le_log (show 0<(L:ℝ) by positivity)
    (show (L:ℝ)≤2*(L-1:ℕ) by exact_mod_cast (show L≤2*(L-1) by omega))
  rw [log_pow] at hv
  rw [log_mul (by positivity) (by exact_mod_cast (by omega : L-1≠0))] at ht
  have he := mul_le_mul_of_nonneg_left
    (show log L≤1+log (L-1:ℕ) by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) d)
  linarith

lemma large (hp : 0<p) (hl : 0<L) (hd : 20≤d) (hu : 2*(2*d+2)≤10^9) (he : 10^35≤log p)
    (ha : p≤L^(2*(2*d+2))) (hb : (2*(2*d+2:ℕ):ℕ)*log L≤log p+(2*(2*d+2:ℕ):ℕ)) :
    4*10^24≤p ∧ 10^11≤L ∧ 10^24≤log L ∧ L^(2*d+12)<p := by
  have hi := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^(2*(2*d+2)) by exact_mod_cast ha)
  rw [log_pow] at hi
  have hf : ((2*(2*d+2):ℕ):ℝ)≤10^9 := by exact_mod_cast hu
  have hl' := log_nonneg (show (1:ℝ)≤L by exact_mod_cast hl)
  have hx : 10^24≤log L := by
    linarith only [hi,he,mul_le_mul_of_nonneg_right hf hl']
  refine ⟨?_,?_,hx,?_⟩
  · have h : (4:ℝ)*10^24≤p := by linarith [log_le_sub_one_of_pos (show 0<(p:ℝ) by positivity)]
    exact_mod_cast h
  · have h : (10:ℝ)^11≤L := by linarith [log_le_sub_one_of_pos (show 0<(L:ℝ) by positivity)]
    exact_mod_cast h
  suffices (L:ℝ)^(2*d+12)<p by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  have hh : ((2*d+12:ℕ):ℝ)+1≤((2*(2*d+2):ℕ):ℝ) := by exact_mod_cast (show 2*d+12+1≤2*(2*d+2) by omega)
  linarith only [mul_le_mul_of_nonneg_right hh hl',hb,hx,hf]

end FourSquareRefinement.LongSum
