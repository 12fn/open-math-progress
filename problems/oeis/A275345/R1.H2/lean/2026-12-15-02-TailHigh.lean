import RatioTail
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.mag_comp (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    magnitude s a s.sum ≤ 5*magnitude t b t.sum := by
  have he : a+s.sum = b+t.sum := by simpa using h.hd
  obtain ⟨z,_,hz,h1,heq⟩ := h.equation hl
  have hs := (tower_prefix s a hz hd le_rfl).2
  rw [heq,norm_mul,norm_pow] at hs
  have ht := (tower_prefix t b hz
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)).trans (hd.trans he.le)) le_rfl).1
  have hw := mul_le_of_le_one_left (norm_nonneg (tower (ladder t) b t.sum z))
    (pow_le_one₀ (norm_nonneg _) h1 (n := s.sum-t.sum))
  linarith

lemma ladder_upper (s : Multiset ℕ) : (ladder s s.sum : ℝ) ≤ s.sum.factorial := by
  have he := top_count s
  rw [gen_at_one] at he
  have hh : 1 ≤ (denominator s : ℤ) := by
    have hn : (denominator s : ℤ) ≠ 0 := right_ne_zero_of_mul
      (he ▸ (show (s.sum.factorial : ℤ) ≠ 0 by positivity))
    have : 0 ≤ (denominator s : ℤ) := by positivity
    omega
  have hx := le_mul_of_one_le_right (ladder_nn s s.sum) hh
  rw [ladder,he] at hx
  exact_mod_cast hx

lemma MatchAt.long_drop (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum < s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    a+s.sum ≤ t.sum+5*(t.sum+1).factorial := by
  let d := a+s.sum
  have he : b+t.sum=d := by simpa [d] using h.hd.symm
  have hm := h.mag_comp hl.le hd
  rw [magnitude,magnitude,he] at hm
  have hc : d.choose (t.sum+1) ≤ d.choose s.sum :=
    small_choose hl (by dsimp [d]; nlinarith)
  have hle : (d.choose (t.sum+1) : ℝ) ≤
      5*((t.sum.factorial : ℝ)*d.choose t.sum) :=
    (Nat.cast_le.mpr hc).trans
      ((le_mul_of_one_le_left (by positivity) (ladder_big s)).trans (hm.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ladder_upper t)
          (by positivity)) (by positivity))))
  have hi : d.choose (t.sum+1) ≤ 5*(t.sum.factorial*d.choose t.sum) := by exact_mod_cast hle
  have hn := Nat.mul_le_mul_right (t.sum+1) hi
  rw [Nat.choose_succ_right_eq] at hn
  have hq : d-t.sum ≤ 5*(t.sum+1).factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (by dsimp [d];omega : t.sum ≤ d))
    rw [Nat.factorial_succ]
    exact hn.trans (le_of_eq (by ring))
  unfold d at hq
  omega

lemma MatchAt.three_high (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (ht : 4 ≤ t.sum) (ht' : t.sum ≤ 7) : a+3 < 245 := by
  by_contra! hg
  have he : a+3 = b+t.sum := by simpa [hs] using h.hd
  have hl := h.flip.long_drop (by omega) (by nlinarith)
  rw [hs] at hl
  norm_num [Nat.factorial] at hl
  omega

end
end Granvik
