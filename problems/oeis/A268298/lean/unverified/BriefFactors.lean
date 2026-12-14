import BriefTop
open Finset OMA.S_oeis_a268298
namespace A268298

def checkWeights (W : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => W%(i+1)==0 && checkWeights W i

lemma checkWeights_dvd {W n : ℕ} (h : checkWeights W n=true) (i : ℕ) (hi : 0 < i) (hu : i ≤ n) :
    i ∣ W := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkWeights,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he : i=n+1
    · subst i;exact Nat.dvd_of_mod_eq_zero h.1
    exact ih h.2 (by omega)
