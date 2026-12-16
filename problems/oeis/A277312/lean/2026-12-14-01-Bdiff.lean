import Babel
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma kernel_diff {s t : ℝ} (hs : 1 < s) (ht : s ≤ t) :
    AntitoneOn (fun x : ℝ => x^(-s) - x^(-t)) (Set.Ici 3) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici (3:ℝ)) :
      HasDerivAt (fun x : ℝ => x^(-s) - x^(-t))
        ((-s)*x^(-s-1) - (-t)*x^(-t-1)) x := by
    have hx' : x ≠ 0 := by have : 3 ≤ x := hx; linarith
    exact (Real.hasDerivAt_rpow_const (Or.inl hx')).sub
      (Real.hasDerivAt_rpow_const (Or.inl hx'))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx3 : 3 ≤ x := interior_subset hx
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (by linarith [Real.exp_one_lt_d9])
  have hh : t ≤ s * x^(t-s) := by
    rw [Real.rpow_def_of_pos hx0]
    have h1 := Real.add_one_le_exp (Real.log x * (t-s))
    have h2 : t-s+1 ≤ Real.exp (Real.log x * (t-s)) := by nlinarith
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos hx0 (-t-1)).le
  rw [mul_assoc,← Real.rpow_add hx0,show t-s+(-t-1) = -s-1 by ring] at h3
  linarith

lemma kernel_bound {s t x : ℝ} (hs : 1 < s) (ht : s ≤ t) (hx : 1 ≤ x) :
    x^(-s) - x^(-t) ≤ t-s := by
  have hx0 : 0 < x := by linarith
  have h : x^(-s) - x^(-t) = x^(-s)*(1 - x^(s-t)) := by
    rw [mul_sub,mul_one,← Real.rpow_add hx0,show -s+(s-t) = -t by ring]
  have h' : 1 - x^(s-t) ≤ (t-s)*x := by
    rw [Real.rpow_def_of_pos hx0]
    nlinarith [Real.add_one_le_exp (Real.log x * (s-t)),Real.log_le_sub_one_of_pos hx0]
  rw [h,Real.rpow_neg hx0.le,inv_mul_le_iff₀ (by positivity)]
  have hx' : x ≤ x^s := by simpa using Real.rpow_le_rpow_of_exponent_le hx hs.le
  exact h'.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_right hx' (by linarith)))

lemma character_tail {l : ℕ} [NeZero l] {χ : DirichletCharacter ℂ l} (hχ : χ ≠ 1)
    (a : ℕ) {f : ℕ → ℝ} (hf : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (hs : Summable fun i : ℕ => (f i : ℂ) * χ (↑(i+a) : ZMod l)) :
    ‖∑' i : ℕ, (f i : ℂ) * χ (↑(i+a) : ZMod l)‖ ≤ f 0 * (l:ℝ) := by
  have h (n : ℕ) : ‖∑ i ∈ range n, χ (↑(i+a) : ZMod l)‖ ≤ (l:ℝ) := by
    simpa only [Nat.add_comm a] using character_sum hχ a n
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat.norm
    (Eventually.of_forall (abel_norm h f hf hn))

#print axioms kernel_diff
#print axioms kernel_bound
#print axioms character_tail
