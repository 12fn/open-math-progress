import Sharp
import Sizes
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Subtraction
open Polynomial Filter Asymptotics

theorem polynomialGrowth (p : ℝ[X]) (f : ℕ → ℕ)
    (hf : ∀ n > 0, f n ≤ 122 * (200*n+40)) :
    ∀ᶠ n in atTop, p.eval (f n : ℝ) < 2^n := by
  have linear : (fun n => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨29280,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    have h : f n ≤ 29280 * n := by have := hf n hn; omega
    exact_mod_cast h
  have little : (fun n => p.eval (f n : ℝ)) =o[atTop] (fun n => (2:ℝ)^n) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial k c =>
      have small := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
        (show (1:ℝ) < 2 by norm_num)
      simpa only [eval_monomial] using ((linear.pow k).trans_isLittleO small).const_mul_left c
  filter_upwards [little.def (show (0:ℝ) < 1/2 by norm_num)] with n hn
  simp only [Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < 2^n by positivity)] at hn
  exact lt_of_le_of_lt ((le_abs_self _).trans hn)
    (mul_lt_of_lt_one_left (by positivity) (by norm_num))

/-- Problem 2.1, both parameters. Even different candidate polynomials
are beaten simultaneously. All moves use only the single letter a. -/
theorem counterexamples {α : Type} [DecidableEq α] (a : α) (p q : ℝ[X]) :
    ∀ᶠ n in atTop, (family a n).Nonempty ∧ [] ∉ family a n ∧
    (family a n).card ≤ 122 ∧
    ∀ (Q : Type) [Fintype Q] (M : DFA α Q), M.accepts = wins (family a n) →
      p.eval (maxLen (family a n) : ℝ) < (Fintype.card Q : ℝ) ∧
      q.eval (totalLen (family a n) : ℝ) < (Fintype.card Q : ℝ) := by
  have hmax := polynomialGrowth p (fun n => maxLen (family a n)) (by
    intro n hn
    have := (parameters a hn).2.2.2.1
    omega)
  have htotal := polynomialGrowth q (fun n => totalLen (family a n))
    (fun _ hn => (parameters a hn).2.2.2.2)
  filter_upwards [eventually_gt_atTop 0,hmax,htotal] with n hn hm ht
  obtain ⟨hne,hvalid,hcard,_⟩ := parameters a hn
  refine ⟨hne,hvalid,hcard,?_⟩
  intro Q inst M hM
  have lower : (2:ℝ)^n ≤ (Fintype.card Q : ℝ) := by exact_mod_cast dfaBound a hn M hM
  exact ⟨hm.trans_le lower,ht.trans_le lower⟩

/-- The full finite-set parameters and the exact DFA optimum. -/
theorem exactSize {α : Type} [DecidableEq α] (a : α) {n : ℕ} (hn : 0 < n) :
    (family a n).Nonempty ∧ [] ∉ family a n ∧ (family a n).card = 122 ∧
    maxLen (family a n) = max 240 (200*n-18) ∧ totalLen (family a n) = 600*n+11571 ∧
    (∃ M : DFA α (Fin (41+200*n*2^n)), M.accepts = wins (family a n)) ∧
    ∀ (Q : Type) [Fintype Q] (M : DFA α Q), M.accepts = wins (family a n) →
      41+200*n*2^n ≤ Fintype.card Q :=
  ⟨(parameters a hn).1,(parameters a hn).2.1,exactCard a hn,exactMax a hn,
   exactTotal a hn,⟨chain a n hn,sharpUpper a hn⟩,fun _ _ M hM => sharpLower a hn M hM⟩

#print axioms exactSize
#print axioms win_iff
#print axioms parameters
#print axioms dfaBound
#print axioms counterexamples

end Subtraction
