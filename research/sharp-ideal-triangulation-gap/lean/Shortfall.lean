import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The counting reduction of proof.md, section 3. The geometric input is the total degree
and angle identities and the local support inequality. The finite search and
the analytic verification of the 216 local inequalities are separate.
-/
namespace Shortfall
open Finset

noncomputable def wt (d : ℕ) : ℝ :=
  if d < 6 then 81/1000 else if 6 < d then -(5/1000) else 0

noncomputable def tax (d : ℕ) : ℝ :=
  if d < 6 then 818/100000 else if 6 < d then 6/10000 else 0

lemma edge (R : ℝ) (hr : (1047 : ℝ)/1000 ≤ R) (d : ℕ) :
    439/10000 * ((6 - d : ℕ) : ℝ) + 1/1000 * ((d - 6 : ℕ) : ℝ) ≤
    wt d * ((6 - d : ℝ) * R) - tax d * d := by
  rcases lt_trichotomy d 6 with h | h | h
  · have hd : (d : ℝ) ≤ 5 := by exact_mod_cast (show d ≤ 5 by omega)
    have hh := mul_nonneg (show 0 ≤ 6 - (d : ℝ) by linarith)
      (sub_nonneg.mpr hr)
    simp only [wt, tax, if_pos h, Nat.cast_sub h.le, Nat.sub_eq_zero_of_le h.le,
      Nat.cast_ofNat, Nat.cast_zero]
    linarith
  · subst d
    norm_num [wt, tax]
  · have hd : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
    have hh := mul_nonneg (show 0 ≤ (d : ℝ) - 6 by linarith)
      (sub_nonneg.mpr hr)
    simp only [wt, tax, if_neg (not_lt.mpr h.le), if_pos h, Nat.cast_sub h.le,
      Nat.sub_eq_zero_of_le h.le, Nat.cast_ofNat, Nat.cast_zero]
    linarith

variable {E I : Type} [Fintype E] [Fintype I]

lemma atMostOne (f : E → ℕ) (h : ∑ e, f e = 1) :
    ∃ a, f a = 1 ∧ ∀ e, e ≠ a → f e = 0 := by
  classical
  obtain ⟨a, ha, hn⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := f) (by omega)
  have ha' := add_sum_erase univ f ha
  have hz : ∑ e ∈ univ.erase a, f e = 0 := by omega
  refine ⟨a, by omega, ?_⟩
  intro e he
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz e
    (mem_erase.mpr ⟨he, mem_univ _⟩)

/-- The only possible exceptional edge degrees below the search cutoff. -/
theorem reduction (d : E → ℕ) (hit : I → E → ℕ) (dev : I → E → ℝ)
    (loss : I → ℝ) (R : ℝ) (hr : (1047 : ℝ)/1000 ≤ R)
    (degree : ∑ e, d e = 6 * Fintype.card E)
    (incidence : ∀ e, ∑ i, hit i e = d e)
    (turn : ∀ e, ∑ i, dev i e = (6 - d e : ℝ) * R)
    (support : ∀ i, ∑ e, (wt (d e) * dev i e - tax (d e) * hit i e) ≤ loss i)
    (budget : ∑ i, loss i ≤ 88167/1000000) :
    (∀ e, d e = 6) ∨
    ∃ a b, d a = 5 ∧ d b = 7 ∧ ∀ e, e ≠ a → e ≠ b → d e = 6 := by
  have eq : ∑ e, (6 - d e : ℕ) = ∑ e, (d e - 6 : ℕ) := by
    have h := sum_congr (s₁ := univ) (s₂ := univ) rfl
      (show ∀ e : E, e ∈ univ → (6 - d e) + d e = (d e - 6) + 6
        from fun _ _ => by omega)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, degree] at h
    rw [Nat.mul_comm (Fintype.card E)] at h
    omega
  have h := (sum_le_sum (s := univ) (fun i _ => support i)).trans budget
  rw [sum_comm] at h
  have hh := sum_le_sum (s := univ) (fun e _ => edge R hr (d e))
  have link : ∀ e, wt (d e) * ((6 - d e : ℝ)*R) - tax (d e)*d e =
      ∑ i, (wt (d e)*dev i e - tax (d e)*hit i e) := by
    intro e
    simp only [sum_sub_distrib, ← mul_sum, turn, ← Nat.cast_sum, incidence]
  simp_rw [← link] at h
  have lim := hh.trans h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← eq] at lim
  have hl : ((∑ e, (6 - d e : ℕ) : ℕ) : ℝ) < 2 := by linarith
  have hs : ∑ e, (6 - d e : ℕ) < 2 := by exact_mod_cast hl
  rcases show ∑ e, (6 - d e : ℕ) = 0 ∨ ∑ e, (6 - d e : ℕ) = 1 by omega with h0|h1
  · left
    intro e
    have a := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0 e (mem_univ e)
    have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (eq.symm.trans h0)
      e (mem_univ e)
    omega
  · right
    obtain ⟨a,ha,fa⟩ := atMostOne (fun e => 6 - d e) h1
    obtain ⟨b,hb,fb⟩ := atMostOne (fun e => d e - 6) (eq.symm.trans h1)
    refine ⟨a,b,by omega,by omega,?_⟩
    intro e he hf
    specialize fa e he
    specialize fb e hf
    omega

#print axioms reduction
end Shortfall
