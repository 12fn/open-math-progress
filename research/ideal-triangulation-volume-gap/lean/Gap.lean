import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
namespace IdealGap

/-- Angles in units of π/15. X is the sum of deviations from 5
in the k incidences of a given edge at this tetrahedron. -/
lemma charge {s δ D P X : ℝ} {k : ℕ}
    (hs : δ ≤ s) (hd : 0 < δ) (hD : 0 ≤ D)
    (ht : δ + s * (P - 1) ≤ D)
    (hk : X ≤ k * P) (hp : X ≤ 2 * P) :
    s * X + (δ - s) * k ≤ 2 * D := by
  have sp : 0 ≤ s := by linarith
  by_cases h : k ≤ 1
  · have ka : (k : ℝ) ≤ 1 := by exact_mod_cast h
    have a := mul_le_mul_of_nonneg_left hk sp
    have b := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
    have c := mul_le_mul_of_nonneg_right ka hD
    linarith
  · have ka : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have a := mul_le_mul_of_nonneg_left hp sp
    have b := mul_le_mul_of_nonneg_left ka (sub_nonneg.mpr hs)
    linarith

/-- Incidence and tangent-line facts for a positive straightening. -/
structure Positive (m : ℕ) (δ : ℝ) (D : Fin m → ℝ) where
  k : Fin m → Fin m → ℕ
  X : Fin m → Fin m → ℝ
  P : Fin m → ℝ
  s : ℝ
  slope : δ ≤ s
  tangent : ∀ i, δ + s * (P i - 1) ≤ D i
  first : ∀ e i, X e i ≤ k e i * P i
  second : ∀ e i, X e i ≤ 2 * P i
  total : ∑ e, (∑ i, k e i) = ∑ _ : Fin m, 6
  angles : ∀ e, 30 ≤ (∑ i, X e i) + 5 * ((∑ i, k e i : ℕ) : ℝ)
  rigid : (∀ e, ∑ i, k e i = 6) → ∑ i, D i = 0

theorem positiveGap {m : ℕ} {δ : ℝ} {D : Fin m → ℝ}
    (p : Positive m δ D) (hd : 0 < δ) (hD : ∀ i, 0 ≤ D i)
    (small : 2 * ∑ i, D i < 5 * δ) : ∑ i, D i = 0 := by
  have lower (e : Fin m) : 6 ≤ ∑ i, p.k e i := by
    by_contra low
    have a : ((∑ i, p.k e i : ℕ) : ℝ) ≤ 5 := by
      exact_mod_cast (show ∑ i, p.k e i ≤ 5 by omega)
    have b := sum_le_sum (s := univ) fun i _ =>
      charge p.slope hd (hD i) (p.tangent i) (p.first e i) (p.second e i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← Nat.cast_sum] at b
    have c := mul_le_mul_of_nonneg_left (p.angles e)
      (le_trans hd.le p.slope)
    have f := mul_le_mul_of_nonneg_left a (show 0 ≤ 6 * p.s - δ by linarith [p.slope])
    linarith
  apply p.rigid
  intro e
  by_contra h
  have q := sum_lt_sum (s := univ) (f := fun _ : Fin m => (6 : ℕ))
    (g := fun j => ∑ i, p.k j i) (fun j _ => lower j)
    ⟨e,mem_univ e,lt_of_le_of_ne (lower e) (Ne.symm h)⟩
  exact (ne_of_lt q) p.total.symm

/-- The geometry enters through the signed-volume envelope, and
through the data produced when every signed volume is positive. -/
def Model (m : ℕ) (v δ V : ℝ) : Prop :=
  ∃ D : Fin m → ℝ, (∀ i, 0 ≤ D i) ∧
    (∑ i, D i) = m*v - V ∧
    ((∀ i, D i < v) → Nonempty (Positive m δ D))

theorem minimum {n m : ℕ} {v δ V : ℝ}
    (upper : m ≤ n+1) (model : Model m v δ V)
    (hd : 0 < δ) (hv : 5*δ < 2*v)
    (pos : 0 < n*v - V) (small : 2*(n*v - V) < 5*δ) : m = n+1 := by
  obtain ⟨D,hD,sumD,build⟩ := model
  by_contra neq
  have mn : m ≤ n := by omega
  have mv := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ n by exact_mod_cast mn)
    (show 0 ≤ v by linarith)
  have h : ∑ i, D i < v := by linarith
  have allpos (i : Fin m) : D i < v :=
    lt_of_le_of_lt (single_le_sum (f := D) (fun j _ => hD j) (mem_univ i)) h
  obtain ⟨p⟩ := build allpos
  have zero := positiveGap p hd hD (by linarith)
  rcases lt_or_eq_of_le mn with l|r
  · have a : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ v by linarith)
    linarith
  · subst m
    linarith

#print axioms minimum
end IdealGap

namespace IdealGap

theorem incidences (a : Fin 3 → ℝ) (r : Fin 3 → ℕ) (hr : ∀ j, r j ≤ 2) :
    let X := ∑ j, (r j : ℝ) * (a j - 5)
    let P := ∑ j, max (a j - 5) 0
    X ≤ ((∑ j, r j : ℕ) : ℝ) * P ∧ X ≤ 2 * P := by
  dsimp
  constructor
  · rw [Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact le_trans (le_max_left _ _) (single_le_sum
      (f := fun i => max (a i - 5) 0) (fun i _ => le_max_right _ _) (mem_univ j))
  · rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h : (r j : ℝ) ≤ 2 := by exact_mod_cast hr j
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right h (le_max_right _ _))

def Encloses (lo : ℕ) (x : ℝ) := lo < 10^12*x ∧ 10^12*x < lo+1

theorem instances {m : ℕ} {v δ V : ℝ}
    (hv : Encloses 1014941606409 v) (hd : Encloses 17586915011 δ)
    (p : Model m v δ V) :
    (m ≤ 15 → Encloses 14208721520757 V → m = 15) ∧
    (m ≤ 14 → Encloses 13193516340551 V → m = 14) ∧
    (m ≤ 19 → Encloses 18267391429437 V → m = 19) ∧
    (m ≤ 17 → Encloses 16235341603154 V → m = 17) := by
  unfold Encloses at *
  refine ⟨?_,?_,?_,?_⟩
  · intro h e
    apply minimum (n := 14) h p <;> norm_num at * <;> linarith
  · intro h e
    apply minimum (n := 13) h p <;> norm_num at * <;> linarith
  · intro h e
    apply minimum (n := 18) h p <;> norm_num at * <;> linarith
  · intro h e
    apply minimum (n := 16) h p <;> norm_num at * <;> linarith

#print axioms incidences
#print axioms instances
end IdealGap
