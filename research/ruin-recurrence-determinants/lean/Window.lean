import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Ruin
open Finset
structure Kernel (d : ℕ) where
  q : ℕ → ℕ → ℝ
  pos : 0 < d
  top : ∀ n, 0 < q n 0
  nn : ∀ n t, t < n+d → 0 ≤ q n t
  mass : ∀ n, ∑ t ∈ range (n+d), q n t ≤ 1

variable {d : ℕ} {K : Kernel d} {f g : ℕ → ℝ}

def Harm (K : Kernel d) (f : ℕ → ℝ) : Prop :=
  ∀ n, f n = ∑ t ∈ range (n+d), K.q n t * f (n+d-t)

theorem Harm.add (hf : Harm K f) (hg : Harm K g) : Harm K (fun j => f j + g j) := by
  intro n
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·) (hf n) (hg n)

theorem Harm.scale (hf : Harm K f) (a : ℝ) : Harm K (fun j => a * f j) := by
  intro n
  calc
    _ = a * ∑ t ∈ range (n+d), K.q n t * f (n+d-t) := congrArg (a * ·) (hf n)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intros; ring

theorem push (hf : Harm K f) (n : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ i, i < n+d → f i ≤ M) (he : M ≤ f n) : M ≤ f (n+d) := by
  have hd := K.pos
  let l := n+d-1
  have hl : n+d = l+1 := by unfold l; omega
  have split : f n = (∑ t ∈ range l, K.q n (t+1) * f (n+d-(t+1))) +
      K.q n 0 * f (n+d) := by
    have h := hf n
    rw [hl, sum_range_succ', ← hl, Nat.sub_zero] at h
    exact h
  have hm' := K.mass n
  rw [hl, sum_range_succ'] at hm'
  have hsum : (∑ t ∈ range l, K.q n (t+1) * f (n+d-(t+1))) ≤
      (∑ t ∈ range l, K.q n (t+1)) * M := by
    rw [sum_mul]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    exact mul_le_mul_of_nonneg_left (hb _ (by omega)) (K.nn _ _ (by omega))
  by_contra! h
  have hstrict := mul_lt_mul_of_pos_left h (K.top n)
  linarith [mul_le_mul_of_nonneg_right hm' hm]

def Anchored (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, (∀ i, i < d → f i ≤ M) → 0 ≤ M

theorem window (hf : Harm K f) (n : ℕ) (M : ℝ) (ha : Anchored d f ∨ 0 ≤ M)
    (hw : ∀ i, n ≤ i → i < n+d → f i ≤ M) :
    0 ≤ M ∧ ∀ i, i < n+d → f i ≤ M := by
  induction n generalizing M with
  | zero =>
    simp only [zero_add, Nat.zero_le, forall_const] at hw ⊢
    exact ⟨ha.elim (fun h => h M hw) id, hw⟩
  | succ n ih =>
    have hd := K.pos
    have h' := ih (max M (f n))
      (ha.imp_right fun h => h.trans (le_max_left _ _)) (by
        intro i hi hj
        by_cases h : i = n
        · subst i; exact le_max_right _ _
        · exact (hw _ (by omega) (by omega)).trans (le_max_left _ _))
    have low : f n ≤ M := by
      by_contra! h
      rw [max_eq_right h.le] at h'
      exact h.not_ge ((push hf n h'.1 h'.2 le_rfl).trans (hw _ (by omega) (by omega)))
    rw [max_eq_left low] at h'
    refine ⟨h'.1, fun i hi => ?_⟩
    by_cases e : i < n+d
    · exact h'.2 _ e
    · exact hw _ (by omega) hi

theorem advance (hf : Harm K f) (n : ℕ) (ha : Anchored d f ∨ 0 ≤ f n)
    (hw : ∀ i, n < i → i < n+d → f i ≤ f n) : f n ≤ f (n+d) := by
  have h := window hf n (f n) ha (by
    intro i hi hj
    rcases hi.eq_or_lt with e|e
    · rw [e]
    · exact hw i e hj)
  exact push hf n h.1 h.2 le_rfl
end Ruin
