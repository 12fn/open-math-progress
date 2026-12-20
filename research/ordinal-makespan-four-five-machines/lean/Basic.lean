import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Pi

open Finset
namespace OrdinalSched
variable {m : ℕ}

-- Rank counts include jobs 1 through k, machine numbers start at zero.
structure Schedule (m : ℕ) where
  c : Fin m → ℕ → ℕ
  mono : ∀ i, Monotone (c i)
  total : ∀ k, ∑ i, c i k = k

theorem build {b : Fin m → ℕ → ℕ} (inc : ∀ i, Monotone (b i))
    (cover : ∀ k, k ≤ ∑ i, b i k) :
    ∃ s : Schedule m, ∀ i k, s.c i k ≤ b i k := by
  let State := fun k => {v : Fin m → ℕ // (∑ i, v i) = k ∧ ∀ i, v i ≤ b i k}
  have step (k : ℕ) (v : State k) : ∃ w : State (k+1), ∀ i, v.val i ≤ w.val i := by
    have ex : ∃ i, v.val i < b i (k+1) := by
      by_contra! he
      have := sum_le_sum (s := univ) (fun i _ => he i)
      have := cover (k+1)
      have := v.property.1
      omega
    obtain ⟨j,hj⟩ := ex
    refine ⟨⟨fun i => v.val i + if j = i then 1 else 0, ?_, ?_⟩, ?_⟩
    · simp [sum_add_distrib, v.property.1]
    · intro i
      dsimp only
      split
      · subst i; exact hj
      · exact (v.property.2 i).trans (inc i (by omega))
    · intro i; exact Nat.le_add_right _ _
  let V : ∀ k, State k := Nat.rec (motive := State)
    ⟨fun _ => 0, by simp, fun _ => Nat.zero_le _⟩ (fun k v => (step k v).choose)
  exact ⟨⟨fun i k => (V k).val i, fun i => monotone_nat_of_le_succ
    (fun k => (step k (V k)).choose_spec i), fun k => (V k).property.1⟩,
    fun i k => (V k).property.2 i⟩

abbrev Input := List (ℕ × ℝ)
def Good (X : Input) : Prop := ∀ a ∈ X, 0 ≤ a.2

-- A list of downward jumps (k,d) adds d to the first k jobs.
def ev (X : Input) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (X.map fun a => a.2 * f a.1).sum
  map_add' f g := by
    induction X with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, mul_add] at *; rw [ih]; ring
  map_smul' r f := by
    induction X with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at *
      rw [ih]; ring

theorem eval_mono {X : Input} (h : Good X) {f g : ℕ → ℝ} (le : ∀ k, f k ≤ g k) :
    ev X f ≤ ev X g := by
  induction X with
  | nil => exact le_rfl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 : Good xs := fun b hb => h b (List.mem_cons_of_mem _ hb)
    change a.2 * f a.1 + ev xs f ≤ a.2 * g a.1 + ev xs g
    exact add_le_add (mul_le_mul_of_nonneg_left (le _) h1) (ih h2)

def rc (s : Schedule m) (i : Fin m) (k : ℕ) : ℝ := s.c i k
def load (s : Schedule m) (X : Input) (i : Fin m) : ℝ := ev X (rc s i)
def fits (s : Schedule m) (X : Input) : Prop := ∀ i, load s X i ≤ 1
def achieves (s : Schedule m) (r : ℝ) : Prop :=
  ∀ X : Input, Good X → ∀ t : Schedule m, fits t X → ∀ i, load s X i ≤ r

end OrdinalSched
