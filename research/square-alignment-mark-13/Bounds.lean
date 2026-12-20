import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic

/-! Soundness of the strip bound and binary enumeration rule.
    The time index counts the number of pixels still to process.
    Strips not containing the current pixel have an identity transition
    with reward zero. All strips here use a common state type σ.
    The concrete tables and the exhaustive traversal are checked externally. -/

namespace Strips

variable {ι σ : Type} [Fintype ι]

structure Machine (ι σ : Type) where
  step : ℕ → ι → σ → Bool → σ
  gain : ℕ → ι → σ → Bool → ℤ

variable (m : Machine ι σ)

def best : ℕ → ι → σ → ℤ
  | 0, _, _ => 0
  | n+1, i, s => max
      (m.gain n i s false + best n i (m.step n i s false))
      (m.gain n i s true  + best n i (m.step n i s true))

def upper (n : ℕ) (s : ι → σ) := ∑ i, best m n i (s i)
def gain (n : ℕ) (s : ι → σ) (b : Bool) := ∑ i, m.gain n i (s i) b
def update (n : ℕ) (s : ι → σ) (b : Bool) := fun i => m.step n i (s i) b

def loss (n : ℕ) (s : ι → σ) (b : Bool) :=
  upper m (n+1) s - (gain m n s b + upper m n (update m n s b))

theorem loss_nonneg (n : ℕ) (s : ι → σ) (b : Bool) : 0 ≤ loss m n s b := by
  unfold loss upper gain update
  rw [← Finset.sum_add_distrib, sub_nonneg]
  apply Finset.sum_le_sum
  intro i _
  rw [best]
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

def score : List Bool → (ι → σ) → ℤ
  | [], _ => 0
  | b :: bs, s =>
    gain m bs.length s b + score bs (update m bs.length s b)

/-- Each recursive step considers both bit values when the budget allows.
    A negative budget prunes that branch, including at depth zero. -/
def leaves : ℕ → (ι → σ) → ℤ → List (List Bool)
  | 0, _, r => if 0 ≤ r then [[]] else []
  | n+1, s, r =>
    if 0 ≤ r then
      ((leaves n (update m n s false) (r - loss m n s false)).map (false :: ·)) ++
      ((leaves n (update m n s true) (r - loss m n s true)).map (true :: ·))
    else []

theorem dominates (bs : List Bool) (s : ι → σ) : score m bs s ≤ upper m bs.length s := by
  induction bs generalizing s with
  | nil => simp [score, upper, best]
  | cons b bs ih =>
    rw [score, List.length_cons]
    have h := loss_nonneg m bs.length s b
    unfold loss at h
    have := ih (update m bs.length s b)
    omega

theorem exact_filter (bs : List Bool) (s : ι → σ) (r : ℤ) :
    bs ∈ leaves m bs.length s r ↔ upper m bs.length s - score m bs s ≤ r := by
  induction bs generalizing s r with
  | nil => by_cases h : 0 ≤ r <;> simp [leaves, upper, best, score, h]
  | cons b bs ih =>
    by_cases h : 0 ≤ r
    · cases b <;> simp [leaves, h, ih, score] <;> unfold loss <;> omega
    · have := dominates m (b :: bs) s
      rw [List.length_cons] at *
      rw [leaves, if_neg h]
      simp only [List.not_mem_nil, false_iff]
      omega

/-- If a word passes every shift test, the weighted strip search emits it. -/
theorem no_omission {H : Type} [Fintype H] (w D : H → ℤ)
    (hw : ∀ h, 0 ≤ w h) (target offset : ℤ)
    (s : ι → σ) (bs : List Bool)
    (identity : offset + score m bs s = ∑ h, w h * D h)
    (passes : ∀ h, target ≤ D h) :
    bs ∈ leaves m bs.length s (offset + upper m bs.length s - (∑ h, w h) * target) := by
  have h : (∑ h, w h) * target ≤ ∑ h, w h * D h := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Int.mul_le_mul_of_nonneg_left (passes i) (hw i)
  rw [exact_filter]
  omega

/-- The root bound suffices at threshold 59, with the totals
    computed externally by the exact integer strip verifier. -/
theorem upper58 {H : Type} [Fintype H] (w D : H → ℤ)
    (hw : ∀ h, 0 ≤ w h) (s : ι → σ) (bs : List Bool)
    (identity : 4840862500 + score m bs s = ∑ h, w h * D h)
    (total : ∑ h, w h = 100000000)
    (root : 4840862500 + upper m bs.length s = 5818266504) :
    ∃ h, D h ≤ 58 := by
  by_contra failure
  have passes : ∀ h, 59 ≤ D h := by
    intro h
    have h1 : ¬ D h ≤ 58 := fun hz => failure ⟨h, hz⟩
    omega
  have le : (∑ h, w h) * 59 ≤ ∑ h, w h * D h := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Int.mul_le_mul_of_nonneg_left (passes i) (hw i)
  have h := dominates m bs s
  rw [total, ← identity] at le
  omega

#print axioms upper58
#print axioms loss_nonneg
#print axioms exact_filter
#print axioms no_omission

end Strips
