import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Finite lemmas for the linear density theorem. The label set is Fin (n+1).
The columns are multisets. In particular the identities below apply when
two of the arguments coincide.
-/

namespace LinearDensity
variable {n k : ℕ}

def Far (k : ℕ) (a b : Fin (n+1)) : Prop :=
  a.val + k ≤ b.val ∨ b.val + k ≤ a.val

section Counts
variable {G : Type*} [AddCommGroup G]

/-- Propagate an alternating function from the two endpoints and label k. -/
lemma alternate (hk : 2*k ≤ n) (f : Fin (n+1) → G)
    (h : ∀ a b, Far k a b → f a + f b = 0) :
    (∀ a, f a = f 0) ∧ f 0 + f 0 = 0 := by
  let m : Fin (n+1) := ⟨k, by omega⟩
  let z : Fin (n+1) := ⟨n, by omega⟩
  have e₁ := h 0 m (Or.inl (by simp [m]))
  have e₂ := h m z (Or.inl (by simp [m,z]; omega))
  have e₃ := h 0 z (Or.inl (by simp [z]; omega))
  have hz : f z = f 0 := by
    apply add_left_cancel (a := f m)
    rw [e₂, add_comm (f m), e₁]
  rw [hz] at e₃
  refine ⟨fun a => ?_, e₃⟩
  apply add_right_cancel (b := f 0)
  rw [e₃]
  by_cases ha : k ≤ a.val
  · exact h a 0 (Or.inr (by simpa using ha))
  · rw [← hz]
    exact h a z (Or.inl (by simp [z]; omega))

/-- The class of each pair has the claimed form in every quotient
where the allowed columns vanish. -/
theorem pair_classes (hk : 2*k ≤ n) (E : Fin (n+1) → Fin (n+1) → G)
    (symm : ∀ i j, E i j = E j i)
    (cols : ∀ a b i, Far k a b → E a b + E a i + E b i = 0) :
    ∃ (g : G) (h : Fin (n+1) → G), g+g+g = 0 ∧
      (∀ i, h i + h i = 0) ∧ (∀ i j, E i j = g + h i + h j) := by
  let h := fun i => E 0 i - E 0 0
  have H (i : Fin (n+1)) := alternate hk (fun a => E a i - E a 0) (by
    intro a b hab
    calc
      _ = (E a b + E a i + E b i) - (E a b + E a 0 + E b 0) := by abel
      _ = 0 := by rw [cols a b i hab, cols a b 0 hab, sub_self])
  have hh (i) : h i + h i = 0 := (H i).2
  have pairs (i j) : E i j = E 0 0 + h i + h j := by
    have aux : E i j - E i 0 = h j := (H j).1 i
    rw [symm i 0] at aux
    rw [← aux]
    unfold h
    abel
  refine ⟨E 0 0, h, ?_, hh, pairs⟩
  let z : Fin (n+1) := ⟨n, by omega⟩
  have hz := cols 0 z 0 (Or.inl (by simp [z]; omega))
  calc
    _ = (E 0 z + E 0 0 + E z 0) - (h z + h z) := by
      rw [symm z 0]
      unfold h
      abel
    _ = 0 := by rw [hz, hh, sub_self]

end Counts

def Near (a b : Fin (n+1)) : Prop :=
  a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1

lemma const_of_near (f : Fin (n+1) → ℝ)
    (h : ∀ a b, Near a b → f a = f b) (i : Fin (n+1)) : f i = f 0 := by
  obtain ⟨a,ha⟩ := i
  induction a with
  | zero => rfl
  | succ a ih =>
    have ha' : a < n+1 := by omega
    exact (h _ ⟨a,ha'⟩ (by unfold Near; simp; omega)).trans (ih ha')

/-- Orthogonality to the smoothed positive support forces every entry
of a symmetric array to vanish. The third label may depend on both
input labels. -/
theorem smooth_span (w : Fin (n+1) → Fin (n+1) → ℝ)
    (symm : ∀ i j, w i j = w j i)
    (hw : ∀ i j, ∃ l, ∀ a b, Near i a → Near j b → w a b + w a l + w b l = 0) :
    ∀ i j, w i j = 0 := by
  have refl (i : Fin (n+1)) : Near i i := by unfold Near; omega
  have step (i a : Fin (n+1)) (hia : Near i a) (j : Fin (n+1)) : w i j = w a j := by
    let f := fun t => w i t - w a t
    have flip (b) : ∃ l, ∀ t, Near b t → f t + f l = 0 := by
      obtain ⟨l,hl⟩ := hw i b
      refine ⟨l,fun t ht => ?_⟩
      unfold f
      linarith only [hl i t (refl i) ht, hl a t hia ht]
    have hlocal (b t) (ht : Near b t) : f b = f t := by
      obtain ⟨l,hl⟩ := flip b
      linarith only [hl b (refl b), hl t ht]
    obtain ⟨l,hl⟩ := flip j
    have eq : f j + f l = 0 := hl j (refl j)
    have : f j = 0 := by
      linarith only [eq, const_of_near f hlocal j, const_of_near f hlocal l]
    exact sub_eq_zero.mp this
  have row (i j) : w i j = w 0 j :=
    const_of_near (fun a => w a j) (fun a b hab => step a b hab j) i
  have flat (i j) : w i j = w 0 0 := by rw [row i j, symm 0 j, row j 0]
  obtain ⟨l,hl⟩ := hw 0 0
  have h := hl 0 0 (refl 0) (refl 0)
  rw [flat 0 l] at h
  intro i j
  rw [flat]
  linarith

end LinearDensity
#print axioms LinearDensity.pair_classes
#print axioms LinearDensity.smooth_span
