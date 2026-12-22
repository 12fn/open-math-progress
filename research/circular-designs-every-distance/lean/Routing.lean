import Mathlib.GroupTheory.Perm.Cycle.Basic

open Equiv
namespace Routing
variable {X : Type*} [DecidableEq X]

def tri (x y z : X) : Perm X := swap x y * swap y z

-- The only common point of the two supports is x.
theorem four (a b : Perm X) (x : X) (ha : a x ≠ x) (hb : b x ≠ x)
    (apart : ∀ u, u ≠ x → a u = u ∨ b u = u) :
    a * b * a⁻¹ * b⁻¹ = tri x (a x) (b x) := by
  have ba : b (a x) = a x :=
    (apart _ ha).resolve_left (fun h => ha (a.injective h))
  have ab : a (b x) = b x :=
    (apart _ hb).resolve_right (fun h => hb (b.injective h))
  have hne : a x ≠ b x := by
    intro h
    rw [h] at ba
    exact hb (b.injective ba)
  have invA : ∀ u, u ≠ a x → b u = u → b (a⁻¹ u) = a⁻¹ u := by
    intro u nu hu
    rcases apart (a⁻¹ u) (fun h => nu (Perm.inv_eq_iff_eq.mp h)) with h|h
    · have hh : a⁻¹ u = u := by simpa using h.symm
      rw [hh,hu]
    · exact h
  have invB : ∀ u, u ≠ b x → a u = u → a (b⁻¹ u) = b⁻¹ u := by
    intro u nu hu
    rcases apart (b⁻¹ u) (fun h => nu (Perm.inv_eq_iff_eq.mp h)) with h|h
    · exact h
    · have hh : b⁻¹ u = u := by simpa using h.symm
      rw [hh,hu]
  ext u
  simp only [Perm.mul_apply,tri]
  by_cases h0 : u = x
  · subst u
    have t : a (b⁻¹ x) = b⁻¹ x :=
      (apart _ (fun h => hb (Perm.inv_eq_iff_eq.mp h).symm)).resolve_right (by
        intro h
        have : b⁻¹ x = x := by simpa using h.symm
        exact hb (Perm.inv_eq_iff_eq.mp this).symm)
    rw [Perm.inv_eq_iff_eq.mpr t.symm]
    simp [swap_apply_def,ha.symm,hb.symm]
  by_cases h1 : u = a x
  · subst u
    have t : b (a x) = a x := ba
    rw [Perm.inv_eq_iff_eq.mpr t.symm]
    simp [ab,swap_apply_def,hne.symm,hb]
  by_cases h2 : u = b x
  · subst u
    have t : b (a⁻¹ x) = a⁻¹ x :=
      (apart _ (fun h => ha (Perm.inv_eq_iff_eq.mp h).symm)).resolve_left (by
        intro h
        have : a⁻¹ x = x := by simpa using h.symm
        exact ha (Perm.inv_eq_iff_eq.mp this).symm)
    rw [Perm.inv_eq_iff_eq.mpr (show b x = b x from rfl),t]
    simp
  rw [swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne h0 h1]
  rcases apart u h0 with hu|hu
  · rw [Perm.inv_eq_iff_eq.mpr (invB u h2 hu).symm]
    simp [hu]
  · rw [Perm.inv_eq_iff_eq.mpr hu.symm,invA u h1 hu]
    simp

theorem helpers (x y z u v : X)
    (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u) (xv : x ≠ v)
    (yz : y ≠ z) (yu : y ≠ u) (yv : y ≠ v) (zu : z ≠ u) (zv : z ≠ v) (uv : u ≠ v) :
    tri y u v * tri x v u * tri z u v * tri y v u = tri x y z := by
  ext i
  have cases : i = x ∨ i = y ∨ i = z ∨ i = u ∨ i = v ∨ (i ≠ x ∧ i ≠ y ∧ i ≠ z ∧ i ≠ u ∧ i ≠ v) := by grind
  rcases cases with h|h|h|h|h|h <;> try subst i
  all_goals simp (disch := grind) only [tri, Perm.mul_apply, swap_apply_left,
    swap_apply_right, swap_apply_of_ne_of_ne]

theorem correction (a b c d : X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    tri a c b * tri a c d = swap a b * swap c d := by
  ext i
  have cases : i = a ∨ i = b ∨ i = c ∨ i = d ∨ (i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) := by grind
  rcases cases with h|h|h|h|h <;> try subst i
  all_goals simp (disch := grind) only [tri, Perm.mul_apply, swap_apply_left,
    swap_apply_right, swap_apply_of_ne_of_ne]

#print axioms four
#print axioms helpers
#print axioms correction
end Routing
