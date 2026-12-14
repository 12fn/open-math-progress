import LocalGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def deleteCyclePoint {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) : Equiv.Perm α :=
  Equiv.swap x (p x)*p

theorem deleteCyclePoint_fixed {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    deleteCyclePoint p x x=x := by simp [deleteCyclePoint]

theorem deleteCyclePoint_apply {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α)
    (hy : y≠x) : deleteCyclePoint p x y=if p y=x then p x else p y := by
  by_cases hpy : p y=x
  · simp [deleteCyclePoint,hpy]
  · simp only [deleteCyclePoint,Equiv.Perm.mul_apply,if_neg hpy]
    exact Equiv.swap_apply_of_ne_of_ne hpy (p.injective.ne hy)

def collapseCyclePoint {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) : α :=
  if y=x then p x else y

theorem collapsed_step_sameCycle {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
    (deleteCyclePoint p x).SameCycle (collapseCyclePoint p x y) (collapseCyclePoint p x (p y)) := by
  by_cases hy : y=x
  · subst y
    by_cases hp : p x=x <;> simp [collapseCyclePoint,hp,Equiv.Perm.SameCycle.refl]
  · have hh := (Equiv.Perm.SameCycle.refl (deleteCyclePoint p x) y).apply_right
    rw [deleteCyclePoint_apply p x y hy] at hh
    simpa only [collapseCyclePoint,if_neg hy] using hh

theorem delete_step_sameCycle {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
    p.SameCycle y (deleteCyclePoint p x y) := by
  by_cases hy : y=x
  · subst y
    rw [deleteCyclePoint_fixed]
  · rw [deleteCyclePoint_apply p x y hy]
    split_ifs with hh
    · have hc := ((Equiv.Perm.SameCycle.refl p y).apply_right).apply_right
      rwa [hh] at hc
    · exact (Equiv.Perm.SameCycle.refl p y).apply_right

theorem deleteCyclePoint_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s)
    {y z : Fin s} (hy : y≠x) (hz : z≠x) :
    (deleteCyclePoint p x).SameCycle y z ↔ p.SameCycle y z := by
  constructor
  · intro hh
    obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn (deleteCyclePoint p x) y).exists_pow_eq
      (self_mem_orbit _ _) (mem_orbit.mpr hh)
    have hpow : ∀ k : ℕ, p.SameCycle y ((deleteCyclePoint p x^k) y) := by
      intro k
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ih.trans (delete_step_sameCycle p x _)
    simpa only [hje] using hpow j
  · intro hh
    obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn p y).exists_pow_eq
      (self_mem_orbit _ _) (mem_orbit.mpr hh)
    have hpow : ∀ k : ℕ, (deleteCyclePoint p x).SameCycle y
        (collapseCyclePoint p x ((p^k) y)) := by
      intro k
      induction k with
      | zero => simpa [collapseCyclePoint,hy] using Equiv.Perm.SameCycle.refl (deleteCyclePoint p x) y
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ih.trans (collapsed_step_sameCycle p x _)
    simpa only [hje,collapseCyclePoint,if_neg hz] using hpow j

def deleteCyclePointRestrict {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    Equiv.Perm {y : α // y≠x} :=
  (deleteCyclePoint p x).subtypePerm (by
    intro y
    have hh : deleteCyclePoint p x y=x ↔ y=x := by
      simpa only [deleteCyclePoint_fixed] using
        (show deleteCyclePoint p x y=deleteCyclePoint p x x ↔ y=x from
          (deleteCyclePoint p x).injective.eq_iff)
    exact not_congr hh)

theorem deleteCyclePointRestrict_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s)
    (y z : {y : Fin s // y≠x}) :
    (deleteCyclePointRestrict p x).SameCycle y z ↔ p.SameCycle y.val z.val := by
  rw [deleteCyclePointRestrict,Equiv.Perm.sameCycle_subtypePerm]
  exact deleteCyclePoint_sameCycle p x y.property z.property

end OMA.A198014Work
