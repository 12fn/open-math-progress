import DeleteDart
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def deleteCyclePoints {α : Type*} [DecidableEq α] : List α → Equiv.Perm α → Equiv.Perm α
  | [],p => p
  | x::xs,p => deleteCyclePoints xs (deleteCyclePoint p x)

theorem deleteCyclePoint_preserves_fixed {α : Type*} [DecidableEq α]
    (p : Equiv.Perm α) (x y : α) (hy : p y=y) : deleteCyclePoint p x y=y := by
  by_cases hh : y=x
  · subst y
    exact deleteCyclePoint_fixed p x
  · rw [deleteCyclePoint_apply p x y hh,hy,if_neg hh]

theorem deleteCyclePoints_preserves_fixed {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) (y : α) (hy : p y=y) : deleteCyclePoints xs p y=y := by
  induction xs generalizing p with
  | nil => exact hy
  | cons x xs ih => exact ih _ (deleteCyclePoint_preserves_fixed p x y hy)

theorem deleteCyclePoints_fixed {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y ∈ xs) : deleteCyclePoints xs p y=y := by
  induction xs generalizing p with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact deleteCyclePoints_preserves_fixed xs _ _ (deleteCyclePoint_fixed p y)
    · exact ih _ hy

theorem deleteCyclePoints_mem_iff {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) (y : α) : deleteCyclePoints xs p y ∈ xs ↔ y ∈ xs := by
  constructor
  · intro hh
    have heq : deleteCyclePoints xs p y=y := (deleteCyclePoints xs p).injective
      (deleteCyclePoints_fixed xs p hh)
    rwa [heq] at hh
  · intro hh
    rwa [deleteCyclePoints_fixed xs p hh]

theorem deleteCyclePoints_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
    {y z : Fin s} (hy : y ∉ xs) (hz : z ∉ xs) :
    (deleteCyclePoints xs p).SameCycle y z ↔ p.SameCycle y z := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hzx : z≠x := fun hh => hz (List.mem_cons.mpr (Or.inl hh))
    have hys : y∉xs := fun hh => hy (List.mem_cons.mpr (Or.inr hh))
    have hzs : z∉xs := fun hh => hz (List.mem_cons.mpr (Or.inr hh))
    exact (ih _ hys hzs).trans (deleteCyclePoint_sameCycle p x hyx hzx)

def deleteCyclePointsRestrict {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) : Equiv.Perm {y : α // y∉xs} :=
  (deleteCyclePoints xs p).subtypePerm (fun y => not_congr (deleteCyclePoints_mem_iff xs p y))

theorem deleteCyclePointsRestrict_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
    (y z : {y : Fin s // y∉xs}) :
    (deleteCyclePointsRestrict xs p).SameCycle y z ↔ p.SameCycle y.val z.val := by
  rw [deleteCyclePointsRestrict,Equiv.Perm.sameCycle_subtypePerm]
  exact deleteCyclePoints_sameCycle xs p y.property z.property

theorem deleteCyclePoints_apply_of_retained {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y∉xs) (hpy : p y∉xs) :
    deleteCyclePoints xs p y=p y := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hpx : p y≠x := fun hh => hpy (List.mem_cons.mpr (Or.inl hh))
    have heq : deleteCyclePoint p x y=p y := by rw [deleteCyclePoint_apply p x y hyx,if_neg hpx]
    change deleteCyclePoints xs (deleteCyclePoint p x) y=p y
    rw [ih (deleteCyclePoint p x) (fun hh => hy (List.mem_cons.mpr (Or.inr hh)))
      (by rw [heq]; exact fun hh => hpy (List.mem_cons.mpr (Or.inr hh))),heq]

theorem deleteCyclePoints_skip_one {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y∉xs) (hpy : p y∈xs) (hppy : p (p y)∉xs) :
    deleteCyclePoints xs p y=p (p y) := by
  induction xs generalizing p with
  | nil => simp at hpy
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hppx : p (p y)≠x := fun hh => hppy (List.mem_cons.mpr (Or.inl hh))
    have hys : y∉xs := fun hh => hy (List.mem_cons.mpr (Or.inr hh))
    have hpps : p (p y)∉xs := fun hh => hppy (List.mem_cons.mpr (Or.inr hh))
    by_cases hpx : p y=x
    · have heq : deleteCyclePoint p x y=p (p y) := by
        rw [deleteCyclePoint_apply p x y hyx,if_pos hpx,hpx]
      exact (deleteCyclePoints_apply_of_retained xs (deleteCyclePoint p x) hys
        (heq ▸ hpps)).trans heq
    · have heq : deleteCyclePoint p x y=p y := by rw [deleteCyclePoint_apply p x y hyx,if_neg hpx]
      have heq2 : deleteCyclePoint p x (deleteCyclePoint p x y)=p (p y) := by
        rw [heq,deleteCyclePoint_apply p x (p y) hpx,if_neg hppx]
      have hps : deleteCyclePoint p x y∈xs := by
        rw [heq]
        exact (List.mem_cons.mp hpy).resolve_left hpx
      exact (ih (deleteCyclePoint p x) hys hps (heq2 ▸ hpps)).trans heq2

end OMA.A198014Work
