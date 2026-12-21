import Mathlib

/-! The free rank of the pullback, before any reduction of the solution algebra. -/
noncomputable section
namespace Physical
open Polynomial

universe u
variable {R : Type u} [CommRing R]

def step (S : CommAlgCat.{u} R) (a : R) : CommAlgCat.{u} R :=
  CommAlgCat.of R (AdjoinRoot (X^2 - C (algebraMap R S a)))

def tower : List R → CommAlgCat.{u} R
  | [] => CommAlgCat.of R R
  | a :: xs => step (tower xs) a

theorem stepBasis [Nontrivial R] (S : CommAlgCat.{u} R) (a : R) (m : ℕ)
    (b : Module.Basis (Fin (2^m)) R S) :
    Nonempty (Module.Basis (Fin (2^(m+1))) R (step S a)) := by
  let : Nontrivial S := ⟨b 0, 0, b.ne_zero 0⟩
  let h := monic_X_pow_sub_C (algebraMap R S a) (n := 2) (by decide)
  let c := AdjoinRoot.powerBasis' h
  have hc : c.dim = 2 := by
    unfold c
    rw [AdjoinRoot.powerBasis'_dim h, natDegree_X_pow_sub_C]
  let e : Fin (2^m) × Fin c.dim ≃ Fin (2^(m+1)) :=
    Fintype.equivFinOfCardEq (by simp [hc, pow_succ])
  exact ⟨(b.smulTower c.basis).reindex e⟩

theorem towerBasis [Nontrivial R] (xs : List R) :
    Nonempty (Module.Basis (Fin (2^xs.length)) R (tower xs)) := by
  induction xs with
  | nil => exact ⟨Module.Basis.singleton (Fin 1) R⟩
  | cons a xs ih =>
    obtain ⟨b⟩ := ih
    exact stepBasis (tower xs) a xs.length b

theorem tower_rank [Nontrivial R] (xs : List R) :
    Module.finrank R (tower xs) = 2^xs.length := by
  obtain ⟨b⟩ := towerBasis xs
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem cover_length (K : Type*) [Field K] [Algebra K R] [Nontrivial R] (xs : List R) :
    letI := Algebra.restrictScalars K R (tower xs)
    Module.finrank K (tower xs) = Module.finrank K R * 2^xs.length := by
  let := Algebra.restrictScalars K R (tower xs)
  let : Module.Free R (tower xs) := Module.Free.of_basis (towerBasis xs).some
  have : IsScalarTower K R (tower xs) := IsScalarTower.of_algebraMap_eq' rfl
  rw [← Module.finrank_mul_finrank K R (tower xs), tower_rank]

#print axioms tower_rank
#print axioms cover_length
end Physical
