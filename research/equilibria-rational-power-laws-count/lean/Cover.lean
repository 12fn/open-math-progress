import Mathlib

/-! The list contains the radicands together with their individual positive degrees. -/
noncomputable section
namespace Mixed
open Polynomial

universe u
variable {R : Type u} [CommRing R]

def step (S : CommAlgCat.{u} R) (a : R × ℕ+) : CommAlgCat.{u} R :=
  CommAlgCat.of R (AdjoinRoot (X^(a.2 : ℕ) - C (algebraMap R S a.1)))

def tower : List (R × ℕ+) → CommAlgCat.{u} R
  | [] => CommAlgCat.of R R
  | a :: xs => step (tower xs) a

def rankQ (xs : List (R × ℕ+)) : ℕ := (xs.map (fun a => (a.2 : ℕ))).prod

omit [CommRing R] in
lemma rankQ_pos (xs : List (R × ℕ+)) : 0 < rankQ xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih => exact Nat.mul_pos a.2.pos ih

theorem stepBasis [Nontrivial R] (S : CommAlgCat.{u} R) (a : R × ℕ+) (m : ℕ) (hm : 0 < m)
    (b : Module.Basis (Fin m) R S) :
    Nonempty (Module.Basis (Fin ((a.2 : ℕ)*m)) R (step S a)) := by
  let : Nontrivial S := ⟨b ⟨0,hm⟩, 0, b.ne_zero _⟩
  let h := monic_X_pow_sub_C (algebraMap R S a.1) (n := (a.2 : ℕ)) (ne_of_gt a.2.pos)
  let c := AdjoinRoot.powerBasis' h
  have hc : c.dim = (a.2 : ℕ) := by
    unfold c
    rw [AdjoinRoot.powerBasis'_dim h, natDegree_X_pow_sub_C]
  let e : Fin m × Fin c.dim ≃ Fin ((a.2 : ℕ)*m) :=
    Fintype.equivFinOfCardEq (by simp [hc, mul_comm])
  exact ⟨(b.smulTower c.basis).reindex e⟩

theorem towerBasis [Nontrivial R] (xs : List (R × ℕ+)) :
    Nonempty (Module.Basis (Fin (rankQ xs)) R (tower xs)) := by
  induction xs with
  | nil => exact ⟨Module.Basis.singleton (Fin 1) R⟩
  | cons a xs ih =>
    obtain ⟨b⟩ := ih
    exact stepBasis (tower xs) a _ (rankQ_pos xs) b

theorem tower_rank [Nontrivial R] (xs : List (R × ℕ+)) :
    Module.finrank R (tower xs) = rankQ xs := by
  obtain ⟨b⟩ := towerBasis xs
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem cover_length (K : Type*) [Field K] [Algebra K R] [Nontrivial R] (xs : List (R × ℕ+)) :
    letI := Algebra.restrictScalars K R (tower xs)
    Module.finrank K (tower xs) = Module.finrank K R * rankQ xs := by
  let := Algebra.restrictScalars K R (tower xs)
  let : Module.Free R (tower xs) := Module.Free.of_basis (towerBasis xs).some
  have : IsScalarTower K R (tower xs) := IsScalarTower.of_algebraMap_eq' rfl
  rw [← Module.finrank_mul_finrank K R (tower xs), tower_rank]

#print axioms tower_rank
#print axioms cover_length
end Mixed
