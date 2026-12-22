import Mixed
open Finset
namespace MixedPack

def GBTP {q n m : ℕ} (C : Fin m → Fin n → Fin q) : Prop :=
  Separated C 1 ∧
  (∀ i r, occ (C i) r = 1 ∨ occ (C i) r = 2) ∧
  ∀ a, (∀ r, occ (fun i => C i a) r = 2 ∨ occ (fun i => C i a) r = 3) ∧
    (∑ r, if occ (fun i => C i a) r = 3 then 1 else 0) = 1

def cell (q m : ℕ) (xs : List (List ℕ)) (a r : ℕ) :=
  total (fun i => if W q xs i a == r then 1 else 0) m

def shape (q n m : ℕ) (xs : List (List ℕ)) : Bool :=
  testAll (fun a =>
    testAll (fun r => cell q m xs a r == 2 || cell q m xs a r == 3) q &&
    total (fun r => if cell q m xs a r == 3 then 1 else 0) q == 1) n

theorem pack {q n m : ℕ} (xs : List (List ℕ)) (hq : 0 < q)
    (lo : n/q = 1) (hi : (n+q-1)/q = 2)
    (h : test q n m xs = true) (hh : shape q n m xs = true) :
    ∃ C : Fin m → Fin n → Fin q, GBTP C := by
  let C : Fin m → Fin n → Fin q := fun i a => ⟨W q xs i a, Nat.mod_lt _ hq⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i j hij
    have z := testAll_spec _ _ ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).1 j
    have ne : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
    simp [ne] at z
    simpa [C, Fin.ext_iff, ← total_spec] using z
  · intro i s
    have z := testAll_spec _ _ ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).2 s
    simpa [C, occ, Fin.ext_iff, ← total_spec,lo,hi] using z
  · intro a
    obtain ⟨s,t⟩ := (Bool.and_eq_true _ _).mp (testAll_spec _ _ hh a)
    constructor
    · intro r
      simpa [C, occ, Fin.ext_iff, cell, ← total_spec] using testAll_spec _ _ s r
    · simpa [C, occ, Fin.ext_iff, cell, ← total_spec] using t

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem packing12 : ∃ C : Fin 25 → Fin 21 → Fin 12, GBTP C :=
  pack wordsP12 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem packing13 : ∃ C : Fin 27 → Fin 23 → Fin 13, GBTP C :=
  pack wordsP13 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms packing12
#print axioms packing13
end MixedPack
