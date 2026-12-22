import TestNat
import Mathlib.Algebra.BigOperators.Fin
import Upper
import P12
import P13

open Finset

def hasSize (q n l M : ℕ) : Prop :=
  ∃ C : Fin M → Fin n → Fin q, Separated C l ∧
    ∀ i s, occ (C i) s = n/q ∨ occ (C i) s = (n+q-1)/q

lemma testAll_spec (p : ℕ → Bool) (n : ℕ) (h : testAll p n = true) (i : Fin n) : p i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [testAll, Bool.and_eq_true] at h
    by_cases he : i.val = n
    · exact he.symm ▸ h.2
    · exact ih h.1 ⟨i, by omega⟩

lemma total_spec (f : ℕ → ℕ) (n : ℕ) :
    ∑ i : Fin n, f i = total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f n) ih

def W (q : ℕ) (xs : List (List ℕ)) (i j : ℕ) : ℕ := (xs[i]!)[j]! % q

def test (q n m : ℕ) (xs : List (List ℕ)) : Bool :=
  testAll (fun i =>
    testAll (fun j => i == j ||
        total (fun a => if W q xs i a == W q xs j a then 1 else 0) n ≤ 1) m &&
    testAll (fun s =>
      let count := total (fun a => if W q xs i a == s then 1 else 0) n
      count == n/q || count == (n+q-1)/q) q) m

theorem of_test {q n m : ℕ} (xs : List (List ℕ)) (hq : 0 < q)
    (h : test q n m xs = true) : hasSize q n 1 m := by
  let C : Fin m → Fin n → Fin q := fun i a => ⟨W q xs i a, Nat.mod_lt _ hq⟩
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    have z := testAll_spec _ _ ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).1 j
    have ne : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
    simp [ne] at z
    simpa [C, Fin.ext_iff, ← total_spec] using z
  · intro i s
    have z := testAll_spec _ _ ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).2 s
    simpa [C, occ, Fin.ext_iff, ← total_spec] using z

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem optimal12 : IsGreatest {m | hasSize 12 21 1 m} 25 := by
  refine ⟨of_test wordsP12 (by decide) (by decide +kernel), ?_⟩
  intro m hm
  obtain ⟨C,h,_⟩ := hm
  exact upperMixed (q:=12) (by decide) C h
#print axioms optimal12

theorem optimal13 : IsGreatest {m | hasSize 13 23 1 m} 27 := by
  refine ⟨of_test wordsP13 (by decide) (by decide +kernel), ?_⟩
  intro m hm
  obtain ⟨C,h,_⟩ := hm
  exact upperMixed (q:=13) (by decide) C h
#print axioms optimal13
