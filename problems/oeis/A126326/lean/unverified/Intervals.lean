import Mathlib

namespace A126326Certificate

def InIntervals (n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => False
  | (a,b) :: rest => (a ≤ n ∧ n ≤ b) ∨ InIntervals n rest

instance (n : ℕ) (xs : List (ℕ × ℕ)) : Decidable (InIntervals n xs) := by
  induction xs with
  | nil => exact inferInstanceAs (Decidable False)
  | cons ab xs ih => exact inferInstanceAs (Decidable ((ab.1 ≤ n ∧ n ≤ ab.2) ∨ InIntervals n xs))

def insertInterval (a b : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a,b)]
  | (c,d)::rest =>
    if b+1<c then (a,b)::(c,d)::rest
    else if d+1<a then (c,d)::insertInterval a b rest
    else insertInterval (min a c) (max b d) rest

theorem in_insertInterval (a b n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (insertInterval a b xs) ↔ (a ≤ n ∧ n ≤ b) ∨ InIntervals n xs := by
  induction xs generalizing a b with
  | nil => simp [insertInterval, InIntervals]
  | cons cd xs ih =>
    rcases cd with ⟨c,d⟩
    simp only [insertInterval]
    split_ifs with h₁ h₂
    · rfl
    · simp only [InIntervals, ih]
      tauto
    · simp only [ih, InIntervals, min_le_iff, le_max_iff]
      by_cases hn : InIntervals n xs <;> simp [hn] <;> omega

def unionIntervals : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | (a,b)::xs, ys => insertInterval a b (unionIntervals xs ys)

theorem in_unionIntervals (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionIntervals xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction xs with
  | nil => simp [unionIntervals, InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [unionIntervals, in_insertInterval, ih, InIntervals]
    tauto

def mergeSorted : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x::mergeSorted fuel xs (y::ys)
    else y::mergeSorted fuel (x::xs) ys

theorem in_append (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (xs++ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction xs with
  | nil => simp [InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [List.cons_append, InIntervals, ih]
    tauto

theorem in_mergeSorted (fuel : ℕ) (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (mergeSorted fuel xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [mergeSorted, InIntervals, in_append, or_assoc]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeSorted, InIntervals]
    | cons ab xs =>
      cases ys with
      | nil => simp [mergeSorted, InIntervals]
      | cons cd ys =>
        rcases ab with ⟨a,b⟩
        rcases cd with ⟨c,d⟩
        simp only [mergeSorted]
        split_ifs <;> simp only [InIntervals, ih] <;> tauto

def unionFast (xs ys : List (ℕ × ℕ)) :=
  unionIntervals (mergeSorted (xs.length+ys.length) xs ys) []

theorem in_unionFast (xs ys : List (ℕ × ℕ)) (n : ℕ) :
    InIntervals n (unionFast xs ys) ↔ InIntervals n xs ∨ InIntervals n ys := by
  simp [unionFast, in_unionIntervals, in_mergeSorted, InIntervals]

def shiftIntervals (x : ℕ) (xs : List (ℕ × ℕ)) := xs.map fun (a,b) => (x+a,x+b)

theorem in_shiftIntervals (x n : ℕ) (xs : List (ℕ × ℕ)) :
    InIntervals n (shiftIntervals x xs) ↔ x ≤ n ∧ InIntervals (n-x) xs := by
  induction xs with
  | nil => simp [shiftIntervals, InIntervals]
  | cons ab xs ih =>
    rcases ab with ⟨a,b⟩
    simp only [shiftIntervals, List.map_cons, InIntervals] at *
    rw [ih]
    by_cases hn : InIntervals (n-x) xs <;> simp [hn] <;> omega

def SumReach (S : Finset ℕ) (n : ℕ) : Prop := ∃ T ⊆ S, ∑ t ∈ T, t = n

theorem sumReach_insert (S : Finset ℕ) (x n : ℕ) (hx : x ∉ S) :
    SumReach (insert x S) n ↔ SumReach S n ∨ (x ≤ n ∧ SumReach S (n-x)) := by
  constructor
  · rintro ⟨T,hT,he⟩
    by_cases h : x ∈ T
    · right
      have hh := Finset.add_sum_erase T (fun t : ℕ => t) h
      rw [he] at hh
      exact ⟨by omega, T.erase x, Finset.subset_insert_iff.mp hT, by omega⟩
    · exact Or.inl ⟨T, (Finset.subset_insert_iff_of_notMem h).mp hT, he⟩
  · rintro (⟨T,hT,he⟩ | ⟨hxn,T,hT,he⟩)
    · exact ⟨T, hT.trans (Finset.subset_insert x S), he⟩
    · refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
      rw [Finset.sum_insert (fun h => hx (hT h)), he]
      omega

theorem interval_step (S : Finset ℕ) (xs : List (ℕ × ℕ))
    (hS : ∀ n, SumReach S n ↔ InIntervals n xs) (x : ℕ) (hx : x ∉ S) :
    ∀ n, SumReach (insert x S) n ↔
      InIntervals n (unionFast xs (shiftIntervals x xs)) := by
  intro n
  rw [sumReach_insert S x n hx, in_unionFast, in_shiftIntervals, hS, hS]

end A126326Certificate
