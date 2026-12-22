import Codes

def Achievable (n q m : Nat) : Prop := ∃ C, Perfect n q m C
def lowerFour (q : Nat) := (q*((2*q+2)/3)+3)/4
def upperFour (q : Nat) := q+q*(2*(q-1)/3)/4

def classified (q m : Nat) : Prop :=
  if q = 4 then 4 ≤ m ∧ m ≤ 6
  else if q = 6 then m = 6 ∨ 8 ≤ m ∧ m ≤ 10
  else if q = 9 then 15 ≤ m ∧ m ≤ 19
  else lowerFour q ≤ m ∧ m ≤ upperFour q

-- The inherited part of Wei and Ge's Theorem 1.4.
def PreviousResult : Prop :=
  ∀ q m : Nat, 0 < q →
    (Achievable 4 q m → classified q m) ∧
    (classified q m → (q = 19 → m ≠ lowerFour q) →
      (q = 34 → m ≠ lowerFour q) → Achievable 4 q m)

theorem classification_of_previous (old : PreviousResult) (q m : Nat) (hq : 0 < q) :
    Achievable 4 q m ↔ classified q m := by
  obtain ⟨upper,lower⟩ := old q m hq
  refine ⟨upper, fun h => ?_⟩
  by_cases a : q = 19 ∧ m = lowerFour q
  · obtain ⟨rfl,rfl⟩ := a
    exact ⟨_,ok_code_4_19_62⟩
  by_cases b : q = 34 ∧ m = lowerFour q
  · obtain ⟨rfl,rfl⟩ := b
    exact ⟨_,ok_code_4_34_196⟩
  exact lower h (fun x y => a ⟨x,y⟩) (fun x y => b ⟨x,y⟩)

#print axioms classification_of_previous
