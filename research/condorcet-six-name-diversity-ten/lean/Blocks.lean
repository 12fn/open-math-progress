import Lower
import Finite

namespace Diversity

-- Allow bounded-size reduction steps for the large Boolean certificates.
theorem glue {s : Nat} {D : Domain} {A B : List Names} {r q : List (List Nat)}
    (left : allSix s D A r) (right : allSix s D B q) :
    allSix s D (A ++ B) (r ++ q) := by
  induction A generalizing r with
  | nil =>
    cases r with
    | nil => exact right
    | cons => simp [allSix] at left
  | cons x xs ih =>
    cases r with
    | nil => simp [allSix] at left
    | cons y ys =>
      simp only [allSix, Bool.and_eq_true] at left
      simp only [List.cons_append, allSix, Bool.and_eq_true]
      exact ⟨left.1, ih left.2⟩

-- Abundance passes to any domain containing the checked subdomain.
theorem enlarge {X : Names} {s : Nat} {D E : Domain}
    (h : Abundant X D s) (inc : D ⊆ E) : Abundant X E s := by
  intro S sub nd len
  obtain ⟨L,m,b,v⟩ := h S sub nd len
  exact ⟨L,fun _ hw => inc (m hw),b,v⟩

def safeAt (X : Names) (D : Domain) (a : Nat) : Bool :=
  X.all fun b => X.all fun c =>
    !(chainB D a b c && chainB D b c a && chainB D c a b)

theorem extendAll {p : Nat → Bool} {x : Nat} {xs : List Nat}
    (a : p x) (rest : xs.all p) : (x :: xs).all p := by
  rw [List.all_cons, a, rest]
  rfl

end Diversity
