/-! Check reversal with arbitrary rooted grafts at the level of quartets.
Each index is the peeling rank of an entire graft. -/
namespace Combs

/-- Pairing of the first two labels against the third. The flag P gives
the local triple if all three are in the same graft. -/
def cherry (i j k : Nat) (P : Prop) :=
  (i = j ∧ (i ≠ k ∨ P)) ∨ (i ≠ j ∧ k < i ∧ k < j)

/-- Quartet split of the first two against the last two. -/
def split (i j k l : Nat) (P Q R S : Prop) :=
  (cherry i j k P ∧ cherry i j l Q) ∨ (cherry k l i R ∧ cherry k l j S)

/-- Any pattern of coincidences of the four indices is allowed. -/
theorem reversal (i j k l M : Nat) (hi : i ≤ M) (hj : j ≤ M) (hk : k ≤ M) (hl : l ≤ M)
    (P Q R S : Prop) :
    split i j k l P Q R S ↔ split (M-i) (M-j) (M-k) (M-l) P Q R S := by
  unfold split cherry
  grind

#print axioms Combs.reversal
end Combs
