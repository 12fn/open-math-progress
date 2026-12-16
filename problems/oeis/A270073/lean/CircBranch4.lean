import CircBackIff4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

abbrev Step (hp : p.Prime) (a : Label p) := {b : Label p // b≠back hp a}

def Branch (hp : p.Prime) : ℕ → Label p → Type
  | 0,_ => Unit
  | k+1,a => (b : Step hp a) × Branch hp k b.val

lemma step_size (hp : p.Prime) (a : Label p) : Nat.card (Step hp a)=p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  letI := Fintype.ofEquiv _ (line hp)
  have hc := label_card hp
  rw [Nat.card_eq_fintype_card] at hc
  change Nat.card {b : Label p // ¬ b=back hp a}=p
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,hc]
  simp

lemma branch_finite (hp : p.Prime) (k : ℕ) (a : Label p) : Finite (Branch hp k a) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  letI := Fintype.ofEquiv _ (line hp)
  induction k generalizing a with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k ih =>
    letI (b : Step hp a) := ih b.val
    rw [Branch]
    infer_instance


end FourSquareRefinement.Circle
