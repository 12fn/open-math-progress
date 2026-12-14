import CircBranch4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma branch_size (hp : p.Prime) (k : ℕ) (a : Label p) :
    Nat.card (Branch hp k a)=p^k := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let := Fintype.ofEquiv _ (line hp)
  induction k generalizing a with
  | zero => simp [Branch]
  | succ k ih =>
    let (b : Step hp a) := branch_finite hp k b.val
    have hc := step_size hp a
    rw [Nat.card_eq_fintype_card] at hc
    rw [Branch,Nat.card_sigma]
    simp [ih,hc,pow_succ']

lemma block_size (hp : p.Prime) (k : ℕ) :
    Nat.card ((a : Label p) × Branch hp k a)=(p+1)*p^k := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let := Fintype.ofEquiv _ (line hp)
  let (a : Label p) := branch_finite hp k a
  have hc := label_card hp
  rw [Nat.card_eq_fintype_card] at hc
  rw [Nat.card_sigma]
  simp [branch_size,hc]


end FourSquareRefinement.Circle
