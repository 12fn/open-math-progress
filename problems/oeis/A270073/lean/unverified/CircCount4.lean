import CircInverse4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

def table2 : Option (ZMod 2) → Label 2
  | none => .inr ⟨1,by decide⟩
  | some t => if t=0 then .inl ⟨(1,0),by decide⟩ else .inl ⟨(0,1),by decide⟩

lemma table2_bij : Function.Bijective table2 := by
  constructor
  · unfold Function.Injective; decide
  unfold Function.Surjective; decide

lemma two_ne (hp : p.Prime) (h : p≠2) : (2:ZMod p)≠0 := by
  have ht : ¬p ∣ 2 := by
    intro hd
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) hd
    omega
  simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ht)

noncomputable def line (hp : p.Prime) : Option (ZMod p) ≃ Label p := by
  by_cases h : p=2
  · subst p; exact Equiv.ofBijective table2 table2_bij
  have : Fact p.Prime := ⟨hp⟩
  exact project (two_ne hp h) (Classical.choice (base hp))

lemma label_card (hp : p.Prime) : Nat.card (Label p)=p+1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← Nat.card_congr (line hp),Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

theorem prime_line (hp : p.Prime) :
    Good p ↔ ∃ t : Option (ZMod p), hit (representative hp (line hp t)) := by
  rw [single hp]
  exact (line hp).symm.exists_congr_left


end FourSquareRefinement.Circle
