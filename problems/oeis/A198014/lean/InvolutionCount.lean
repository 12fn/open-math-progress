import Mathlib
namespace OMA.A198014Work

def involutionSetoid {α : Type*} (f : α → α) (hf : Function.Involutive f) : Setoid α where
  r a b := a=b ∨ a=f b
  iseqv := by
    constructor
    · exact fun a => Or.inl rfl
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,hf])
    · intro a b c hab hbc
      rcases hab with hab | hab <;> rcases hbc with hbc | hbc
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (hab.trans hbc)
      · exact Or.inr (by rw [hab,hbc])
      · exact Or.inl (by rw [hab,hbc,hf])

abbrev flipGroup := Equiv.Perm (Fin 2)
def flipSwap : flipGroup := Equiv.swap 0 1

theorem flipGroup_cases (g : flipGroup) : g=1 ∨ g=flipSwap := by
  have hh : ∀ g : flipGroup, g=1 ∨ g=flipSwap := by decide
  exact hh g

@[instance_reducible] def involutionAction {α : Type*} (f : α → α) (hf : Function.Involutive f) : MulAction flipGroup α where
  smul g x := if g=1 then x else f x
  one_smul x := by
    change (if (1 : flipGroup)=1 then x else f x)=x
    simp
  mul_smul g h x := by
    change (if g*h=1 then x else f x)=
      (if g=1 then (if h=1 then x else f x) else f (if h=1 then x else f x))
    rcases flipGroup_cases g with rfl | rfl <;> rcases flipGroup_cases h with rfl | rfl
    all_goals simp [flipSwap,show (Equiv.swap (0 : Fin 2) 1) ≠ 1 by decide]
    exact (hf x).symm

theorem involution_orbitRel {α : Type*} (f : α → α) (hf : Function.Involutive f) (a b : α) :
    letI := involutionAction f hf
    (MulAction.orbitRel flipGroup α) a b ↔ (involutionSetoid f hf) a b := by
  letI := involutionAction f hf
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  change (∃ g : flipGroup, (if g=1 then b else f b)=a) ↔ (a=b ∨ a=f b)
  constructor
  · rintro ⟨g,hg⟩
    rcases flipGroup_cases g with rfl | rfl
    · exact Or.inl (by simpa using hg.symm)
    · exact Or.inr (by simpa [show flipSwap ≠ 1 by decide] using hg.symm)
  · rintro (h | h)
    · exact ⟨1,by simp [h]⟩
    · exact ⟨flipSwap,by simp [h,show flipSwap ≠ 1 by decide]⟩

theorem involution_quotient_count {α : Type*} [Finite α] (f : α → α) (hf : Function.Involutive f) :
    Nat.card α + Nat.card {a : α // f a=a} = 2*Nat.card (Quotient (involutionSetoid f hf)) := by
  classical
  letI := Fintype.ofFinite α
  letI := involutionAction f hf
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel flipGroup α))
  let (g : flipGroup) := Fintype.ofFinite (MulAction.fixedBy α g)
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group flipGroup α
  have hG : (Finset.univ : Finset flipGroup)={1,flipSwap} := by decide
  have hne : (1 : flipGroup) ∉ ({flipSwap} : Finset flipGroup) := by decide
  have hOne : MulAction.fixedBy α (1 : flipGroup)=Set.univ := by ext x; simp
  have hSwap : MulAction.fixedBy α flipSwap={a | f a=a} := by
    ext a
    change (if flipSwap=1 then a else f a)=a ↔ f a=a
    simp [show flipSwap ≠ 1 by decide]
  have hQ : Nat.card (Quotient (MulAction.orbitRel flipGroup α))=
      Nat.card (Quotient (involutionSetoid f hf)) :=
    Nat.card_congr (Quotient.congrRight (involution_orbitRel f hf))
  rw [hG,Finset.sum_insert hne,Finset.sum_singleton] at hB
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [hOne,hSwap,hQ] at hB
  have htwo : Nat.card flipGroup=2 := by simp [Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [htwo] at hB
  have hu : Nat.card (↑(Set.univ : Set α))=Nat.card α := Nat.card_congr (Equiv.Set.univ α)
  rw [hu] at hB
  have hfix : Nat.card (↑({a : α | f a=a} : Set α))=Nat.card {a : α // f a=a} := by
    exact Nat.card_congr {
      toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hfix] at hB
  omega

end OMA.A198014Work
