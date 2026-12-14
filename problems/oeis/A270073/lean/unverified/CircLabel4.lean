import CircProduct4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

abbrev Pairs (p : ℕ) := {z : ZMod p × ZMod p // z.1^2+z.2^2= -1}
abbrev Roots (p : ℕ) := {i : ZMod p // i^2= -1}
abbrev Label (p : ℕ) := Pairs p ⊕ Roots p

def form (p : ℕ) : Label p → ℍ[ZMod p]
  | .inl z => chart 0 z.val.1 z.val.2
  | .inr i => chart 1 0 i.val

lemma not_three (hp : p.Prime) (i : Roots p) : p%4≠3 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨i.val,by rw [← sq,i.property]⟩

def asNode (hp : p.Prime) : Label p → Node p
  | .inl z => ⟨0,z.val.1,z.val.2,fun _ => rfl,z.property⟩
  | .inr i => ⟨1,0,i.val,fun h => (not_three hp i h).elim,by simpa using i.property⟩

def representative (hp : p.Prime) (a : Label p) := imageQ (asNode hp a)

lemma label_mod (hp : p.Prime) (a : Label p) :
    modQ p (liftQ (asNode hp a))=form p a := by rw [lift_mod]; cases a <;> rfl

lemma rep_norm (hp : p.Prime) (a : Label p) : normSq (representative hp a)=p :=
  image_norm hp _

lemma form_orthogonal [Fact p.Prime] {a b : Label p} (h : star (form p a)*form p b=0) : a=b := by
  have hr := congrArg (fun t : ℍ[ZMod p] => t.re) h
  have hi := congrArg (fun t : ℍ[ZMod p] => t.imI) h
  have hj := congrArg (fun t : ℍ[ZMod p] => t.imJ) h
  have hk := congrArg (fun t : ℍ[ZMod p] => t.imK) h
  simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_zero,imI_zero,imJ_zero,imK_zero] at hr hi hj hk
  cases a <;> cases b
  · apply congrArg Sum.inl
    apply Subtype.ext
    apply Prod.ext
    · simp [form,chart,← sub_eq_add_neg] at hj; exact (sub_eq_zero.mp hj).symm
    simp [form,chart,← sub_eq_add_neg] at hk; exact (sub_eq_zero.mp hk).symm
  · simp [form,chart,← sub_eq_add_neg] at hr
  · simp [form,chart,← sub_eq_add_neg] at hr
  apply congrArg Sum.inr
  apply Subtype.ext
  simp [form,chart,← sub_eq_add_neg] at hi; exact (sub_eq_zero.mp hi).symm


end FourSquareRefinement.Circle
