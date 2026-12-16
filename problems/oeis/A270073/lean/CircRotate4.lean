import CircSplit4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

abbrev Round (p : ℕ) := {z : ZMod p × ZMod p // z.1^2+z.2^2=1}

def rotate (a : Pairs p) : Round p ≃ Pairs p where
  toFun b := ⟨(a.val.1*b.val.1-a.val.2*b.val.2,a.val.1*b.val.2+a.val.2*b.val.1),by
    dsimp
    linear_combination (b.val.1^2+b.val.2^2)*a.property - b.property⟩
  invFun b := ⟨(-a.val.1*b.val.1-a.val.2*b.val.2,a.val.2*b.val.1-a.val.1*b.val.2),by
    dsimp
    linear_combination (b.val.1^2+b.val.2^2)*a.property - b.property⟩
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp; linear_combination -b.val.1*a.property
    dsimp; linear_combination -b.val.2*a.property
  right_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp; linear_combination -b.val.1*a.property
    dsimp; linear_combination -b.val.2*a.property

lemma base (hp : p.Prime) : Nonempty (Pairs p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨⟨(x,y),h⟩⟩

variable [Fact p.Prime]

def pole (p : ℕ) : Round p := ⟨(-1,0),by simp⟩
def ray (x : ZMod p) (h : 1+x^2≠0) : Round p :=
  ⟨((1-x^2)/(1+x^2),2*x/(1+x^2)),by dsimp; field_simp;ring⟩

def param (p : ℕ) [Fact p.Prime] : Option (ZMod p) → Round p ⊕ Roots p
  | none => .inl (pole p)
  | some t => if h : 1+t^2=0 then .inr ⟨t,by linear_combination h⟩ else .inl (ray t h)

def slope (p : ℕ) [Fact p.Prime] : Round p ⊕ Roots p → Option (ZMod p)
  | .inr t => some t.val
  | .inl a => if 1+a.val.1=0 then none else some (a.val.2/(1+a.val.1))


end FourSquareRefinement.Circle
