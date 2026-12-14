import CircTail4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable {F : Type} [Field F] {q a b : ℍ[F]}

lemma coord_nonzero (h : q≠0) : ∃ v : ℍ[F], (q*v).re≠0 := by
  by_contra! e
  have a := e 1
  simp only [Quaternion.re_mul] at e
  have b := e ⟨0,1,0,0⟩
  have c := e ⟨0,0,1,0⟩
  have d := e ⟨0,0,0,1⟩
  simp at a
  simp at b c d
  exact h (Quaternion.ext _ _ a b c d)

lemma sandwich (ht : (2:F)≠0) (h : q≠0) (ha : star q*a=0) (hb : star q*b=0) :
    star a*b=0 := by
  obtain ⟨v,hv⟩ := coord_nonzero h
  have he := self_add_star' (q*v)
  rw [star_mul] at he
  have hh := congrArg star ha
  rw [star_mul,star_star,star_zero] at hh
  have hz : star a*((q*v+star v*star q)*b)=0 := by
    rw [add_mul,mul_assoc (star v),hb,mul_zero,add_zero,← mul_assoc,← mul_assoc,
      hh,zero_mul,zero_mul]
  rw [he,coe_mul_eq_smul,mul_smul_comm] at hz
  exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero ht hv)

lemma unique_odd (hp : p.Prime) (ht : p≠2) (h : modQ p w≠0)
    {a b : Label p} (ha : marked w a) (hb : marked w b) : a=b := by
  have : Fact p.Prime := ⟨hp⟩
  exact form_orthogonal (sandwich (two_ne hp ht) h ha hb)


end FourSquareRefinement.Circle
