import CircUniqueWord4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma conjugate_label (hp : p.Prime) (a : Label p) :
    ∃! b : Label p, marked (star (representative hp a)) b := by
  have he : normSq (star (representative hp a))=p := by rw [normSq_star,rep_norm]
  obtain ⟨b,hb⟩ := exists_marked hp hp.squarefree (dvd_refl _) he
  exact ⟨b,hb,fun c hc => distinct (m:=1) hp (by simpa using hp.squarefree)
    (by simpa using he) hc hb⟩

noncomputable def back (hp : p.Prime) (a : Label p) : Label p :=
  Classical.choose (conjugate_label hp a).exists

lemma back_mark (hp : p.Prime) (a : Label p) :
    marked (star (representative hp a)) (back hp a) :=
  Classical.choose_spec (conjugate_label hp a).exists

lemma back_zero (hp : p.Prime) (a : Label p) :
    modQ p (representative hp a*representative hp (back hp a))=0 := by
  obtain ⟨v,hv⟩ := factor_mark hp (back_mark hp a)
  have hu : normSq v=1 := by
    have he := congrArg normSq hv
    rw [normSq_star,map_mul,rep_norm,rep_norm] at he
    exact mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) (by rw [← he,mul_one])
  have he := congrArg (fun t => t*star v) hv
  change star _*star v=representative hp _*v*star v at he
  rw [mul_assoc,self_mul_star,hu,Quaternion.coe_one,mul_one] at he
  rw [← he,← mul_assoc,self_mul_star,rep_norm,coe_mul_eq_smul,mod_multiple]


end FourSquareRefinement.Circle
