import CircMarked4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma overlap {t u a b : ℍ[ℤ]} (hp : p.Prime) (hw : normSq w=(p*m:ℕ))
    (h : star w*t=(p:ℤ) • a) (h' : star w*u=(p:ℤ) • b) :
    (m:ℤ) • (star t*u)=(p:ℤ) • (star a*b) := by
  have he : star (star w*t)*(star w*u)=star ((p:ℤ) • a)*((p:ℤ) • b) := by rw [h,h']
  rw [star_mul,star_star,mul_assoc,← mul_assoc w,self_mul_star,hw,Nat.cast_mul,
    coe_mul_eq_smul,mul_smul_comm,Quaternion.star_smul,smul_mul_assoc,mul_smul_comm,
    mul_smul] at he
  exact cancel_z (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) he

lemma distinct (hp : p.Prime) (hf : Squarefree (p*m)) (hw : normSq w=(p*m:ℕ))
    {a b : Label p} (ha : marked w a) (hb : marked w b) : a=b := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (m:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hp.not_isUnit (hf p (mul_dvd_mul_left p h))
  rw [marked,← label_mod hp a,← mod_star,← mod_mul] at ha
  rw [marked,← label_mod hp b,← mod_star,← mod_mul] at hb
  obtain ⟨u,hu⟩ := unmod ha
  obtain ⟨v,hv⟩ := unmod hb
  have h := congrArg (modQ p) (overlap hp hw hu hv)
  rw [mod_multiple,mod_scale,Int.cast_natCast,mod_mul,mod_star,label_mod,label_mod] at h
  exact form_orthogonal ((smul_eq_zero.mp h).resolve_left hn)

lemma left_cancel {a b c : ℍ[ℤ]} (hn : normSq a≠0) (h : a*b=a*c) : b=c := by
  have hh := congrArg (fun u => star a*u) h
  change star a*(a*b)=star a*(a*c) at hh
  rw [← mul_assoc,← mul_assoc,star_mul_self,coe_mul_eq_smul,coe_mul_eq_smul] at hh
  exact cancel_z hn hh


end FourSquareRefinement.Circle
