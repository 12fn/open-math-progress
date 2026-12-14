import CircNormal4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

def marked (w : ℍ[ℤ]) (a : Label p) := star (modQ p w)*form p a=0

lemma exists_marked (hp : p.Prime) (hf : Squarefree n) (hd : p ∣ n) (hw : normSq w=n) :
    ∃ a : Label p, marked w a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,_,hi⟩ := choose_axis hp hd hf hw
  have hn := mod_null (p:=p) (a:=w) (by rw [hw]; exact_mod_cast hd)
  obtain ⟨r,u,he,he'⟩ := choose_chart i hn hi
  apply normal he'
  · rw [chart_norm,add_assoc,he,add_neg_cancel]
  · fin_cases i <;> rfl
  fin_cases i <;> simp [chart]

lemma mod_scale (p : ℕ) (s : ℤ) (t : ℍ[ℤ]) : modQ p (s • t)=(s:ZMod p) • modQ p t := by
  apply Quaternion.ext <;> simp [modQ] <;> rfl

lemma mod_multiple (p : ℕ) (t : ℍ[ℤ]) : modQ p ((p:ℤ) • t)=0 := by
  rw [mod_scale,Int.cast_natCast,ZMod.natCast_self,zero_smul]

lemma mark_rep (hp : p.Prime) (a : Label p) : marked (representative hp a) a := by
  let b := asNode hp a
  have h : star (liftQ b)*liftQ b=(p:ℤ) • (↑(mult b) : ℍ[ℤ]) := by
    rw [star_mul_self,lift_norm,Quaternion.coe_mul,coe_mul_eq_smul]
    rfl
  obtain ⟨e,he⟩ := preserves (mult_lim hp b).1 (lift_norm b) h
  have hu := congrArg star he
  rw [star_mul,star_star,Quaternion.star_smul] at hu
  rw [marked,← label_mod hp a,← mod_star,← mod_mul]
  exact (congrArg (modQ p) hu).trans (mod_multiple _ _)

lemma mark_factor (hp : p.Prime) (a : Label p) (t : ℍ[ℤ]) :
    marked (representative hp a*t) a := by
  rw [marked,mod_mul,star_mul,mul_assoc,show star (modQ p (representative hp a))*form p a=0
    from mark_rep hp a,mul_zero]

lemma factor_mark (hp : p.Prime) {a : Label p} (h : marked w a) :
    ∃ b : ℍ[ℤ], w=representative hp a*b := by
  rw [marked,← label_mod hp a,lift_mod] at h
  exact image_dvd hp h


end FourSquareRefinement.Circle
