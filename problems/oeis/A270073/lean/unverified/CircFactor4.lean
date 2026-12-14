import CircNode4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma preserves {s : ℤ} {t b : ℍ[ℤ]} (hs : 0<s) (ht : normSq t=(p:ℤ)*s)
    (he : star w*t=(p:ℤ) • b) :
    ∃ a : ℍ[ℤ], star w*(reduce p s t).2=(p:ℤ) • a := by
  by_cases hd : s ∣ (p:ℤ)
  · rw [stop hd]; exact ⟨b,he⟩
  obtain ⟨hl,hu⟩ := strict hs ht hd
  rw [step hs ht hd]
  apply preserves (b:=star w-b*star (centerQ s t)) hl (next_norm hs ht)
  erw [nextT,mul_sub,mul_coe_eq_smul (p:ℤ) (star w),← mul_assoc,he,smul_mul_assoc,smul_sub] <;> rfl
termination_by s.toNat
decreasing_by omega

lemma image_dvd (hp : p.Prime) {a : Node p}
    (h : star (modQ p w)*chart a.i a.r a.u=0) :
    ∃ b : ℍ[ℤ], w=imageQ a*b := by
  rw [← lift_mod,← mod_star,← mod_mul] at h
  obtain ⟨b,hb⟩ := unmod h
  obtain ⟨e,he⟩ := preserves (mult_lim hp a).1 (lift_norm a) hb
  refine ⟨star e,recover hp.ne_zero (image_norm hp a) ?_⟩
  have hh := congrArg star he
  rw [star_mul,star_star,Quaternion.star_smul] at hh
  exact hh

lemma divides (hf : Squarefree n) (hp : p.Prime) (hd : p ∣ n) (hw : normSq w=n) :
    ∃ (a : Node p) (b : ℍ[ℤ]), w=imageQ a*b := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,hi'⟩ := choose_axis hp hd hf hw
  have hn := mod_null (p:=p) (a:=w) (by rw [hw]; exact_mod_cast hd)
  obtain ⟨r,u,he,he'⟩ := choose_chart i hn hi'
  exact ⟨⟨i,r,u,hi,he⟩,image_dvd hp (a:=⟨i,r,u,hi,he⟩) he'⟩

lemma factor (hf : Squarefree (p*m)) (hp : p.Prime) (hw : normSq w=(p*m:ℕ)) :
    ∃ (a : Node p) (b : ℍ[ℤ]), normSq b=m ∧ w=imageQ a*b := by
  obtain ⟨a,b,he⟩ := divides hf hp (dvd_mul_right _ _) hw
  rw [he,map_mul,image_norm hp,Nat.cast_mul] at hw
  exact ⟨a,b,mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) hw,he⟩


end FourSquareRefinement.Circle
