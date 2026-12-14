import RefDet3
namespace FourSquareRefinement.Blade
variable {b : Bool} {d p : Spin}

lemma refProduct (hd : metric b d d=0) (hc : 0 < cost d) (hp : metric b d p=0) :
    refH b d*entry b d p p=entry b d (refV b d) p^2+
      cost d*(2*lengthD d)*(4*(d.b*p.d-d.d*p.b))^2 := by
  have hpos := lengthSign hd hc
  have h := gramAlt hd (refOrth b d) hp
  rw [altGram,refDet hd hp,extraMetric hd] at h
  unfold refH
  apply mul_left_cancel₀ hpos.ne'
  cases b <;> simp only [sg,if_true,Bool.false_eq_true,if_false] at h ⊢ <;>
    linarith only [h]

lemma RNorm.ofInt {x y h c : ℤ} (he : h=x^2+c*y^2) : RNorm c h :=
  ⟨x,y,by exact_mod_cast he.symm⟩

theorem rationalTest (hd : metric b d d=0) (hc : 0 < cost d) (hprim : Primitive d)
    (hp : metric b d p=0) :
    RNorm (cost d) (entry b d p p) ↔
    RNorm (-(2*lengthD d : ℤ)) ((-sg b*entry b d p p : ℤ)) := by
  by_cases he : entry b d p p=0
  · rw [he,mul_zero]
    exact iff_of_true ⟨0,0,by simp⟩ ⟨0,0,by simp⟩
  have h₀ : RNorm (cost d) (refH b d) := RNorm.ofInt (refLeft b d)
  have hi : RNorm ((-(2*lengthD d):ℤ):ℚ) ((-sg b*refH b d : ℤ)) := by
    apply RNorm.ofInt (x:=2*d.d*d.c) (y:=2*d.b)
    rw [refRight hd]; ring
  have hr : RNorm ((cost d*(2*lengthD d):ℤ):ℚ) ((refH b d*entry b d p p : ℤ)) :=
    RNorm.ofInt (refProduct hd hc hp)
  have hn : (refH b d:ℚ)≠0 := by exact_mod_cast refNe hd hprim hc
  have hs : (sg b:ℚ)≠0 := by cases b <;> norm_num [sg]
  have hl : lengthD d≠0 := right_ne_zero_of_mul (lengthSign hd hc).ne'
  have hk : ((2*lengthD d:ℤ):ℚ)≠0 := by exact_mod_cast mul_ne_zero (by decide : (2:ℤ)≠0) hl
  push_cast at hi hr hk ⊢
  have hu := RNorm.switch (mul_ne_zero hn (by exact_mod_cast he : (entry b d p p:ℚ)≠0))
    (by exact_mod_cast hc.ne' : (cost d:ℚ)≠0) hk hr
  rw [h₀.cancel hn] at hu
  rw [hu,← hi.cancel (h:=-↑(sg b)*(entry b d p p:ℚ)) (mul_ne_zero (neg_ne_zero.mpr hs) hn)]
  cases b <;> simp [sg]

end FourSquareRefinement.Blade
