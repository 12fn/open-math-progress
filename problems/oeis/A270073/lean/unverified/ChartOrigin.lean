import ChartEven
namespace FourSquareRefinement.Blade

lemma parity {x : ℤ} (h : (x : ZMod 2)=0) : 2 ∣ x := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h

variable (b : Bool) (r s : ℤ) (f : Spin)

lemma originU : Origin b r s f (axis (signs b) f).U := by
  apply Chart.correct (thirdChart _ _ _ _)
    (if b then r*f.a*f.c else r*f.a*(f.a+f.c))
  rw [show (-2:ℤ)*T (signs b) r s f=2*(-T (signs b) r s f) by ring]
  cases b
  · apply minusEven _ _ 0 _ _
    apply parity
    simp only [signs,Bool.false_eq_true,if_false,T,P,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    rw [show (12:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))-i*a^2+i*a*(a+c)*(c^2-a^2)=0 := by decide +kernel
    linear_combination h f.a f.c r
  · apply plusEven _ _ 0 _ _
    apply parity
    simp only [signs,if_true,T,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))+i*a*c*c^2=0 := by decide +kernel
    linear_combination h f.a f.c r

lemma originV : Origin b r s f (axis (signs b) f).V := by
  apply Chart.correct (fourthChart _ _ _ _)
    (if b then 0 else r*f.c*(f.a+f.c))
  cases b
  · apply minusEven _ _ _ 0 _
    apply parity
    simp only [signs,Bool.false_eq_true,if_false,T,R,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    rw [show (12:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))+i*c^2+i*c*(a+c)*(c^2-a^2)=0 := by decide +kernel
    linear_combination h f.a f.c r
  · apply plusEven _ _ _ 0 _
    simp

end FourSquareRefinement.Blade
