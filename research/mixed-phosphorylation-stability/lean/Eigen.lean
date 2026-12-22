import lean.Kinase
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Kinase

def Growing (k a B T D E : ℝ) : Prop :=
  ∃ z x b c y e l : ℂ, 0 < z.re ∧ c ≠ 0 ∧
    z*x = -k*x + a*(b+c) + b + 100*l ∧
    z*b = k*x - a*(b+c) - 2*b ∧
    z*c = b - c ∧
    z*y = c - B*y + T*(e+l) + e ∧
    z*e = B*y - T*(e+l) - 19/10*e ∧
    z*l = -D*(x+b+c+y+e+l) - E*(e+l) - 101*l

theorem quad (B T : ℝ) (hB : 0 < B) (hT : 0 < T) (z : ℂ) (hz : 0 < z.re) :
    z*(z+19/10+T)+B*(z+9/10) ≠ (0:ℂ) := by
  intro he
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im] at hi hr
  have hz' : z.im * (2*z.re+19/10+T+B) = 0 := by linarith
  have h0 := (mul_eq_zero.mp hz').resolve_right (by positivity)
  rw [h0] at hr
  nlinarith [mul_pos hz hT, mul_pos hB hz]

set_option maxHeartbeats 600000 in
theorem grow (h a B T D E : ℝ) (hh : 0 < h) (hB : 0 < B) (hT : 0 < T)
    (hs : Complex.normSq (value R h a B T D E) < Complex.normSq (value L h a B T D E)) :
    Growing (1/h) a B T D E := by
  obtain ⟨z,hz,he⟩ := find_root h a B T D E hs
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let b := z+1
  let x := (h:ℂ)*((z+2)*b+a*(b+1))
  let l := (z*x+(z+1)*b)*(1/100)
  let M := z*(z+19/10+T)+B*(z+9/10)
  let N := (B:ℂ)-z*T*l
  let c := z*M
  let y := M-(z+9/10)*N
  have e1 : (↑(1/h) : ℂ)*x = (z+2)*b+a*(b+1) := by
    dsimp only [x]
    rw [Complex.ofReal_div, Complex.ofReal_one, ← mul_assoc,
        one_div, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul]
  have e2 : 100*l = z*x+(z+1)*b := by dsimp only [l]; ring
  have e3 : z*(y+z*N) = c-9/10*(z*N) := by dsimp only [y,c]; ring
  have e4 : z*(z*N) = B*y - T*(z*N+l*c) - 19/10*(z*N) := by
    dsimp only [y,c,M,N]
    ring
  change (z*(z+101+E)*l + D*(z*(x+b+1+l)+1))*M + (z*E-9/10*D)*N = 0 at he
  refine ⟨z,x*c,b*c,c,y,z*N,l*c,hz,mul_ne_zero hn (quad B T hB hT z hz),?_,?_,?_,?_,e4,?_⟩
  · linear_combination c*e1 - c*e2
  · linear_combination -c*e1
  · dsimp only [b]; ring
  · linear_combination e3 - e4
  · dsimp only [c,y]
    linear_combination he

#print axioms grow
#print axioms choose_flux
