import RegEquiv
namespace FourSquareRefinement.Blade

def sg (b : Bool) : ℤ := if b then 1 else -1
def metric (b : Bool) (p q : Spin) :=
  p.a*q.a+p.b*q.b+p.c*q.c-2*sg b*(p.b*q.c+p.c*q.b)+2*sg b*p.d*q.d
def alt (b : Bool) (p q : Spin) := 2*metric b p q-inner p q
def extra (b : Bool) (d : Spin) : Spin :=
  ⟨4*d.a,2*d.b-sg b*d.c,2*d.c-sg b*d.b,2*d.d⟩
def lengthD (d : Spin) := 3*d.b*d.c-2*d.d^2

variable {b : Bool} {f p q d : Spin} {r s i j : ℤ}

lemma On.metricEq (hf : 0 < wt f) (hp : On b r s f p) :
    metric b p p=sg b*r^2+6*s^2 := by
  have h := sufficient hp hf
  rw [coordsRel] at h
  cases b <;> simp only [row,grid,plus,minus,frame,signs,metric,sg,Bool.false_eq_true,if_true,if_false] at h ⊢
  · apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination -h
  · apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination h

lemma On.polarEq (hf : 0 < wt f) (hp : On b r s f p) (hq : On b i j f q) :
    metric b p q=sg b*r*i+6*s*j := by
  have h := On.metricEq hf (hp.mixOn hq 1)
  have h1 := On.metricEq hf hp
  have h2 := On.metricEq hf hq
  simp only [metric,step,Spin.addMul] at *
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination h-h1-h2

lemma extraMetric (hd : metric b d d=0) :
    metric b (extra b d) d=2*sg b*lengthD d := by
  cases b <;> simp only [metric,sg,extra,lengthD,if_true,Bool.false_eq_true,if_false] at *
  all_goals linear_combination 4*hd

lemma extraAlt (b : Bool) (d p : Spin) : alt b (extra b d) p = 4*metric b d p := by
  cases b <;> simp only [alt,metric,sg,inner,extra,if_true,Bool.false_eq_true,if_false] <;> ring

lemma lengthSign (hd : metric b d d=0) (hc : 0 < cost d) :
    0 < sg b*lengthD d := by
  unfold cost at hc
  cases b <;> simp only [sg,lengthD,metric,if_true,Bool.false_eq_true,if_false] at *
  · nlinarith [sq_nonneg (d.b+d.c)]
  nlinarith [sq_nonneg (d.b-d.c)]

end FourSquareRefinement.Blade
