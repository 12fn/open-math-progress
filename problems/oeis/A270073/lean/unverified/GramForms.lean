import GramExpand
namespace FourSquareRefinement.Blade
variable {b : Bool} {d u v f : Spin}

lemma metricComm (b : Bool) (u v : Spin) : metric b u v=metric b v u := by
  unfold metric; ring

lemma altComm (b : Bool) (u v : Spin) : alt b u v=alt b v u := by
  unfold alt inner
  rw [metricComm]
  ring

lemma volume (hf : 0<wt f) (hd : On b 0 0 f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    (rows ![extra b d,d,u,v]).det^2=(2*sg b*lengthD d)^2 := by
  have hdd : metric b d d=0 := by simpa using On.metricEq hf hd
  have hdu : metric b d u=0 := by simpa using On.polarEq hf hd hu
  have hdv : metric b d v=0 := by simpa using On.polarEq hf hd hv
  have huv : metric b u v=0 := by simpa using On.polarEq hf hu hv
  have huu : metric b u u=sg b := by simpa using On.metricEq hf hu
  have hvv : metric b v v=6 := by simpa using On.metricEq hf hv
  have h := metricGram b ![extra b d,d,u,v]
  rw [secondRow _ _ _ _ _ hdd hdu hdv ((metricComm _ _ _).trans hdu)
    ((metricComm _ _ _).trans hdv) huv,metricComm b d,extraMetric hdd,huu,hvv] at h
  apply mul_left_cancel₀ (show -6*sg b ≠ 0 by cases b <;> decide)
  linear_combination -h

def entry (b : Bool) (d u v : Spin) :=
  cost d * alt b u v + alt b u d * alt b v d

lemma gramAlt (hdd : metric b d d=0) (hdu : metric b d u=0)
    (hdv : metric b d v=0) :
    cost d*(gramMat (alt b) ![extra b d,d,u,v]).det =
      -8*sg b*lengthD d*(entry b d u u*entry b d v v-entry b d u v^2) := by
  have h1 : alt b (extra b d) d=0 := by rw [extraAlt,hdd,mul_zero]
  have h2 : alt b (extra b d) u=0 := by rw [extraAlt,hdu,mul_zero]
  have h3 : alt b (extra b d) v=0 := by rw [extraAlt,hdv,mul_zero]
  have h4 : alt b d d = -cost d := by rw [alt,hdd]; simp [inner,cost,pow_two,mul_assoc]
  rw [firstRow _ _ _ _ _ h1 h2 h3,extraAlt,metricComm b d,extraMetric hdd,h4,
    altComm b v u,altComm b d u,altComm b d v]
  unfold entry
  ring

lemma volumeAlt (hf : 0<wt f) (hd : On b 0 0 f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    cost d*(gramMat (alt b) ![extra b d,d,u,v]).det =
      -8*sg b*lengthD d*(entry b d u u*entry b d v v-entry b d u v^2) := by
  have hdd : metric b d d=0 := by simpa using On.metricEq hf hd
  have hdu : metric b d u=0 := by simpa using On.polarEq hf hd hu
  have hdv : metric b d v=0 := by simpa using On.polarEq hf hd hv
  exact gramAlt hdd hdu hdv

theorem determinant (hf : 0<wt f) (hd : Dir b f d)
    (hu : On b 1 0 f u) (hv : On b 0 1 f v) :
    entry b d u u*entry b d v v-entry b d u v^2=32*cost d*lengthD d := by
  have hdd : metric b d d=0 := by simpa using On.metricEq hf hd.hom
  have hpos := lengthSign hdd (hd.pos hf)
  have h := volumeAlt hf hd.hom hu hv
  rw [altGram,volume hf hd.hom hu hv] at h
  apply mul_left_cancel₀ hpos.ne'
  cases b <;> simp only [sg,if_true,Bool.false_eq_true,if_false] at h ⊢ <;>
    linarith only [h]

end FourSquareRefinement.Blade
