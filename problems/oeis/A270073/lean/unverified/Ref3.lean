import RatNorm3
namespace FourSquareRefinement.Blade
variable {b : Bool} {d : Spin}

def refV (b : Bool) (d : Spin) : Spin :=
  ⟨d.c-2*sg b*d.b,0,-d.a,0⟩
def refH (b : Bool) (d : Spin) := entry b d (refV b d) (refV b d)

lemma refOrth (b : Bool) (d : Spin) : metric b d (refV b d)=0 := by
  simp only [metric,refV]; ring

lemma refLeft (b : Bool) (d : Spin) :
    refH b d=(d.a*(d.c+2*sg b*d.b))^2+cost d*(d.c-2*sg b*d.b)^2 := by
  simp only [refH,entry,alt,metric,inner,refV]
  ring

lemma refRight (hd : metric b d d=0) :
    -sg b*refH b d=(2*d.d*d.c)^2-(2*lengthD d)*(2*d.b)^2 := by
  rw [refLeft]
  cases b <;> simp only [cost,lengthD,metric,sg,if_true,Bool.false_eq_true,if_false] at *
  · linear_combination 2*(d.c^2+4*d.b^2)*hd
  linear_combination -2*(d.c^2+4*d.b^2)*hd

lemma refNe (hd : metric b d d=0) (hp : Primitive d) (hc : 0<cost d) : refH b d≠0 := by
  intro h0
  have h := refRight hd
  rw [h0,mul_zero] at h
  have hz : d.b=0 := by
    by_contra hn
    exact Pell.nonsquare (a:=2*d.d*d.c) (b:=2*d.b) (squareObstruction hd hp)
      (by omega) (by linear_combination -h)
  rw [refLeft,hz] at h0
  have hw : d.c=0 := by
    by_contra hn
    simp only [mul_zero,add_zero,sub_zero] at h0
    nlinarith [mul_pos hc (sq_pos_of_ne_zero hn)]
  unfold cost at hc
  unfold metric at hd
  rw [hz,hw] at hd hc
  have ht : d.d≠0 := by
    intro ht
    simp [ht] at hd
    nlinarith
  cases b
  · exact Pell.nonsquare (a:=d.a) (b:=d.d) (d:=2) (by decide +kernel) ht
      (by norm_num [sg] at hd; nlinarith)
  norm_num [sg] at hd
  nlinarith [sq_nonneg d.d]

end FourSquareRefinement.Blade
