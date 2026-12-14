import LiftClass
namespace FourSquareRefinement.Cornacchia

def run (n A B d N h : ℤ) : ℤ × ℤ :=
  let uv := pick (A*n) (A*N) (A*h+B*d)
  ((uv.1-B*d*uv.2)/A,d*uv.2)

variable {n A B C d N h : ℤ}

lemma Class.large (hc : Class n A B C d N h) (hA : 0<A) (ha : A<n) :
    A*n < (A*N)^2 := by
  have hl : d ≤ A := Int.le_of_dvd hA hc.divisor
  have hn : n ≤ A*N := by rw [hc.prod]; exact mul_le_mul_of_nonneg_right hl hc.hN.le
  nlinarith

lemma Class.run_eq (hc : Class n A B C d N h) (hA : 0<A) (ha : A<n) :
    let uv := pick (A*n) (A*N) (A*h+B*d)
    let ab := run n A B d N h
    uv.2 ≠ 0 ∧ (∃ j, ab.1=h*uv.2+N*j) ∧ ab.2=d*uv.2 ∧ A*ab.1+B*ab.2=uv.1 := by
  let uv := pick (A*n) (A*N) (A*h+B*d)
  have hn := hc.hN
  have hp : 0<n := hA.trans ha
  obtain ⟨_,hv,⟨j,hj⟩,_⟩ := spec (A*h+B*d) (show 0 ≤ A*n by positivity)
      (show 0 < A*N by positivity) (hc.large hA ha)
  change uv.1-(A*h+B*d)*uv.2=A*N*j at hj
  have he : (uv.1-B*d*uv.2)/A=h*uv.2+N*j := by
    rw [show uv.1-B*d*uv.2=A*(h*uv.2+N*j) by linear_combination hj,
      Int.mul_ediv_cancel_left _ hA.ne']
  refine ⟨hv,⟨j,he⟩,rfl,?_⟩
  change A*((uv.1-B*d*uv.2)/A)+B*(d*uv.2)=uv.1
  rw [he]; linear_combination -hj

lemma Class.multiple (hc : Class n A B C d N h) (Y j : ℤ) :
    n ∣ F A B C (h*Y+N*j) (d*Y) := by
  obtain ⟨k,hk⟩ := hc.root
  obtain ⟨E,hE⟩ := hc.divisor
  refine ⟨k*Y^2+E*j*(2*h*Y+N*j)+2*B*j*Y,?_⟩
  rw [hc.prod,hE] at hk ⊢
  unfold F at *
  linear_combination Y^2*hk

lemma identity (A B C a b : ℤ) :
    A*F A B C a b = (A*a+B*b)^2+(A*C-B^2)*b^2 := by unfold F; ring

end FourSquareRefinement.Cornacchia
