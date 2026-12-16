import SvA
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def Frame (a b c d l r : ℂ) : Prop :=
  conj a*a+conj c*c=l ∧ conj b*b+conj d*d=r ∧ conj a*b+conj c*d=0

theorem vector {x y L : ℝ} {z : ℂ} (hy : y < 1) (hl : 1 ≤ L)
    (he : (L-y)*(L-x)=‖z‖^2) :
    ∃ u w : ℂ, conj u*u+conj w*w=1 ∧
      x*u+z*w=L*u ∧ conj z*u+y*w=L*w := by
  let m := Real.sqrt ((L-y)^2+‖z‖^2)
  have h : 0 < L-y := by linarith
  have mp : 0 < m := by unfold m; positivity
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have n : (m:ℂ)^2 = (L-y:ℂ)^2+conj z*z := by
    rw [cn]
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ (L-y)^2+‖z‖^2 by positivity)
  have t : (L-y:ℂ)*(L-x:ℂ)=conj z*z := by
    rw [cn]
    exact_mod_cast he
  refine ⟨(L-y:ℂ)/m,conj z/m,?_,?_,?_⟩
  · trace_state
    simp [div_eq_mul_inv]
    field_simp
    linear_combination -n
  · field_simp
    linear_combination -t
  · field_simp
    ring

theorem rotate {a b c d u w l r : ℂ} (hu : conj u*u+conj w*w=1)
    (hx : (conj a*a+conj c*c)*u+(conj a*b+conj c*d)*w=l*u)
    (hy : (conj b*a+conj d*c)*u+(conj b*b+conj d*d)*w=l*w)
    (ht : conj a*a+conj c*c+(conj b*b+conj d*d)=l+r) :
    Frame (a*u+b*w) (-a*conj w+b*conj u) (c*u+d*w) (-c*conj w+d*conj u) l r := by
  have e : conj (a*u+b*w)*(a*u+b*w)+conj (c*u+d*w)*(c*u+d*w)=l := by
    simp only [map_add,map_mul]
    linear_combination conj u * hx + conj w * hy + l * hu
  refine ⟨e,?_,?_⟩
  · simp only [map_add,map_mul,map_neg,starRingEnd_self_apply] at e ⊢
    linear_combination ht + (conj a*a+conj c*c+(conj b*b+conj d*d))*hu - e
  · apply (map_eq_zero_iff (starRingEnd ℂ) (by exact (starRingEnd ℂ).injective)).mp
    simp only [map_add,map_mul,map_neg,starRingEnd_self_apply]
    linear_combination -w * hx + u * hy

theorem svd (a b c d : ℂ) (h : ‖a*d-b*c‖=1) (hy : ‖b‖^2+‖d‖^2<1)
    (ht : ‖a‖^2+‖c‖^2+(‖b‖^2+‖d‖^2) ≤ 5/2) :
    ∃ (L : ℝ) (u w : ℂ), (1 ≤ L ∧ L ≤ 2) ∧ conj u*u+conj w*w=1 ∧
    Frame (a*u+b*w) (-a*conj w+b*conj u) (c*u+d*w) (-c*conj w+d*conj u) L (↑(L⁻¹):ℂ) := by
  obtain ⟨L,hl,hl',he,hh⟩ := eigen (conj a*b+conj c*d) (by positivity) hy
    ((gram a b c d).trans (by rw [h,one_pow])) ht
  obtain ⟨u,w,hu,hx,hw⟩ := vector hy hl he
  refine ⟨L,u,w,⟨hl,hl'⟩,hu,rotate hu ?_ ?_ ?_⟩
  · simp only [Complex.ofReal_add] at hx
    rw [cn,cn c]
    exact hx
  · simp only [Complex.ofReal_add,map_add,map_mul,starRingEnd_self_apply] at hw
    rw [cn b,cn d]
    convert hw using 1
    ring
  · rw [cn,cn c,cn b,cn d]
    exact_mod_cast hh

end
end OMA.A274721.Split
