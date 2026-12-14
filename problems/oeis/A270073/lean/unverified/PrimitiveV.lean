import ExactSearch
namespace FourSquareRefinement.Spin
open Point
def Primitive (v : Point) :=
  ∀ d : ℤ, d ∣ v.x → d ∣ v.y → d ∣ v.z → d ∣ v.w → d^2=1

lemma noSplitPrim {v : Point} (hv : v.Q=0) (hp : 0<v.N) (hns : ¬Split v) :
    Primitive v := by
  rintro d ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩
  have hd : d≠0 := by
    intro h
    simp [N,hx,hy,hz,hw,h] at hp
  have ht : d ∣ v.t := by
    apply (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    refine ⟨x*y+2*z*w,?_⟩
    rw [← sub_eq_zero.mp hv,hx,hy,hz,hw]
    ring
  obtain ⟨t,ht⟩ := ht
  let u := Point.mk x y z w t
  have hu : u.Q=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    simp only [Q,u,hx,hy,hz,hw,ht] at hv ⊢
    linear_combination hv
  have hu' : v.N=d^2*u.N := by simp only [u,N,hx,hy,hz,hw]; ring
  have hn : 0<u.N := pos_of_mul_pos_right (hu' ▸ hp) (sq_nonneg _)
  have ho : u.polar v=0 := by
    simp only [u,polar,Q,hx,hy,hz,hw,ht] at hu ⊢
    linear_combination 2*d*hu
  have he : u.dot v=d*u.N := by simp only [u,N,Point.dot,hx,hy,hz,hw]; ring
  by_contra h
  have hd' : 1 < d^2 := by have := sq_pos_of_ne_zero hd; omega
  apply hns
  apply splitStep hv hu ho hn (by nlinarith)
  rw [he,abs_mul,abs_of_pos hn]
  have h₁ := abs_pos.mpr hd
  nlinarith [show 1 ≤ |d| by omega]

end FourSquareRefinement.Spin
