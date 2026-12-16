import Balanced
namespace FourSquareRefinement.Spin
open Point

lemma halfInteger {d : ℤ} (hd : d≠0) (h : d^2≠1) :
    ∃ i j : ℤ, i+j=d ∧ 0 < i^2 ∧ 0 < j^2 ∧ 2*i^2 ≤ d^2 ∧ 2*j^2 ≤ d^2 := by
  have hp : d≠1 := by intro he; rw [he] at h; norm_num at h
  have hm : d≠ -1 := by intro he; rw [he] at h; norm_num at h
  let i := d/2
  let j := d-i
  have he : i+j=d := by unfold j; ring
  have hi : i≠0 := by unfold i; omega
  have hj : j≠0 := by unfold j i; omega
  have hu : i=j ∨ i+1=j := by unfold j i; omega
  refine ⟨i,j,he,sq_pos_of_ne_zero hi,sq_pos_of_ne_zero hj,?_⟩
  rcases hu with h'|h'
  · rw [← he,h']; constructor <;> nlinarith
  rw [← he,← h']
  rcases (show 1 ≤ i ∨ i ≤ -2 by omega) with h'|h' <;> constructor <;> nlinarith

lemma noHalfPrim {v : Point} (hv : v.Q=0) (hp : 0<v.N) (hns : ¬Balanced v) :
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
  by_contra h
  apply hns
  obtain ⟨i,j,he,hi,hj,hi',hj'⟩ := halfInteger hd h
  have he' : u.polar u=0 := by rw [diagonal,hu]; ring
  have hb (s : ℤ) : (u.comb u s 0).N=s^2*u.N := by rw [Point.norm_comb]; ring
  refine ⟨u.comb u i 0,u.comb u j 0,cone_comb hu hu he' _ _,cone_comb hu hu he' _ _,
    polarBasis hu hu he' _ _ _ _,?_,by rw [hb]; positivity,?_,by rw [hb]; positivity,?_⟩
  · cases v
    simp only [u,comb] at hx hy hz hw ht ⊢
    rw [← he] at hx hy hz hw ht
    congr 1 <;> linarith
  · rw [hb,hu']; linarith [mul_le_mul_of_nonneg_right hi' hn.le]
  · rw [hb,hu']; linarith [mul_le_mul_of_nonneg_right hj' hn.le]

end FourSquareRefinement.Spin
