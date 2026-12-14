import DivAll5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma fits_allowed (hf : pivot f≠0) (hs : 0≤x*y) (he : cost f x y=4*pivot f^2*n)
    (h : allowed (A f) (C f) (pivot f).natAbs) : Fits n f x y := by
  refine fits_left hf hs ?_ he
  have h' : allowed (A f) (C f) (2*pivot f).natAbs := by
    intro q hq hd ha hb
    rw [Int.natAbs_mul] at hd
    rcases hq.dvd_mul.mp hd with hh|hh
    · have : q≤2 := Nat.le_of_dvd (by decide : (0:ℕ)<2) hh
      have := hq.two_le
      omega
    exact h q hq hh ha hb
  have h₂ : (2:ℤ)*pivot f≠0 := by positivity
  have hc := component (Int.natAbs_pos.mpr h₂) h' (x:=2*left f x y) (y:=right f x y)
  simp only [Int.natCast_natAbs,abs_dvd,sq_abs] at hc
  rw [← mul_dvd_mul_iff_left (show (2:ℤ)≠0 by decide)]
  obtain ⟨ha,hb⟩ := divisibility he
  apply hc
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ ha
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ hb
  unfold cost at he
  exact ⟨(n:ℤ)-(x^2+y^2),by linear_combination he⟩

theorem sector (hf : pivot f≠0) (hs : 0≤x*y)
    (h : allowed (A f) (C f) (pivot f).natAbs)
    (L : ℤ) (hl : L^2+f.K*y^2=A f*n) (hx : A f*x+B f*y=2*pivot f*L) :
    Good n :=
  (fits_allowed hf hs ((solution hf).mpr ⟨L,hl,hx⟩) h).good

end FourSquareRefinement.Sector
