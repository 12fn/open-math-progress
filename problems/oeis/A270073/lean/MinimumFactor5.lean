import MinimumGap5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

lemma inherit_allowed (ha : allowed a b M.natAbs) (hr : r ∣ 2*M) : allowed a b r.natAbs := by
  intro q hq hd h₁ h₂ h₃
  have hd' := hd.trans (Int.natAbs_dvd_natAbs.mpr hr)
  rw [Int.natAbs_mul] at hd'
  rcases hq.dvd_mul.mp hd' with hh|hh
  · have : q≤2 := Nat.le_of_dvd (by decide : 0<(2:ℤ).natAbs) hh
    have := hq.two_le
    omega
  exact ha q hq hh h₁ h₂ h₃

lemma extract (hs : Squarefree n) (hn : 0<n) (hM : M≠0) (he : a*i^2=4*M^2*n) :
    ∃ r : ℤ, r ∣ 2*M ∧ a=r^2*n := by
  have hi : i≠0 := by
    intro h
    have hh : 0<a*i^2 := by rw [he];positivity
    rw [h] at hh;norm_num at hh
  have hd : (i.natAbs:ℤ)^2*n ∣ (2*M*n)^2 := by
    rw [Int.natCast_natAbs,sq_abs]
    exact ⟨a,by linear_combination -(n:ℤ)*he⟩
  have hu := divideSquare hs (Int.natAbs_pos.mpr hi) hd
  rw [mul_dvd_mul_iff_right (by positivity : (n:ℤ)≠0),Int.natCast_natAbs,abs_dvd] at hu
  obtain ⟨r,hr⟩ := hu
  refine ⟨r,⟨i,hr.trans (mul_comm _ _)⟩,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hi)
  linear_combination he+(n:ℤ)*(2*M+i*r)*hr

theorem of_pure (hs : Squarefree n) (hn : 0<n) (h : Avoid.pureTest n) :
    ∃ f, test n f := by
  obtain ⟨f,M,x,y,hM,hm,hw,ha,he⟩ := h
  obtain ⟨i,hi⟩ := small_rep (x:=x) (y:=y) hm hw hM hn he
  have hp : M≠0 := fun h => hm (by simpa [h] using hM)
  obtain ⟨r,hr,hh⟩ := extract hs hn hp hi
  exact ⟨f,hm,hw,r,hr.trans (mul_dvd_mul_left _ hM),inherit_allowed ha hr,hh⟩

end FourSquareRefinement.Minimum
