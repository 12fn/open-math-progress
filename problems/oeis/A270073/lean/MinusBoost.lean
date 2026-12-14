import RootBase
namespace FourSquareRefinement.Boost

def aux (r s : ℤ) := 16*s^2+32*r*s-17*r^2

lemma minus {n : ℕ} {r s M L : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (he : M^2+6*L^2=aux r s) (hd : 12 ∣ M-(11*r-16*s))
    (hb : 0 ≤ 3*r^2-8*r*s+3*s^2) : Good n := by
  obtain ⟨k,hk⟩ := hd
  have hm : M=12*k+11*r-16*s := by linarith
  unfold aux at he
  have hl : L^2 ≤ (r+2*k)^2 := by
    rw [hm] at he
    nlinarith only [he,hb,sq_nonneg (7*(12*k+11*r-16*s)-(5*r-16*s))]
  rw [hm] at he
  apply Frame.ofFrame (p:=⟨r+2*k,2*s-r-k,2*r+2*k-3*s,k⟩) _ _ hl
  · simp only [Frame.F]; linear_combination -hn
  · simp only [Frame.C]
    apply mul_left_cancel₀ (by decide : (6:ℤ) ≠ 0)
    linear_combination he-12*hn

end FourSquareRefinement.Boost
