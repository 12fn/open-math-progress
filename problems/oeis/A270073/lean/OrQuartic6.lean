import OrAnchor6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

def quartic (r x y : ℤ) := x^4+(4*r^2+1)*(r^2+1)*y^4

theorem quartic_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hc : IsCoprime (4*r^2+1) (N₀:ℤ)) {x y : ℤ} (hk : 0<quartic r x y)
    (hs : IsSquare (-(quartic r x y:ZMod N₀))) :
    (M:ℤ)^2≤4*(4*r^2+1)^2*quartic r x y := by
  rw [show 4*r^2+1=(2*r)^2+1^2 by ring] at hc ⊢
  exact anchor (a:=2*r) (b:=1) (c:=-(x^2)) (d:=0) (z:=-(y^2)) (w:=r*y^2)
    (t:=x*y) hm hn (by ring) (by ring) hk (by unfold quartic;ring) hc hs

theorem ten_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hc : IsCoprime 5 (N₀:ℤ)) {x y : ℤ} (hk : 0<x^4+10*y^4)
    (hs : IsSquare (-((x^4+10*y^4:ℤ):ZMod N₀))) :
    (M:ℤ)^2≤100*(x^4+10*y^4) := by
  have he : quartic 1 x y=x^4+10*y^4 := by unfold quartic;ring
  rw [← he] at hk hs ⊢
  exact quartic_bound hm hn (by norm_num;exact hc) hk hs

theorem ten_square (h : MinimalFailure N₀ M) (hp : N₀.Prime)
    (x y : ℤ) (hk : 100*(x^4+10*y^4)<(M:ℤ)^2) :
    IsSquare (((x^4+10*y^4:ℤ):ZMod N₀)) := by
  have : Fact N₀.Prime := ⟨hp⟩
  have hn := h.large
  have hc : IsCoprime (5:ℤ) (N₀:ℤ) := by
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0<5) (show 5<N₀ by omega))
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_eq_natAbs_gcd_natAbs];simpa using hc.symm.gcd_eq_one)
  by_contra hf
  have ht : 0<x^4+10*y^4 := by
    have hl : 0≤x^4+10*y^4 := by positivity
    exact lt_of_le_of_ne hl fun h₀ => hf (by rw [← h₀,Int.cast_zero];exact IsSquare.zero)
  have he : ¬IsSquare (-1:ZMod N₀) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    have := h.residual.prime_case hp;omega
  exact (not_le.mpr hk) (ten_bound h.least hp.pos hc ht ((Fractions.sqSign he _).resolve_left hf))
end FourSquareRefinement.Oriented
