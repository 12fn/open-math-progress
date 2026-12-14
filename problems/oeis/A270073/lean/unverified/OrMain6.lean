import OrLocal6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

variable {N₀ m : ℕ}

def Loc (N₀ : ℕ) (K : ℤ) :=
  ∀ p : ℕ, p.Prime → p ∣ N₀ → IsSquare (-(K:ZMod p))

theorem build (hn : 0<N₀) (hk : 0<f.K) (hs : Loc N₀ f.K) :
    ∃ a b c u v, Frame f N₀ f.K a b c u v := by
  induction N₀ using induction_on_primes with
  | zero => omega
  | one =>
    obtain ⟨u,v,hu,hv,hd⟩ := initialBasis f
    exact ⟨u.N,u.dot v,v.N,u,v,hu,hv,by simp,hd,hk,by simp,by simp,by simp⟩
  | prime_mul p m hp ih =>
    obtain ⟨a,b,c,u,v,h⟩ := ih (Nat.pos_of_mul_pos_left hn)
      (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
    rw [Nat.cast_mul]
    exact step h hp (hs p hp (dvd_mul_right _ _))

theorem vectors (hn : 0<N₀) (hk : 0<f.K) (hs : Loc N₀ f.K) :
    ∃ (a r : ℕ) (u v : Point), 0<a ∧ a≤r ∧ (r:ℤ)≤f.K ∧
      (a:ℤ)*r≤2*f.K ∧ 3*(a:ℤ)^2≤4*f.K ∧ f.Contains u ∧ f.Contains v ∧
      u.N=(N₀:ℤ)*a ∧ v.N=(N₀:ℤ)*r ∧ 0≤v.x*v.y ∧ Good (N₀*r) := by
  obtain ⟨_,_,_,_,_,g⟩ := build hn hk hs
  obtain ⟨a,b,c,u,v,h,hb,hr,hc⟩ := g.reduce
  obtain ⟨r,w,hw,hne,hxy,h₁,h₂,h₃⟩ := reduced_hit h hb hr hc
  have ha := h.first
  have ht : 3*a^2≤4*f.K := by
    nlinarith only [h.det,mul_nonneg ha.le (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤a+2*b by omega)]
  have hh : w.N=↑(N₀*r.toNat) := by rw [hne,Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  refine ⟨a.toNat,r.toNat,u,w,by omega,by omega,by omega,?_,?_,h.hu,hw,?_,?_,hxy,
    ofPoint (cone hw.choose_spec) hxy hh⟩
  all_goals simp only [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg (show 0≤r by omega)]
  all_goals first | assumption | exact h.nu

theorem bound (h : LeastMultiplier N₀ m) (hn : 0<N₀)
    (hk : 0<f.K) (hs : Loc N₀ f.K) : (m:ℤ)≤f.K := by
  obtain ⟨a,r,u,v,ha,hl,he,_,_,_,_,_,_,_,hg⟩ := vectors hn hk hs
  have := h.least r (ha.trans_le hl) hg
  omega
end FourSquareRefinement.Oriented
