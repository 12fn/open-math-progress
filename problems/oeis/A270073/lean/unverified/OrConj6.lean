import OrPair6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma pair_bound {m : ℤ} (hm : 0< m) (hk : 0<K) (hu : 0<A)
    (ha : 0<a) (hb : 0<b)
    (hs : 3*a^2≤4*K) (ht : 3*b^2≤4*K)
    (hl : a*m≤2*K) (hr : b*m≤2*K)
    (he : m≤a ∨ m≤b ∨ K≤A^2*a*b) : m^2≤4*A^2*K := by
  have hi := mul_le_mul_of_nonneg_right (show 1≤A^2 from sq_pos_of_ne_zero hu.ne') hk.le
  rcases he with h|h|h
  · nlinarith
  · nlinarith
  have h₁ := mul_le_mul hl hr (mul_pos hb hm).le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg A)
  apply le_of_mul_le_mul_left _ hk
  linear_combination h₂ + mul_le_mul_of_nonneg_right h (sq_nonneg m)

theorem paired_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀) (hu : f.Contains u)
    (hv : f.Contains v) (hk : 0<K) (hd : u.N*v.N-(u.dot v)^2=K)
    (hc : IsCoprime u.N (N₀:ℤ)) (hs : IsSquare (-(K:ZMod N₀)))
    (h₁ : 0≤u.x*u.y) (h₂ : 0≤(axis u v).x*(axis u v).y) :
    (M:ℤ)^2≤4*u.N^2*K := by
  obtain ⟨s,hs⟩ := hs
  rw [← sq] at hs
  obtain ⟨i,j,a,h⟩ := choose_root hm hn hu hv hk hd hc hs.symm
  obtain ⟨x,y,b,g⟩ := choose_root hm hn hu hv hk hd hc (show (-s)^2=_ by rw [neg_sq,← hs])
  have hp := pos_of_mul_pos_left (show 0< u.N*v.N by
    nlinarith [sq_nonneg (u.dot v)]) (Collision.norm_nonneg v)
  exact pair_bound (by exact_mod_cast hm.positive) hk hp h.pos g.pos h.small g.small h.bound
    g.bound (opposite hn hk hd hp h₁ h₂ h g)
end FourSquareRefinement.Oriented
