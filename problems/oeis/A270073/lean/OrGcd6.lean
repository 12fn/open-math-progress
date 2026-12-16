import OrReach6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia
variable {A B C d e h m : ℤ}

variable {N₀ M : ℕ}
lemma least_primitive (hm : LeastMultiplier N₀ M) (hs : Squarefree N₀)
    (hc : N₀.Coprime M) (hw : w.Q=0) (hx : 0≤w.x*w.y) (he : w.N=(N₀:ℤ)*M) :
    ∀ i j, u.comb v i j=w → IsCoprime i j := by
  rintro i j rfl
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hn
  have hq'' : (q:ℤ) ∣ Int.gcd i j := by exact_mod_cast hq'
  obtain ⟨s,rfl⟩ := dvd_trans hq'' (Int.gcd_dvd_left i j)
  obtain ⟨t,rfl⟩ := dvd_trans hq'' (Int.gcd_dvd_right (q*s) j)
  let z := u.comb v s t
  have hp : 0<(q:ℤ) := by exact_mod_cast hq.pos
  apply FourSquareRefinement.primitive hm hs hc hq z.x z.y z.z z.w (u.comb v (q*s) (q*t)).t
  · rw [Nat.cast_mul,← he]
    simp only [z,comb,N]
    ring
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hp 2)
    simp only [z,comb] at hx ⊢
    linear_combination hx
  simp only [z,Q,comb] at hw ⊢
  linear_combination hw

def Score (N₀ M : ℕ) :=
  ∃ f : Spin, Tight (N₀*M) f ∧ ∀ u v, f.Fixed u v →
    ∃ d e h, Class N₀ u.N (u.dot v) v.N d e h ∧ value N₀ u v d e h=M

lemma Score.good (h : Score N₀ M) : Good (N₀*M) := by
  obtain ⟨f,hf,ht⟩ := h
  obtain ⟨u,v,hv⟩ := fixedExists (Kpos hf.pos)
  obtain ⟨d,e,h,hs,he⟩ := ht u v hv
  have hh := (value_good (Kpos hf.pos) hv hs).2
  simpa only [he,Int.toNat_natCast] using hh
end FourSquareRefinement.Oriented
