import WideCRT5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma sign_of_wide {x y : ℤ} (hw : n*|pivot f|<f.c^2)
    (he : cost f x y=4*pivot f^2*n) : 0≤x*y := by
  by_contra! hxy
  have hl : f.c^2≤|Sector.left f x y| := by
    unfold Sector.left
    rcases mul_neg_iff.mp hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · apply le_trans _ (neg_le_abs _)
      nlinarith [mul_nonneg (sq_nonneg f.c) (show 0≤ -y-1 by omega),
        mul_nonneg (sq_nonneg f.a) hx.le]
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg (sq_nonneg f.c) (show 0≤y-1 by omega),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg f.a) hx.le]
  have ht := pow_lt_pow_left₀ (hw.trans_le hl) (by positivity) (by decide : 2≠0)
  rw [mul_pow,sq_abs,sq_abs] at ht
  have hnn : (n:ℤ)≤(n:ℤ)^2 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    nlinarith [show (1:ℤ)≤n by omega]
  unfold cost at he
  nlinarith [mul_le_mul_of_nonneg_right hnn (sq_nonneg (pivot f)),
    mul_nonneg (sq_nonneg (pivot f)) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg (Sector.right f x y)]

def ready (n : ℕ) (f : Spin) :=
  pivot f≠0 ∧ n*|pivot f|<f.c^2 ∧ allowed (A f) (C f) (pivot f).natAbs

theorem ready.good {x y : ℤ} (h : ready n f)
    (he : A f*x^2+2*B f*x*y+C f*y^2=4*pivot f^2*n) : Good n := by
  rw [← form] at he
  exact (fits_allowed h.1 (sign_of_wide h.2.1 he) he h.2.2).good

theorem iff_ready (hn : n%8=7) (hd : ∀ q : ℕ, q.Prime → q%4=1 → ¬ q ∣ n) :
    Good n ↔ ∃ (f : Spin) (x y : ℤ), ready n f ∧
      A f*x^2+2*B f*x*y+C f*y^2=4*pivot f^2*n := by
  constructor
  · intro hg
    obtain ⟨v,hq,hx,he⟩ := pointOfGood hg
    have hn' : v.N%8=7 := by omega
    obtain ⟨f,hf,hw,ha⟩ := wide_allowed hn' hq hx (clean_of he hd) n (by omega)
    have hm := no_aligned hn' hf
    exact ⟨f,v.x,v.y,⟨hm,hw,ha⟩,(form _ _ _).symm.trans (fits_of hf hm hx he).value⟩
  rintro ⟨f,x,y,h,he⟩
  exact h.good he

end FourSquareRefinement.Avoid
