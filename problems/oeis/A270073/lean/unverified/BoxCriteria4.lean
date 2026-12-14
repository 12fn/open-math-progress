import BoxMove4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

lemma cover_of (hp : 0<p) (hv : ∀ x y : ℤ, 0<len x y → (x:ZMod p)=v*y →
    3*(p:ℤ)^2≤len x y*R) : covers v (R.sqrt+1) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hh : 0<(p:ℤ) := by omega
  obtain ⟨x,y,a,b,hd,hx,ha,hl,ho,hj,hu⟩ :=
    basis p hp v p 0 v.val 1 (by unfold len;positivity) (by ring) (by simp) (by simp)
  have s : Data p (len x y) (len a b) (dot x y a b) :=
    ⟨hh,hl,ho,hj,hu,by rw [gram,hd]⟩
  have hr : len a b≤R := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [s.upper,s.norm,hj,hu,hv x y hl hx,
      mul_nonneg (sub_nonneg.mpr hu) (show 0≤len x y+2*dot x y a b by omega),sq_nonneg (p:ℤ)]
  have hr := hr.trans (show (R:ℤ)≤((↑(R.sqrt+1)):ℤ)^2 by exact_mod_cast (Nat.lt_succ_sqrt' R).le)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hd|hd
  · exact move hp hd hx ha (ho.trans hr) hr
  exact move hp (x:=-x) (y:=-y) (a:=a) (b:=b)
    (by linear_combination -hd) (by push_cast;rw [hx,mul_neg])
    ha (by simpa [len] using ho.trans hr) hr

lemma roots_cover (hp : 0<p) (hv : v^2= -1) : covers v ((3*p).sqrt+1) := by
  apply cover_of hp
  intro x y h he
  have hd : (p:ℤ) ∣ x^2+y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he,mul_pow,hv];ring
  unfold len at *
  have hh : 0<x^2+y^2 := by nlinarith
  have ht := Int.le_of_dvd hh hd
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg p),
    mul_nonneg (Int.natCast_nonneg p) (sq_nonneg y)]


end FourSquareRefinement.Boxes
