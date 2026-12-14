import BadCRT5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma large (a m b : ℤ) (hm : 0 < m) :
    ∃ c : ℤ, b<c ∧ m ∣ c-a := by
  let k := |b-a|+1
  have hk : 0<k := by unfold k;positivity
  refine ⟨a+m*k,?_,k,by ring⟩
  have : b-a<k := by unfold k;linarith [le_abs_self (b-a)]
  nlinarith

lemma round_sqrt {x y c m : ℤ} (a : ℤ) (hx : 0<x) (hy : 0<y) (hm : 0 < m)
    (hc : x*m≤c) :
    ∃ u : ℤ, m ∣ u-a ∧ 0≤u ∧ x*u^2≤y*c^2 ∧ y*c^2<x*(u+m)^2 := by
  let N := (x*y*c^2).toNat
  let r : ℤ := N.sqrt
  have hn : (N:ℤ)=x*y*c^2 := Int.toNat_of_nonneg (by positivity)
  have h₁ : r^2≤x*y*c^2 := by
    rw [← hn];unfold r;exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
  have h₂ : x*y*c^2<(r+1)^2 := by
    rw [← hn];unfold r;exact_mod_cast Nat.lt_succ_sqrt' N
  let k := (r-x*a)/(x*m)
  have ht : 0<x*m := by positivity
  have hrem : (r-x*a)%(x*m)+x*m*k=r-x*a := Int.emod_add_mul_ediv _ _
  have ha : x*(a+m*k)≤r := by
    linarith [Int.emod_nonneg (r-x*a) ht.ne']
  have hb : r+1≤x*((a+m*k)+m) := by
    linarith [Int.emod_lt_of_pos (r-x*a) ht]
  let u := a+m*k
  have hr : 0≤r := Int.natCast_nonneg _
  have h₃ : c^2≤x*y*c^2 := by
    nlinarith [mul_nonneg (show 0≤x*y-1 by nlinarith) (sq_nonneg c)]
  have hh : c≤r := by
    by_contra! he
    nlinarith [show r+1≤c by omega]
  have hu : 0≤u := by
    apply nonneg_of_mul_nonneg_right _ hx
    unfold u
    linarith
  refine ⟨u,⟨k,by unfold u;ring⟩,hu,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hx
    have ht' := (pow_le_pow_left₀ (mul_nonneg hx.le hu) ha 2).trans h₁
    unfold u at *
    linarith
  apply lt_of_mul_lt_mul_left _ hx.le
  have ht' := h₂.trans_le (pow_le_pow_left₀ (by omega) hb 2)
  unfold u
  linarith

end FourSquareRefinement.Avoid
