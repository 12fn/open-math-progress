import RationalRaw6
namespace FourSquareRefinement.RationalSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}
set_option maxRecDepth 5000 in
section
variable [CharP F p]
lemma moment (hc : Fintype.card F=p) (hp : 6400≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^64) :
    (∑ x : F, win V x^64)≤(10000+32^64)*(V.card:ℝ)^32*V.card^64 := by
  have hs : 80≤p.sqrt := Nat.le_sqrt.mpr hp
  have h₁ : p.sqrt^2≤p := by rw [sq];exact Nat.sqrt_le _
  have h₂ : p≤(p.sqrt+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  apply (raw hc hs h₁ h₂ ho V).trans
  have hh : p.sqrt≤V.card^32 := by
    by_contra! h
    have he := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at he
    exact (Nat.not_lt.mpr (h₁.trans hv)) he
  have hu := mul_le_mul_of_nonneg_left (show (p.sqrt:ℝ)≤(V.card:ℝ)^32 by exact_mod_cast hh)
    (show 0≤(V.card:ℝ)^64 by positivity)
  have ht := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^64 by exact_mod_cast hv)
    (show 0≤(32:ℝ)^64*V.card^32 by positivity)
  linarith only [ht,hu]


lemma mean {ι : Type*} (hc : Fintype.card F=p) (hp : 6400≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^64) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+(10000+32^64)*k^64*V.card^32)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    norm_num at hv
    omega
  have ht : ∑ i∈S, win V (R i)^64 ≤ (10000+32^64)*(V.card:ℝ)^32*V.card^64 := by
    apply le_trans _ (moment hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^64) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => High.power_trick (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^64=x^64 := by rw [show 64=2*32 by decide,pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^63 by positivity)
  linear_combination hu+k^64*ht



end
end FourSquareRefinement.RationalSum
