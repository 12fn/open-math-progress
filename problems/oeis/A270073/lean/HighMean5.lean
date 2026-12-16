import HighBound5
namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

lemma power_trick {t B k : ℝ} (ht : 0≤t) (hB : 0≤B) (hk : 0≤k) :
    k*B^63*t≤B^64+k^64*t^64 := by
  rcases le_total (k*t) B with h|h
  · nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤B^63 by positivity),
      show 0≤k^64*t^64 by positivity]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h 63) (mul_nonneg hk ht)
  nlinarith only [hh,show 0≤B^64 by positivity]

variable [CharP F p]

lemma mean {ι : Type*} (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^32) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+(10000+32^64)*k^64*p)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    norm_num at hv
    omega
  have ht : ∑ i∈S, win V (R i)^64 ≤ (10000+32^64)*(p:ℝ)*V.card^64 := by
    apply le_trans _ (moment hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^64) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => power_trick (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^64=x^64 := by rw [show 64=2*32 by decide,pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^63 by positivity)
  linear_combination hu+k^64*ht


end FourSquareRefinement.High
