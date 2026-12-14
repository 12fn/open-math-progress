import MomentBound5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

lemma power_trick {t B k : ℝ} (ht : 0≤t) (hB : 0≤B) (hk : 0≤k) :
    k*B^3*t≤B^4+k^4*t^4 := by
  rcases le_total (k*t) B with h|h
  · nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤B^3 by positivity),
      show 0≤k^4*t^4 by positivity]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h 3) (mul_nonneg hk ht)
  nlinarith only [hh,show 0≤B^4 by positivity]

variable [CharP F p]

lemma mean {ι : Type*} (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^2) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+204*k^4*p)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    norm_num at hv
    omega
  have ht : ∑ i∈S, win V (R i)^4 ≤ 204*(p:ℝ)*V.card^4 := by
    apply le_trans _ (fourth hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^4) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => power_trick (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^4=x^4 := by rw [show 4=2*2 by decide,pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^3 by positivity)
  linear_combination hu+k^4*ht

end FourSquareRefinement.Moment
