import LongRaw6
namespace FourSquareRefinement.LongSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}
set_option maxRecDepth 5000 in
section
variable [CharP F p]
variable {r : ℕ}
lemma moment (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 4*10^24≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^(2*r)) :
    (∑ x : F, win V x^(2*r))≤(10^25+(r:ℝ)^(2*r))*(V.card:ℝ)^r*V.card^(2*r) := by
  have hs : 2000000000000≤p.sqrt := Nat.le_sqrt.mpr hp
  have h₁ : p.sqrt^2≤p := by rw [sq];exact Nat.sqrt_le _
  have h₂ : p≤(p.sqrt+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  apply (raw hr0 hr hc hs h₁ h₂ ho V).trans
  have hh : p.sqrt≤V.card^r := by
    by_contra! h
    have he := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    rw [← pow_mul,mul_comm r 2] at he
    exact (Nat.not_lt.mpr (h₁.trans hv)) he
  have hu := mul_le_mul_of_nonneg_left (show (p.sqrt:ℝ)≤(V.card:ℝ)^r by exact_mod_cast hh)
    (show 0≤(V.card:ℝ)^(2*r) by positivity)
  have ht := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^(2*r) by exact_mod_cast hv)
    (show 0≤(r:ℝ)^(2*r)*V.card^r by positivity)
  linarith only [ht,hu]


lemma trick {t B k : ℝ} {n : ℕ} (hn : 0<n) (ht : 0≤t) (hB : 0≤B) (hk : 0≤k) :
    k*B^n*t≤B^n*B+k^n*t^n*B := by
  rcases le_total (k*t) B with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (show 0≤B^n by positivity),
      show 0≤k^n*t^n*B by positivity]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB h (n-1))
    (show 0≤k*t*B by positivity)
  rw [show B^(n-1)*(k*t*B)=k*B^n*t by
    conv_rhs => rw [← Nat.sub_add_cancel hn,pow_succ]
    ring,show (k*t)^(n-1)*(k*t*B)=(k*t)^n*B by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn],mul_pow] at hu
  exact hu.trans (le_add_of_nonneg_left (by positivity))

lemma mean {ι : Type*} (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 4*10^24≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^(2*r)) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+(10^25+(r:ℝ)^(2*r))*k^(2*r)*V.card^r)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    rw [zero_pow (by omega : 2*r≠0)] at hv
    norm_num at hp
    omega
  have ht : ∑ i∈S, win V (R i)^(2*r) ≤ (10^25+(r:ℝ)^(2*r))*(V.card:ℝ)^r*V.card^(2*r) := by
    apply le_trans _ (moment hr0 hr hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^(2*r)) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by rw [pow_mul];positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => trick (by omega : 0<2*r) (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^(2*r)=x^(2*r) := by rw [pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [← sum_mul,← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^(2*r) by positivity)
  linear_combination hu+k^(2*r)*(V.card:ℝ)*ht



end
end FourSquareRefinement.LongSum
