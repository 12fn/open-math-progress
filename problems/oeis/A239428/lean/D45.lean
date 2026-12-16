import D44
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem small_rows (g : Gate A N Y v) (d K : ℕ) :
    ((rows A d).card:ℝ)*(base K*log Y)^4 ≤ (12*(N:ℝ))*log Y^4 := by
  have hu : base K ≤ 1 := by
    apply prod_le_one (fun _ h => (unit_pos (Nat.mem_primesLE.mp h).2).le)
    exact fun _ _ => sub_le_self _ (by positivity)
  have hh : (rows A d).card ≤ 12*N := by
    apply le_trans (card_le_card ((filter_subset ..).trans
      (g.small.trans (filter_subset ..))))
    rw [Nat.card_Ioc]
    omega
  have ht := base_pos K
  have hw := Real.log_natCast_nonneg Y
  exact mul_le_mul (by exact_mod_cast hh)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hw hu) _) (by positivity) (by positivity)

theorem sum_rows (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ d ∈ Icc 0 (5*N), (((rows A d).card:ℝ)*(base K*log Y)^4)^r) ≤
    136*N*(12*(N:ℝ))^r := by
  let f := fun d => (((rows A d).card:ℝ)*(base K*log Y)^4)^r
  have h₁ : ∑ d ∈ range (v+1), f d ≤ N*(12*(N:ℝ))^r := by
    calc
      _ ≤ ∑ _ ∈ range (v+1), ((12*(N:ℝ))*log Y^4)^r :=
        sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) (small_rows g d K) r
      _ = ((v:ℝ)+1)*log Y^(4*r)*(12*(N:ℝ))^r := by
        rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one,mul_pow (12*_),pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  have h₂ := sum_le_sum (s := Ioc v (5*N))
    (fun d hd => row_power g hk hy hn hv (mem_Ioc.mp hd).1 hr)
  rw [← mul_sum] at h₂
  have hu := h₂.trans (mul_le_mul_of_nonneg_left (burden_sum N v (by omega) hy) (by positivity))
  have he : Icc 0 (5*N) ⊆ range (v+1) ∪ Ioc v (5*N) := by
    intro x hx
    simp only [mem_union,mem_range,mem_Ioc,mem_Icc] at *
    omega
  have hd : Disjoint (range (v+1)) (Ioc v (5*N)) := by
    simp only [disjoint_left,mem_range,mem_Ioc]
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) he (by
    intro i _ _;unfold f;positivity))
  rw [sum_union hd]
  unfold f at *
  linarith only [h₁,hu]

theorem negligible (K r : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ((K:ℝ)+1)*log Y^(4*r) ≤ ↑(Y^200:ℕ) := by
  filter_upwards [(Short.log_power (4*r)).eventually (gt_mem_nhds
    (by positivity : (0:ℝ)<1/(K+1:ℝ))),eventually_gt_atTop 0] with Y hh hy
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<Y)
    (by positivity : (0:ℝ)<K+1)).mp hh
  apply le_trans _ (Nat.cast_le.mpr (Nat.le_self_pow (by decide : 200 ≠ 0) Y))
  linarith

end A239428.Moment
