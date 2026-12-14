import R4bj
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

theorem class_count (hd : d ⊆ ground n) (hp : p < modulus d) (H r : ℕ) :
    |(#{i ∈ range H | point n (r+3*i)%modulus d = p}:ℝ) - H/(modulus d:ℝ)| ≤ 1 := by
  have he := ground_ps hd
  obtain ⟨hj,hu⟩ := LowFreq.offset_spec (by decide : 1 < 3) Explicit.smooth_three
    (mod_rough he) hp n r
  simp only [hu,Nat.ModEq,Nat.mod_eq_of_lt hj]
  have h := filter_class (f:=blocked 0) (S:=∅) (a:=0) (m:=2) (H:=H) hj
  simp [survivors] at h
  rw [h]
  exact len_real (mod_val he)

def count (n H r D : ℕ) := #{i ∈ range H | point n (r+3*i)%D ∈ blocked n D}

theorem blocked_count (hd : d ⊆ ground n) (H r : ℕ) :
    |(count n H r (modulus d):ℝ) -
      (blocked n (modulus d)).card * ((H:ℝ)/modulus d)| ≤ (blocked n (modulus d)).card := by
  rw [count,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (p : ℕ) : ℝ := #{i ∈ range H | point n (r+3*i)%modulus d = p}
  have he : |∑ p ∈ blocked n (modulus d), (C p - H/(modulus d:ℝ))| ≤
      ∑ _p ∈ blocked n (modulus d), (1:ℝ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hp =>
      class_count hd (mem_range.mp (mem_filter.mp hp).1) H r)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he

theorem sample_count (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hd : d ⊆ ground n) :
    ∑ i ∈ range H, w (sample n r i) d = (count n H r (modulus d):ℝ) := by
  have he (i : ℕ) (hi : i ∈ range H) : point n (r+3*i)%modulus d ∈ blocked n (modulus d)
      ↔ modulus d ∣ Sift.residual n (r+3*i) :=
    block_iff (mod_val (ground_ps hd)) (phase_spec (Explicit.fits hn)
      (by have := mem_range.mp hi; omega : r+3*i < 6*H)).1
  rw [count,← sum_boole]
  refine sum_congr rfl fun i hi => ?_
  simp only [sample,seen_value hd,he i hi]

def err (n H r : ℕ) (d : Finset ℕ) :=
  H*w (rate n) d - ∑ i ∈ range H, w (sample n r i) d

theorem err_bound (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hd : d ⊆ ground n) :
    |err n H r d| ≤ w (roots n 3) d := by
  have hm : (0:ℝ) < modulus d := by exact_mod_cast mod_val (ground_ps hd)
  have he := blocked_count hd H r
  rw [Explicit.root_prod n hd,← rate_num hd] at he
  rw [err,sample_count hn hr hd,abs_sub_comm,← rate_num hd,
    show (H:ℝ)*w (rate n) d = w (rate n) d*modulus d*(H/(modulus d:ℝ)) by field_simp]
  exact he


def summand (n H r J : ℕ) (d : Finset ℕ) :=
  weight n J d.card (bin n J d.card d) * err n H r d

theorem gap_core (n H r J : ℕ) :
    ∑ d ∈ middle n J, summand n H r J d =
      H*core n J (rate n) - ∑ i ∈ range H, core n J (sample n r i) := by
  rw [core,show (∑ i ∈ range H, core n J (sample n r i)) =
    ∑ d ∈ middle n J, ∑ i ∈ range H, signed (sample n r i) d * price n J d
    from sum_comm,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  simp only [summand,weight,err,signed,price,← sum_mul,← mul_sum]
  ring

theorem gap_lower (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hs : Explicit.safe n r) (hc : Explicit.clear n H r) (hj : Odd J)
    (hj' : 216*bits n^3 ≤ 2^J) :
    7*(H:ℝ)/64 ≤ ∑ d ∈ middle n J, summand n H r J d := by
  rw [gap_core]
  have h₁ := mul_le_mul_of_nonneg_left (core_mean hp hj') (Nat.cast_nonneg (α:=ℝ) H)
  have h₂ : ∑ i ∈ range H, core n J (sample n r i) ≤ 0 := sum_nonpos fun i hi =>
    (core_seen n J _).trans (missed hn hr hs hc (mem_range.mp hi) hj)
  linarith only [h₁,h₂]

theorem weight_abs (n J k b : ℕ) : |weight n J k b| = cap n J b := by
  rw [weight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (cap_bounds ..).1]

theorem short_cost {V : Finset (Finset ℕ)} (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hv : V ⊆ level n X) (J : ℕ) :
    ∑ d ∈ V, summand n H r J d ≤ bits n * (X:ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (level_num n X) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hv (fun d hd _ =>
    mul_nonneg (Nat.cast_nonneg _) (Uniform.num_nn (roots_ok n 3 _) (level_mem.mp hd).1)))
  refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
  rw [summand,abs_mul,weight_abs]
  exact mul_le_mul (cap_bounds ..).2 (err_bound hn hr (level_mem.mp (hv hd)).1)
    (abs_nonneg _) (Nat.cast_nonneg _)

end
end Moments


end A262954
