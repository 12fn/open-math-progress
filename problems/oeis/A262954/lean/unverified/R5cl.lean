import R5ck
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

open RootMoment (drift interval drift_split recips_upper worst Grid price price_pos rare)
variable {R : ℕ}

theorem log_middle : Real.log (176/150) ≤ 0.161 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (176/150)^4/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Nat.cast_ofNat] at he
  linarith only [Real.log_two_lt_d9,he]

theorem unheavy (hr : 0 < r) (hz : 100000*D ≤ Real.log r)
    (ha : drift (interval r 140 150) n ≤ 0.00001)
    (hb : drift (interval r 176 209) n ≤ 0.00001) : ¬Heavy n r := by
  have h₁ := recips_upper hr hz (a:=140) (b:=210) (u:=3/2) (by decide) (by decide) (by norm_num)
  have h₂ := recips_upper hr hz (a:=150) (b:=176) (u:=176/150) (by decide) (by decide)
    (by norm_num)
  have h₃ := recips_upper hr hz (a:=209) (b:=210) (u:=210/209) (by decide) (by decide)
    (by norm_num)
  intro hh
  change 0.29 < ∑ p ∈ interval r 140 210, rate n p at hh
  rw [Calibrated.rate_eq,drift_split hr (by decide : 140 ≤ 150) (by decide),
    drift_split hr (by decide : 150 ≤ 176) (by decide),
    drift_split hr (by decide : 176 ≤ 209) (by decide)] at hh
  linarith only [ha,hb,hh,h₁,h₂,h₃,log_three_half,log_middle,worst r 150 176 n,worst r 209 210 n,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 210/209)]

def bigSet (r a b : ℕ) := {n ∈ range (r^837) | 0.00001 < drift (interval r a b) n}

theorem big_bound (hr : 0 < r) (ha : 837 ≤ s) (hb : b*(2*k) ≤ s)
    (hc : s ≤ 485+a*k) : ((bigSet r a b).card:ℝ) ≤ price k*r^485 := by
  have hg : Grid (r^b) (r^s) (2*k) := by
    refine ⟨pow_pos hr _,?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hr hb
  have ht : bigSet r a b ⊆ range (r^s) :=
    (filter_subset ..).trans (range_mono (Nat.pow_le_pow_right hr ha))
  have hs : interval r a b ⊆ pool (r^a) (r^b) := Subset.refl _
  have he := rare hg (pow_pos hr a) hs ht (fun _ h => (mem_filter.mp h).2.le)
  push_cast at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)^a)^k)
  apply he.trans
  rw [mul_assoc,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r) hc) (RootMoment.price_pos _).le

end
end LastPair


end A262954
