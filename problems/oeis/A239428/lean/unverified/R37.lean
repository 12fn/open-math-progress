import R36
namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order)
open Finset Filter
open Real (log)

def rank (k : ℕ) := order k + 1
def scale (k : ℕ) := 2^(k/(40*rank k))

theorem rank_pos (k : ℕ) : 0 < rank k := Nat.succ_pos _
theorem pow_rank (k : ℕ) : k ≤ 2^(rank k) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le

theorem rank_small :
    ∀ᶠ k : ℕ in atTop, 160*rank k^2 ≤ k := by
  have hx : ∀ u : ℕ, 20 ≤ u → 160*(u+1)^2 ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u h ih => rw [pow_succ 2];nlinarith
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 20),
    eventually_gt_atTop 0] with k hk hp
  exact (hx _ hk).trans (Nat.pow_log_le_self 2 hp.ne')

theorem lower_exponent {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    4*rank k ≤ k/(40*rank k) ∧ k ≤ 80*rank k*(k/(40*rank k)) := by
  let s := rank k
  have hs : 0 < s := rank_pos _
  have hh : 4*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    convert hk using 1
    unfold s
    ring
  refine ⟨hh,?_⟩
  have ht := Nat.lt_mul_div_succ k (by positivity : 0 < 40*s)
  have h₁ : 1 ≤ k/(40*s) := by omega
  change k ≤ 80*s*(k/(40*s))
  linarith only [ht,Nat.mul_le_mul_left s h₁]

theorem scale_window {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    (order N)^4 ≤ scale (order N) ∧ scale (order N) ≤ N ∧
      (scale (order N)^rank (order N))^40 ≤ 8*N := by
  let k := order N
  have hh := (lower_exponent hk).1
  have hs := rank_pos k
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  refine ⟨?_,?_,?_⟩
  · have h := Nat.pow_le_pow_left (pow_rank k) 4
    rw [← pow_mul,mul_comm] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_self k (40*rank k))).trans hn
  · have ha : k/(40*rank k)*rank k*40 ≤ k := by
      have := Nat.mul_div_le k (40*rank k)
      linarith only [this]
    unfold scale
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (show 2^k ≤ 8*N by omega)

theorem scale_logs {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    (k:ℝ) ≤ 160*rank k*log (scale k) ∧ 1+10*log (↑(k^4 : ℕ)) ≤ 41*rank k := by
  have hr := rank_pos k
  have h₀ : 1 ≤ k := by have := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k);omega
  have hs : (1:ℝ) ≤ rank k := by exact_mod_cast hr
  constructor
  · have ht : (k:ℝ) ≤ 80*rank k*↑(k/(40*rank k)) :=
      by exact_mod_cast (lower_exponent hk).2
    rw [scale,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [ht,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ rank k*↑(k/(40*rank k)) by positivity)]
  · have ht := Real.log_le_log (show (0:ℝ)<k by positivity)
      (show (k:ℝ) ≤ (2:ℝ)^rank k by exact_mod_cast pow_rank k)
    rw [Real.log_pow] at ht
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [ht,hs,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (rank k))]

theorem size_lower {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    2048*(order N)^4 *rank (order N) ≤ N := by
  let k := order N
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hh : 160*rank k^2 ≤ k := hk
  have hl : 0 < rank k := rank_pos _
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  calc
    _ ≤ 2048*(2^rank k)^4 * 2^rank k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _)) (show rank k ≤ 2^rank k from (Nat.lt_two_pow_self).le)
    _ = 2^(11+rank k*4+rank k) := by rw [pow_add,pow_add,pow_mul]; norm_num
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hn
end A239428.Translates
