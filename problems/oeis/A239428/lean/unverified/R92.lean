import Bundle2
namespace A239428.Valley
open A239428.Grid A239428.Translates
open Triple (order order_tends)
open Filter Finset

theorem square_exp {r : ℕ} (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2]
    nlinarith

theorem power_saving (p : ℕ) : ∀ᶠ k : ℕ in atTop, 2*len k*k^(p+2) ≤ saving k := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*(p+4))),
    eventually_gt_atTop 0] with k hk hk'
  let r := order k / 4
  have hr : 16*(p+4) ≤ r := by unfold r;omega
  have ht : rank k ≤ 8*r := by unfold rank r;omega
  have hu : 2*(rank k*(p+4)) ≤ root k := by
    apply le_trans _ (square_exp (by omega : 4 ≤ r))
    linarith only [Nat.mul_le_mul_right (p+4) ht,Nat.mul_le_mul_left r hr]
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (sizes hk').1
  have hp : 2 ≤ 2^rank k := le_self_pow₀ (by decide) (rank_pos k).ne'
  calc
    _ ≤ 2^rank k * 2^rank k * (2^rank k)^(p+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp (hv.trans (pow_rank k)))
        (Nat.pow_le_pow_left (pow_rank k) _)
    _ = 2^(rank k*(p+4)) := by rw [← pow_mul,← pow_add,← pow_add];ring_nf
    _ ≤ saving k := Nat.pow_le_pow_right (by decide) (by omega : rank k*(p+4) ≤ root k/2)

theorem fast_decay {A : ℝ} (ha : 0 < A) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, (irregular A (2^k)).card * k^(p+2) ≤ 2^k := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (rare ha),power_saving p] with k hk hp
  rw [show order (2^k) = k from Nat.log_pow (by decide) k] at hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*len k by have := len_pos k;positivity)
  linarith only [hk,Nat.mul_le_mul_left (irregular A (2^k)).card hp]
end A239428.Valley
