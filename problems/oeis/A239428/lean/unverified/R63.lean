import R62
namespace A239428.Grid
open Translates (rank pow_rank)
open Triple (order order_tends)
open Filter

def root (k : ℕ) := 2^(order k / 4)
def side (k : ℕ) := (root k)^3
def saving (k : ℕ) := 2^(root k/2)

theorem root_pos (k : ℕ) : 0 < root k := by unfold root; positivity

theorem root_tends : Tendsto root atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (4*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 4 by omega))

theorem root_low {k : ℕ} (hk : 0 < k) : root k^4 ≤ k := by
  unfold root
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show order k/4*4 ≤ order k by omega)).trans
    (Nat.pow_log_le_self 2 hk.ne')

theorem root_high (k : ℕ) : k ≤ 16 * root k ^ 4 := by
  unfold root
  rw [← pow_mul,show 16 = 2^4 by rfl,← pow_add]
  refine (pow_rank k).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold rank
  omega

theorem capacity {N : ℕ} (hn : 0 < N) (hk : 0 < order N) (hr : 8 ≤ root (order N)) :
    side (order N) * (6*saving (order N))^(side (order N)) ≤ N := by
  let k := order N
  let u := root k
  let h := side k
  have hu : 8 ≤ u := hr
  calc
    _ ≤ 2^h * (2^3 * 2^(u/2))^h := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) _)
    _ = 2^((4+u/2)*h) := by rw [← pow_add,← pow_mul,← pow_add];ring_nf
    _ ≤ 2^k := by
      apply Nat.pow_le_pow_right (by decide)
      have he : u*h=u^4 := by change u*u^3=u^4;ring
      exact (Nat.mul_le_mul_right h (show 4+u/2 ≤ u by omega)).trans (he.le.trans (root_low hk))
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'

theorem room {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 320*A*(k:ℝ)^2 ≤ (side k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp root_tends).eventually
    (eventually_ge_atTop (81920*A))] with k hk
  change 81920*A ≤ (root k:ℝ) at hk
  have hu : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  rw [side,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) ha.le,
    mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ (root k:ℝ)^8 by positivity)]
end A239428.Grid
