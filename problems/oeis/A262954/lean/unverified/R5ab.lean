import R5aa
open OMA.S_oeis_a262954
namespace A262954
namespace RootMoment
open Finset Sift SplitSieve
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P₀ Q U L d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}
variable {R j₁ j₂ : ℕ}
set_option exponentiation.threshold 2048

def cap (j : ℕ) := max 837 ((j+1)*(2*order j))

theorem cap_low (j : ℕ) : 837 ≤ cap j := le_max_left ..

theorem cap_high (hj : j ∈ useful) : cap j ≤ 495 + j*order j := by
  have := useful_spec.mp hj
  unfold cap order
  split_ifs <;> omega

theorem cap_grid (hr : 0 < r) (j : ℕ) :
    Grid (r^(j+1)) (r^cap j) (2*order j) := by
  refine ⟨pow_pos hr _,?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hr (le_max_right ..)

def spikes (r j : ℕ) :=
  (range (r^837)).filter fun n => 0.00001 < drift (slice r j) n

theorem spikes_small (hr : 0 < r) (hj : j ∈ useful) :
    ((spikes r j).card:ℝ) ≤ price (order j)*r^495 := by
  have ht : spikes r j ⊆ range (r^cap j) :=
    (filter_subset ..).trans (range_mono (Nat.pow_le_pow_right hr (cap_low j)))
  have hh : slice r j ⊆ pool (r^j) (r^(j+1)) := Subset.refl _
  have he := rare (cap_grid hr j) (pow_pos hr j) hh ht
    (fun _ h => (mem_filter.mp h).2.le)
  push_cast at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)^j)^order j)
  apply he.trans
  rw [mul_assoc,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hr :
    (1:ℝ) ≤ r) (cap_high hj)) (price_pos _).le

def steep (n r : ℕ) := 0.99 < ∑ p ∈ pool (Linear.step r) (Nat.sqrt (8*n+1)), rate n p

def shell (r : ℕ) := (range (Linear.base (r+1))).filter fun n => steep n r

theorem shell_high (hr : 2^843 ≤ r) (hn : n < Linear.base (r+1)) : 8*n+1 ≤ r^837 := by
  have he := Linear.base_upper hr hn
  rw [Linear.step,Linear.limit,← pow_add] at he
  exact he

theorem shell_sub (hr : 2^843 ≤ r) (hn : n < Linear.base (r+1)) :
    pool (Linear.step r) (Nat.sqrt (8*n+1)) ⊆ interval r 100 420 := by
  have h : 0 < r := lt_of_lt_of_le (by positivity) hr
  have he : Nat.sqrt (8*n+1) ≤ r^420 := by
    have ht : 8*n+1 ≤ (r^420)^2 := by
      rw [← pow_mul]
      exact (shell_high hr hn).trans (Nat.pow_le_pow_right h (by decide))
    exact (Nat.sqrt_le_sqrt ht).trans_eq (by rw [sq,Nat.sqrt_eq])
  exact Linear.pool_sub he

set_option maxRecDepth 4000 in
theorem shell_picks (hr : 2^843 ≤ r) (hz : 100000*D ≤ Real.log r) :
    shell r ⊆ useful.biUnion (spikes r) := by
  intro n hn
  rw [shell,mem_filter] at hn
  obtain ⟨hn,he⟩ := hn
  have ht := mem_range.mp hn
  have h : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hu : n < r^837 := by have := shell_high hr ht; omega
  rw [mem_biUnion]
  by_contra! hh
  have hs (j : ℕ) (hj : j ∈ useful) : drift (slice r j) n ≤ 0.00001 :=
    le_of_not_gt fun ha => hh j hj (mem_filter.mpr ⟨mem_range.mpr hu,ha⟩)
  exact he.not_ge ((sum_le_sum_of_subset_of_nonneg (shell_sub hr ht)
    (fun _ _ _ => Moments.rate_pos ..)).trans (rate_tame h hz hs))

def cost := ∑ j ∈ useful, price (order j)

theorem cost_nn : 0 ≤ cost := sum_nonneg fun _ _ => (price_pos _).le

theorem shell_bound (hr : 2^843 ≤ r) (hz : 100000*D ≤ Real.log r) :
    ((shell r).card:ℝ) ≤ cost*r^495 := by
  have ht := (card_le_card (shell_picks hr hz)).trans card_biUnion_le
  have he : ((shell r).card:ℝ) ≤ ∑ j ∈ useful, ((spikes r j).card:ℝ) := by exact_mod_cast ht
  rw [cost,sum_mul]
  exact he.trans (sum_le_sum fun j hj => spikes_small (lt_of_lt_of_le (by positivity) hr) hj)

end
end RootMoment



end A262954
