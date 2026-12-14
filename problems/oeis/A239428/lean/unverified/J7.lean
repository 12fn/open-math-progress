import J6
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

def level (k : ℕ) := (Nat.primeCounting (intervalCount k) : ℝ)
def pre (u : ℕ) := ∑ k ∈ range u, q k

theorem q_eq (x : ℕ) : q x = if (intervalCount x).Prime then 1 else 0 := by
  simp [q,Edge.Q]

theorem crossing (h : x ≤ y) : level y ≤ level x + (P y-P x) := by
  have hr : Ioc x y = range (y+1) \ range (x+1) := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_Ioc,Finset.mem_sdiff,Finset.mem_range]
    omega
  have he : P y-P x = ((good x y).card:ℝ) := by
    rw [P,P,← sum_sdiff_eq_sub (range_mono (Nat.succ_le_succ h)),← hr]
    simp only [q_eq,sum_boole,good]
  rw [he]
  unfold level
  exact_mod_cast levels h le_rfl

theorem pre_mono : Monotone pre := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun x _ _ => q_nonneg x)

theorem pre_eq (x : ℕ) : pre x = P (x-1) := by
  cases x with
  | zero => simp [P,pre,show q 0 = 0 by rw [q_eq,if_neg (by decide)]]
  | succ x => rfl

theorem level_grid (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, |level (k*r)*log r^2-(k*r:ℕ)| ≤ (r:ℝ) := by
  rcases eq_zero_or_pos k with h|h
  · subst k
    have he : level 0 = 0 := by simp [level,show intervalCount 0=0 by decide]
    simp [he]
  have ht := Short.level_rate h
  unfold Short.rate at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop 0] with r hr hp
  rw [Real.dist_eq] at hr
  have hp' : (0:ℝ)<r := by exact_mod_cast hp
  rw [div_sub' hp'.ne',abs_div,abs_of_pos hp',div_lt_iff₀ hp',one_mul] at hr
  unfold level
  push_cast
  simpa only [mul_comm (r:ℝ) (k:ℝ)] using hr.le

end
end A239428.Center
