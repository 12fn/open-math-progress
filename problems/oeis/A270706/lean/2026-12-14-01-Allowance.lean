import PoolWindow
namespace A270706.Average
open Finset Real Filter Smooth
noncomputable section
open scoped Classical

open Fine A270706.Fourier
def room (m : ℕ) := ⌈(500000*(1+log (m:ℝ)))^degree⌉₊

lemma room_mono : Monotone room := by
  intro a b h
  have hl : log (a:ℝ) ≤ log b := by
    by_cases h0 : a = 0
    · rw [h0,Nat.cast_zero,log_zero]
      rcases eq_or_ne b 0 with h'|h'
      · simp [h']
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    exact log_le_log (by positivity) (by exact_mod_cast h)
  have ha : 0 ≤ log (a:ℝ) := by
    by_cases h0 : a=0
    · simp [h0]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
  unfold room
  apply Nat.ceil_mono
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_right hl _) (by norm_num)) _

lemma degree_pos : 0 < degree := by decide

lemma room_lower {m : ℕ} (hm : 1 ≤ m) :
    500000*(1+log (m:ℝ)) ≤ (room m:ℝ) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact (le_self_pow₀ (by linarith : 1 ≤ 500000*(1+log (m:ℝ))) degree_pos.ne').trans
    (Nat.le_ceil _)

lemma room_grows : Tendsto room atTop atTop := by
  have ht : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (b:ℝ)),eventually_ge_atTop 1] with m h hm
  have hb := room_lower hm
  exact_mod_cast (show (b:ℝ) ≤ room m by linarith [Nat.cast_nonneg (α:=ℝ) b])

lemma log_bounded {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hle : k ≤ 12*m) :
    log (k:ℝ) ≤ 12*(1+log (m:ℝ)) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < k)
    (show (k:ℝ) ≤ 12*m by exact_mod_cast hle)
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

lemma penalty_room {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hle : k ≤ 12*m) :
    penalty k ≤ room m := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  unfold room penalty
  apply le_trans _ (Nat.le_ceil _)
  exact pow_le_pow_left₀ (by positivity) (by linarith [log_bounded hm hk hle]) _

lemma room_small (a : ℕ) : ∀ᶠ m : ℕ in atTop, (room m)^a ≤ m := by
  filter_upwards [eventually_ge_atTop 7,scaled_log 2000000 (degree*a)] with m hm hh
  have hl := log_large hm
  have h0 : 1 ≤ 500000*(1+log (m:ℝ)) := by linarith
  have h1 := one_le_pow₀ (n:=degree) h0
  have he : (room m:ℝ) ≤ (2000000*log (m:ℝ))^degree := by
    have hc : (room m:ℝ) < (500000*(1+log (m:ℝ)))^degree + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (2:ℝ) ≤ 2^degree := le_self_pow₀ (by norm_num) degree_pos.ne'
    have h3 : 2*(500000*(1+log (m:ℝ))) ≤ 2000000*log m := by linarith
    apply le_trans _ (pow_le_pow_left₀ (by linarith) h3 degree)
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ (500000*(1+log (m:ℝ)))^degree)]
  rw [pow_mul] at hh
  exact_mod_cast (pow_le_pow_left₀ (by positivity) he a).trans hh

end
end A270706.Average
