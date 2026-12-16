import Scale
namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def tiny : ℝ := 1/((2:ℝ)^depth*500000)

lemma tiny_pos : 0 < tiny := by unfold tiny;positivity

lemma discr_size {n r : ℕ} (hr : 12000 ≤ r) (hn : n < r^2020) :
    discr n ≤ r^4041 := by
  have hm := Nat.le_self_pow (by decide : 2020 ≠ 0) r
  have ha : 8*n+1 ≤ 9*r^2020 := by omega
  have hb : 64*(8*n+1)+27 ≤ 603*r^2020 := by omega
  unfold discr
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb).trans
  rw [show 2*(9*r^2020)*(603*r^2020) = 10854*(r^2020*r^2020) by ring,
    ←pow_add,show 2020+2020=4040 by decide,pow_succ' r 4040]
  exact Nat.mul_le_mul_right _ (by omega)

lemma tiny_est (T : ℕ) :
    ((magnify (T^100):ℝ)^5000)^tiny = T := by
  rw [magnify,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul,←Real.rpow_natCast_mul (by positivity),
    show ((100*(2^depth*5000):ℕ):ℝ)*tiny = 1 by unfold tiny;push_cast;field_simp;ring,
    Real.rpow_one]

lemma thin_est {T n : ℕ} (ht : 12000 ≤ T) (hn : n < magnify (T^100)^2020) :
    ((discr n:ℝ)^tiny)*((magnify (T^100)^400:ℕ):ℝ)^tiny ≤ T := by
  have hr : 12000 ≤ magnify (T^100) :=
    ht.trans ((Nat.le_self_pow (by decide) _).trans (magnify_ge _))
  have hr' : (1:ℝ) ≤ magnify (T^100) := by
    exact_mod_cast (show 1 ≤ magnify (T^100) by omega)
  rw [←Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_pow]
  apply le_trans _ (tiny_est T).le
  apply Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _ tiny_pos.le
  apply (mul_le_mul_of_nonneg_right (show (discr n:ℝ) ≤ (magnify (T^100):ℝ)^4041 by
    exact_mod_cast discr_size hr hn) (pow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ (magnify (T^100):ℝ)^400)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ hr' (by decide)

lemma tiny_B (T : ℕ) : (((T^100)^400:ℕ):ℝ)^(1/4000:ℝ) = (T:ℝ)^10 := by
  rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←Real.rpow_natCast_mul (by positivity),
    show ((100*400:ℕ):ℝ)*(1/4000:ℝ) = ↑(10:ℕ) by norm_num, Real.rpow_natCast]

lemma lower_penalty :
    ∀ᶠ T : ℕ in atTop, penalty ((T^100)^400) ≤ T := by
  filter_upwards [scaled_log (38403*400*100) degree] with T h
  rw [penalty,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,←mul_assoc,←mul_assoc]
  exact h

lemma thin_uniform :
    ∀ᶠ T : ℕ in atTop, ∀ n < magnify (T^100)^2020,
      ∀ v ⊆ Icc ((T^100)^400) (magnify (T^100)^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty ((T^100)^400)) := by
  obtain ⟨A,hA,ha⟩ := thin_bound tiny_pos
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lower_penalty,ht.eventually (eventually_ge_atTop (8*A)),
    eventually_ge_atTop 12000] with T hp hT ht'
  have ht0 : 0 < T := by omega
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast ht0
  have hb : 2 ≤ (T^100)^400 :=
    le_trans (by omega : 2 ≤ T) ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_self_pow (by decide) _))
  have hpos := penalty_pos hb
  intro n hn v hv hh
  have hr : 0 < magnify (T^100) := (pow_pos ht0 _).trans_le (magnify_ge _)
  have h := ha n ((T^100)^400) _ (by omega) (pow_pos hr 400) v hv hh
  rw [tiny_B,mul_assoc A] at h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ)^10)
  rw [mul_right_comm,one_mul]
  apply (mul_le_mul (h.trans (mul_le_mul_of_nonneg_left (thin_est ht' hn) hA.le))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)) (by positivity)
    (by positivity)).trans
  rw [show A*T*(8*T) = 8*A*(T:ℝ)^2 by ring]
  apply (mul_le_mul_of_nonneg_right hT (sq_nonneg _)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ ht1 (by decide)
end
end A270706.Fine
