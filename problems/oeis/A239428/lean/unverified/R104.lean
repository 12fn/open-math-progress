import R103
namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem jump {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hp : 12288*((order n:ℝ)+1)^4*c^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left (grow ha hc fun i hi => h i (by omega)) (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*c^(order n+1) := by ring
    _ ≤ _ := hp

theorem factor {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ J : ℕ in atTop, 12288*(J:ℝ)^4*c^J ≤ 4^J := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 ((one_lt_div hc).mpr hc')
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12288))] with J hJ
  rw [div_pow, div_div_eq_mul_div] at hJ
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 4^J)).mp hJ
  linarith

theorem eventual_jump {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor hc hc')] with n hn hp
  intro ha
  apply jump hn ha hc
  simpa using hp

end A239428.Scale
