import LocalBase
open OMA.S_oeis_a239430
namespace A239430.Local
noncomputable section
open Filter Real Finset

lemma F_upper (n : ℕ) : intervalCount n ≤ n := by
  have h := (lipschitz (Nat.zero_le n)).1
  have h0 : intervalCount 0 = 0 := by decide
  omega

lemma F_grows : Tendsto intervalCount atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [F_bounds, log_small (r := 1) (ε := 0.5/(b+1:ℝ)) (by norm_num)
    (by positivity), eventually_ge_atTop 2] with n h hl hn
  by_contra! hc
  rw [Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have h0 : (0:ℝ) < n := by positivity
  have h1 : (intervalCount n:ℝ) < b+1 := by
    exact_mod_cast (show intervalCount n < b+1 by omega)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  nlinarith [mul_le_mul_of_nonneg_right h1.le h2]

lemma K_lower : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((primesTo (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ ((primesTo z).card : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast many_primes z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((primesTo z).card : ℝ) * (Real.log n)^2
  nlinarith


lemma root_gap (n y : ℕ) (hy : y ≤ 2*n) (hn : 1 ≤ n) :
    (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * (↑((intervalCount y).sqrt - (intervalCount n).sqrt : ℕ) + 1) := by
  let u := (intervalCount y).sqrt
  let v := (intervalCount n).sqrt
  have hu : (u:ℝ)^2 ≤ 2 * n := by
    exact_mod_cast (show u^2 ≤ 2*n by
      rw [pow_two]; exact (Nat.sqrt_le _).trans ((F_upper y).trans hy))
  have hv : (v:ℝ)^2 ≤ (intervalCount n:ℝ) := by
    exact_mod_cast (show v^2 ≤ intervalCount n by rw [pow_two]; exact Nat.sqrt_le _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hnn := Real.sqrt_nonneg (n:ℝ)
  have h1 : (u:ℝ) ≤ 2*√(n:ℝ) := by nlinarith
  have h2 : (v:ℝ) ≤ √(n:ℝ) := by
    nlinarith [show (intervalCount n:ℝ) ≤ n by exact_mod_cast F_upper n]
  have h3 : 1 ≤ √(n:ℝ) := by nlinarith
  have hh : (intervalCount y : ℝ) < ((u:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (intervalCount y)
  have hd : (u:ℝ) + 1 - v ≤ ↑(u-v : ℕ) + (1:ℝ) := by
    have ht : (u:ℝ) ≤ ↑(u-v : ℕ) + (v:ℝ) := by
      exact_mod_cast (show u ≤ u-v+v by omega)
    linarith
  calc
    _ ≤ ((u:ℝ)+1+v)*((u:ℝ)+1-v) := by nlinarith
    _ ≤ ((u:ℝ)+1+v)*(↑(u-v : ℕ) + 1) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma M_lower : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((squaresFrom n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [F_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * ((squaresFrom n y).card + 1 : ℝ) := by
    apply (root_gap n y hy (by omega)).trans
    gcongr
    exact many_squares hn'
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(squaresFrom n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]


lemma rect_est {K M H N T L : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L)
    (hK : 0.002 * N ≤ K * L^2)
    (hm : 0.01 * √N ≤ M * L)
    (ht : 200000 * T * L^3 ≤ √N)
    (hp : K * M ≤ H * M + 2 * N * T) :
    0.001 * N ≤ H * L^2 := by
  have hq : 2000 * T * L^2 ≤ M := by
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg L),
    mul_le_mul_of_nonneg_right hK hM.le,mul_le_mul_of_nonneg_left hq hN.le]

theorem dyadic_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [K_lower,M_lower,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((squaresFrom n y).card : ℝ) := by
    have hmp : 0 < ((squaresFrom n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := partition_rect (N := n) (B := 2*n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh


theorem dyadic_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [dyadic_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem dyadic_hit : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    ∃ s ∈ Ioc n (2*n), T ≤ a s := by
  filter_upwards [dyadic_power,eventually_ge_atTop 1] with n h hn
  intro T ht
  have hp := h T ht
  have hc : 0 < (rich n (2*n) T).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hp
    exact (by positivity : (0:ℝ) < 0.001 * n).not_ge hp
  obtain ⟨s,h1⟩ := card_pos.mp hc
  exact ⟨s,mem_filter.mp h1⟩


