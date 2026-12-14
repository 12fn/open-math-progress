import Rotation

namespace ArchimedesCount

open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

theorem intercept_pos : 0 < c₀ := lt_of_lt_of_le (by norm_num) intercept_interval.1

theorem phase_nonneg (n : ℕ) : 0 ≤ (n:ℝ)*α+c₀ :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) alpha_pos.le) intercept_pos.le

theorem phase_sub (n : ℕ) : (n:ℝ)*α+c₀-(K n:ℝ) = Int.fract ((n:ℝ)*α+c₀) := by
  unfold K
  simpa only [← Int.natCast_floor_eq_floor (phase_nonneg n), Int.cast_natCast] using
    Int.self_sub_floor ((n:ℝ)*α+c₀)

theorem phase_power (n : ℕ) : (4:ℝ)^((n:ℝ)*α+c₀-1) = A*10^n := by
  have hp : 0 < Real.pi/3 := by positivity
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  apply (Real.log_injOn_pos (show 0 < (4:ℝ)^((n:ℝ)*α+c₀-1) by positivity) (show 0 < A*10^n by positivity))
  rw [Real.log_rpow (by norm_num),Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he : A = (Real.pi/3)^3 / 4 := by unfold A; ring
  rw [he,Real.log_div (by positivity) (by norm_num), Real.log_pow]
  unfold α c₀
  field_simp
  <;> ring

theorem count_eq_away {u : ℝ} (hu : u < 1) :
    ∃ N : ℕ, ∀ n ≥ N, Int.fract ((n:ℝ)*α+c₀) ≤ u → a n = K n := by
  let r : ℝ := (4:ℝ)^(1-u)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have hA : 0 < A := by positivity
  have hd : 0 < A*(r-1) := mul_pos hA (sub_pos.mpr hr)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/(A*(r-1))) (by norm_num : 1 < (10:ℝ))
  refine ⟨N,fun n hn hfrac => ?_⟩
  have hpow : 1 < (10:ℝ)^n*(A*(r-1)) := (div_lt_iff₀ hd).mp
    (hN.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  have he : (n:ℝ)*α+c₀-1+(1-u) ≤ (K n:ℝ) := by linarith [phase_sub n]
  have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (4:ℝ)) he
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num), phase_power] at hz
  change A*10^n*r ≤ (4:ℝ)^(K n) at hz
  apply (count_eq_iff_good n).2
  apply good_of_margin
  nlinarith only [hz,hpow,margin_lt (K n)]

theorem intercept_unique {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n : ℕ, a n = ⌊(n:ℝ)*α+c⌋₊) : c = c₀ := by
  rcases lt_trichotomy c c₀ with hlt | he | hgt
  · let u := min (1/2:ℝ) (c₀-c)
    have hu : 0 < u := lt_min (by norm_num) (sub_pos.mpr hlt)
    obtain ⟨n,_,hn⟩ := visit_open_interval 0 c₀ 0 u le_rfl ((min_le_left ..).trans (by norm_num)) hu
    have hk : (K n:ℝ) ≤ (n:ℝ)*α+c :=
      (Nat.cast_le.mpr (floor_le_count n)).trans (ha n ▸ Nat.floor_le (add_nonneg (by positivity) hc))
    have hu' : u ≤ c₀-c := min_le_right .. 
    linarith [hn.2,phase_sub n]
  · exact he
  · let l := max 0 (1-(c-c₀))
    let u := (1+l)/2
    have hl : l < 1 := max_lt (by norm_num) (by linarith)
    have hu : u < 1 := by dsimp [u]; linarith
    have hlu : l < u := by dsimp [u]; linarith
    obtain ⟨N,hN⟩ := count_eq_away hu
    obtain ⟨n,hn,hf⟩ := visit_open_interval N c₀ l u (le_max_left ..) hu.le hlu
    have heq := (hN n hn hf.2.le).symm.trans (ha n)
    have hh := Nat.lt_floor_add_one ((n:ℝ)*α+c)
    rw [← heq] at hh
    have hlow : 1-(c-c₀) ≤ l := le_max_right ..
    linarith [hf.1,phase_sub n]

theorem main_iff_all_good : (type_of% @OMA.S_oeis_a244644.main) ↔ ∀ n, Good n (K n) := by
  constructor
  · rintro ⟨c,hc,_,ha⟩
    have he := intercept_unique ((by norm_num : (0:ℝ) ≤ 0.08554).trans hc)
      (by simpa [α,mul_div_assoc] using ha)
    subst c
    exact fun n => (count_eq_iff_good n).1 (by simpa [K,α,mul_div_assoc] using ha n)
  · intro hg
    refine ⟨c₀,intercept_interval.1,intercept_interval.2,fun n => ?_⟩
    simpa [K,α,mul_div_assoc] using (count_eq_iff_good n).2 (hg n)

end ArchimedesCount
