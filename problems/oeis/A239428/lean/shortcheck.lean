import Pnt
import AvgCore
namespace A239428.Short
open OMA.S_oeis_a239428 A239428.Edge A239428.Sharp
open Filter Finset Topology Real

def rate (f : ℕ → ℕ) (d : ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ => (f n : ℝ) * log n ^ d / n) atTop (𝓝 c)

theorem log_power (d : ℕ) :
    Tendsto (fun n : ℕ => log n ^ d / (n : ℝ)) atTop (𝓝 0) := by
  exact (isLittleO_pow_log_id_atTop (n := d)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

theorem grows {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hh := (log_power d).const_mul (B : ℝ)
  rw [mul_zero] at hh
  unfold rate at h
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < c/2 by positivity)),
    h.eventually (lt_mem_nhds (show c/2 < c by linarith)), eventually_gt_atTop 1]
    with n hb hn hn1
  by_contra! hf
  have hl : 0 < log n := log_pos (by exact_mod_cast hn1)
  have hx : (f n : ℝ) ≤ B := by exact_mod_cast hf.le
  rw [← mul_div_assoc] at hb
  exact (hb.trans hn).not_ge (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity))

theorem log_ratio {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 1) := by
  have hg := grows hc h
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold rate at h
  have h₁ := (h.log hc.ne').div_atTop hl
  have h₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul (d : ℝ)
  have hh := (h₁.sub h₂).add_const 1
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1] with n hf hn
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow]
  field_simp
  ring

theorem compose_pi {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    rate (fun n => Nat.primeCounting (f n)) (d+1) c := by
  have hg := grows hc h
  have hπ := OMAPNT.tendsto_primeCounting_nat.comp hg
  have hl := log_ratio hc h
  unfold rate at *
  have hh := (hπ.mul h).div hl one_ne_zero
  rw [one_mul, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1] with n hf hn
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have hq : 0 < log (f n) := log_pos (by exact_mod_cast hf)
  simp only [Function.comp_apply, pow_succ, Pi.div_apply]
  field_simp

theorem linear_rate (k : ℕ) : rate (fun n => k*n) 0 k := by
  unfold rate
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Nat.cast_mul, pow_zero, mul_one]
  field_simp

theorem interval_rate {k : ℕ} (hk : 0 < k) :
    rate (fun n => intervalCount (k*n)) 1 k := by
  have h := compose_pi (by positivity) (linear_rate k)
  have h' := compose_pi (by positivity) (linear_rate (2*k))
  unfold rate at *
  have hh := h'.sub h
  rw [Nat.cast_mul, Nat.cast_two, show 2*(k : ℝ) - k = k by ring] at hh
  refine hh.congr fun n => ?_
  simp only [intervalCount, mul_assoc 2 k n]
  rw [Nat.cast_sub (Nat.monotone_primeCounting (show k*n ≤ 2*(k*n) by omega))]
  ring

theorem level_rate {k : ℕ} (hk : 0 < k) :
    rate (fun n => Nat.primeCounting (intervalCount (k*n))) 2 k :=
  compose_pi (by positivity) (interval_rate hk)

theorem level_difference {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting (intervalCount (k*n)) : ℝ) * log n ^ 2 + n/2 ≤
      (Nat.primeCounting (intervalCount ((k+1)*n)) : ℝ) * log n ^ 2 := by
  have h := level_rate hk
  have h' := level_rate (Nat.succ_pos k)
  unfold rate at *
  have hh := h'.sub h
  rw [Nat.cast_succ, add_sub_cancel_left] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      eventually_gt_atTop 0] with n ht hn
  rw [← sub_div, lt_div_iff₀ (by positivity : (0:ℝ) < n)] at ht
  simp only [Nat.succ_eq_add_one] at ht
  linarith
theorem mixed_window (b u : ℕ) :
    (starts b u).card * (terminals b u).card ≤
      ∑ n ∈ Ico (2*b) (2*u), (mixed n).card := by
  let T := starts b u ×ˢ terminals b u
  let f := fun z : ℕ × ℕ => z.1 + z.2 - 1
  have h : Set.MapsTo f ↑T ↑(Ico (2*b) (2*u)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    change x+y-1 ∈ Ico (2*b) (2*u)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hg, he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hg
    obtain ⟨hl, hr⟩ := mem_filter.mp hx
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy'
    have := (mem_Ioc.mp h₁).1
    change x+y-1=n at he
    change x ∈ mixed n
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hr, ?_⟩
    rw [show n+2-x = y+1 by omega]
    exact ⟨by simpa using h₂,he'⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    obtain ⟨ha, ha'⟩ := mem_filter.mp h₁
    obtain ⟨hb, hb'⟩ := mem_filter.mp h₂
    have h₃ := (mem_Ioc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    change x+y-1 = n at ha'
    change z+w-1 = n at hb'
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem plentiful {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/4 ≤ (starts (k*n) ((k+1)*n)).card * log n ^ 2 ∧
      (n:ℝ)/4 ≤ (terminals (k*n) ((k+1)*n)).card * log n ^ 2 := by
  filter_upwards [level_difference hk, pow_log_small 2 (show (0:ℝ) < 1/8 by norm_num)]
    with n hgap hlog
  have hn : k*n ≤ (k+1)*n := by gcongr; omega
  have aux (m : ℕ) (hm : Nat.primeCounting (intervalCount ((k+1)*n)) ≤
      Nat.primeCounting (intervalCount (k*n)) + m + 2) :
      (n:ℝ)/4 ≤ m*log n^2 := by
    have h' : (Nat.primeCounting (intervalCount ((k+1)*n)) : ℝ) ≤
        (Nat.primeCounting (intervalCount (k*n)) : ℝ) + m + 2 := by exact_mod_cast hm
    linarith only [hgap,hlog,mul_le_mul_of_nonneg_right h' (sq_nonneg (log n))]
  exact ⟨aux _ (start_levels hn), aux _ (terminal_levels hn)⟩

theorem mixed_windows {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, n*M <
      ∑ m ∈ Ico (2*(k*n)) (2*((k+1)*n)), (mixed m).card := by
  filter_upwards [plentiful hk, pow_log_small 4
    (show 0 < 1 / (16*((M:ℝ)+1)) by positivity), eventually_gt_atTop 1] with n h ht hn
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have hp := mul_le_mul h.1 h.2 (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  have hh : (n:ℝ)*M <
      (starts (k*n) ((k+1)*n)).card * ((terminals (k*n) ((k+1)*n)).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log n ^ 4)
    linarith only [hp, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      (by positivity : 0 < (n:ℝ) * log n ^ 4)]
  exact lt_of_lt_of_le (by exact_mod_cast hh) (mixed_window _ _)

theorem favorable_window {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Ico (2*(k*n)) (2*((k+1)*n)),
      (like t).card + M < 3*(mixed t).card := by
  filter_upwards [mixed_windows hk (4*k + 2*M + 4), eventually_gt_atTop 0] with n hn h
  have h₁ := imbalance_bound (show 2*(k*n) ≤ 2*((k+1)*n) by gcongr; omega)
  by_contra! hbad
  have hh := sum_le_sum (s := Ico (2*(k*n)) (2*((k+1)*n))) hbad
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico,
    show 2*((k+1)*n)-2*(k*n)=2*n by rw [add_mul, one_mul, mul_add]; omega] at hh
  linarith only [h, h₁, hn, hh]

theorem mixed_le_count (t : ℕ) : (mixed t).card ≤ 2 * a (t+1) := by
  refine (mixed_le t).trans ?_
  rw [two_mul]
  refine le_trans (card_le_card (t := reps (t+1) ∪ (reps (t+1)).image (t+1-·)) ?_)
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  intro k hk
  have hh := small_mem hk
  have := pos_of_good (mem_ordered.mp hk).2
  rcases le_total k (t+1-k) with hl | hl
  · rw [min_eq_left hl] at hh
    exact mem_union_left _ hh
  · rw [min_eq_right hl] at hh
    exact mem_union_right _ (mem_image.mpr ⟨t+1-k, hh, by omega⟩)

theorem short_ranges {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ t, N ≤ t ∧ d*(t+1) ≤ (d+1)*N ∧
      M < a (t+1) ∧ (like t).card + 4 ≤ 4*(mixed t).card := by
  let k := 2*d
  have hk : 0 < k := by unfold k; omega
  have ht : Tendsto (fun N : ℕ => N/(2*k) + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(Nat.tendsto_div_const_atTop (n := 2*k) (by positivity)).eventually
      (eventually_ge_atTop M)] with N hh
    exact hh.trans (Nat.le_succ _)
  filter_upwards [ht.eventually (favorable_window hk (6*M+4)),
    ht.eventually (eventually_ge_atTop (2*(d+1)))] with N hN hlow
  let n := N/(2*k)+1
  have hn : 2*(d+1) ≤ n := hlow
  obtain ⟨t,h₁,h₂⟩ := hN
  change t ∈ Ico (2*(k*n)) (2*((k+1)*n)) at h₁
  obtain ⟨hl,hu⟩ := mem_Ico.mp h₁
  have hlo : N < 2*k*n := Nat.lt_mul_div_succ N (by positivity)
  have hhi : 2*k*n ≤ N + 2*k := by
    unfold n
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hm := mixed_le_count t
  refine ⟨t, by rw [mul_assoc] at hlo; omega, ?_, by omega, by omega⟩
  calc
    _ ≤ d*(2*((k+1)*n)) := Nat.mul_le_mul_left d hu
    _ ≤ (d+1)*N := by
      have ha := Nat.mul_le_mul_left (d+1) hhi
      have hb := Nat.mul_le_mul_left k hn
      unfold k at *
      linarith only [ha,hb]
end A239428.Short
