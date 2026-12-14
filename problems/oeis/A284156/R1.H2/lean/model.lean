import Mathlib
namespace EvenAliquot

open Filter Finset

noncomputable def meanAt (f : ℕ → ℝ) (x : ℕ) : ℝ := (∑ i ∈ range x, f i) / x

lemma periodic_mean (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T) (hp : ∀ i, f (i+T) = f i) :
    Tendsto (meanAt f) atTop (nhds (meanAt f T)) := by
  let c := meanAt f T
  let g (x : ℕ) := (∑ i ∈ range x, f i) - c * x
  have hsum : ∑ i ∈ range T, f i = c * T := by
    unfold c meanAt
    rw [div_mul_cancel₀ _ (by positivity)]
  have hg (x : ℕ) : g (x+T) = g x := by
    unfold g
    rw [Nat.add_comm x T, sum_range_add, hsum, Nat.cast_add]
    simp_rw [show ∀ i, f (T+i) = f i from fun i => by rw [Nat.add_comm, hp]]
    ring
  let C := ∑ i ∈ range T, |g i|
  have hb (x : ℕ) : |g x| ≤ C := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx : x < T
      · exact single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _) (mem_range.mpr hx)
      rw [← Nat.sub_add_cancel (le_of_not_gt hx), hg]
      exact ih (x-T) (by omega)
  have h0 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h0.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with x hx hx0
  have hx' : (0:ℝ) < x := by positivity
  rw [Real.dist_eq]
  change |(∑ i ∈ range x, f i) / x - c| < ε
  rw [div_sub' hx'.ne', mul_comm (x:ℝ) c, abs_div, abs_of_pos hx']
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hb x) hx'.le) hx

noncomputable def weight (n d : ℕ) : ℝ := if d ∣ n then 1 / (d:ℝ) else 0

noncomputable def truncRatio (D n : ℕ) : ℝ := (∑ d ∈ range (D+1), weight n d) - 1

lemma truncRatio_period (D n : ℕ) :
    truncRatio D (n + D.factorial) = truncRatio D n := by
  unfold truncRatio
  congr 1
  apply sum_congr rfl
  intro d hd
  by_cases hd0 : d = 0
  · simp [weight, hd0]
  have hdD := Nat.dvd_factorial (Nat.pos_of_ne_zero hd0)
    (Nat.le_of_lt_succ (mem_range.mp hd))
  simp only [weight, ← Nat.dvd_add_iff_left hdD]

lemma truncRatio_mono (n : ℕ) {D E : ℕ} (h : D ≤ E) :
    truncRatio D n ≤ truncRatio E n := by
  unfold truncRatio
  apply sub_le_sub_right
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro d _ _
  unfold weight
  split <;> positivity

lemma truncRatio_lower {D n : ℕ} (hD : 2 ≤ D) (h : Even n) :
    (1:ℝ)/2 ≤ truncRatio D n := by
  apply le_trans _ (truncRatio_mono n hD)
  rw [even_iff_two_dvd] at h
  norm_num [truncRatio, sum_range_succ, weight, h]

lemma weight_bound (x d : ℕ) :
    (∑ i ∈ range x, weight (i+1) d) ≤ (x : ℝ) * (1 / (d:ℝ)^2) := by
  unfold weight
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
  calc
    _ ≤ ((x:ℝ)/d) * (1 / d) := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = _ := by rw [pow_two, div_mul_div_comm, mul_one, mul_one_div]

noncomputable def obs (F : ℝ → ℝ) (D i : ℕ) : ℝ :=
  if Even (i+1) then F (truncRatio D (i+1)) else 0

lemma obs_mean (F : ℝ → ℝ) {D : ℕ} (hD : 2 ≤ D) :
    ∃ c : ℝ, Tendsto (meanAt (obs F D)) atTop (nhds c) := by
  refine ⟨_, periodic_mean _ (Nat.factorial_pos D) ?_⟩
  intro i
  have h2 := Nat.dvd_factorial (by decide : 0 < 2) hD
  simp only [obs, show i + D.factorial + 1 = i + 1 + D.factorial by omega,
    even_iff_two_dvd, ← Nat.dvd_add_iff_left h2, truncRatio_period]

def Lip (F : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ a b : ℝ, 1/2 ≤ a → 1/2 ≤ b → |F a - F b| ≤ K * |a-b|

lemma obs_bound {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D E : ℕ} (hD : 2 ≤ D) (hDE : D ≤ E) (i : ℕ) :
    |obs F E i - obs F D i| ≤ K * ∑ d ∈ Ico (D+1) (E+1), weight (i+1) d := by
  rw [sum_Ico_eq_sub _ (by omega)]
  have heq : (∑ d ∈ range (E+1), weight (i+1) d) - (∑ d ∈ range (D+1), weight (i+1) d)
      = |truncRatio E (i+1) - truncRatio D (i+1)| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (truncRatio_mono (i+1) hDE))]
    unfold truncRatio
    ring
  rw [heq]
  unfold obs
  split
  next he => exact hF _ _ (truncRatio_lower (hD.trans hDE) he) (truncRatio_lower hD he)
  next => rw [sub_self, abs_zero]; positivity

lemma mean_error {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K)
    {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    |meanAt (obs F x) x - meanAt (obs F D) x| ≤
      K * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2 := by
  have hx' : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  unfold meanAt
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hx', div_le_iff₀ hx']
  calc
    _ ≤ ∑ i ∈ range x, |obs F x i - obs F D i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range x, K * ∑ d ∈ Ico (D+1) (x+1), weight (i+1) d :=
      sum_le_sum fun i _ => obs_bound hK hF hD hx i
    _ = K * ∑ d ∈ Ico (D+1) (x+1), ∑ i ∈ range x, weight (i+1) d := by
      rw [← mul_sum, sum_comm]
    _ ≤ K * ∑ d ∈ Ico (D+1) (x+1), (x:ℝ) * (1/(d:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => weight_bound x d) hK
    _ = _ := by rw [← mul_sum]; ring

theorem mean_converges {F : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : Lip F K) :
    ∃ c : ℝ, Tendsto (fun x : ℕ => meanAt (obs F x) x) atTop (nhds c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hsum := (hs.hasSum.tendsto_sum_nat.const_mul K).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum (ε/3) he
  let D := N + 2
  have hD : 2 ≤ D := by omega
  have herr (x : ℕ) (hx : D ≤ x) :
      dist (meanAt (obs F x) x) (meanAt (obs F D) x) < ε/3 := by
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (mean_error hK hF hD hx) ?_
    rw [sum_Ico_eq_sub _ (by omega), mul_sub]
    have hh := hN (x+1) (by omega) (D+1) (by omega)
    rw [Real.dist_eq] at hh
    exact lt_of_le_of_lt (le_abs_self _) hh
  obtain ⟨_, hc⟩ := obs_mean F hD
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε/3) he
  refine ⟨M + D, fun m hm n hn => ?_⟩
  have h1 := herr m (by omega)
  have h2 := herr n (by omega)
  have h3 := hM m (by omega) n (by omega)
  rw [dist_comm] at h2
  refine (dist_triangle _ (meanAt (obs F D) m) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add_right (dist_triangle _ (meanAt (obs F D) n) _) _) ?_
  linarith

lemma exp_neg_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) : Real.exp (-a) - Real.exp (-b) ≤ |a-b| := by
    have hl := Real.add_one_le_exp (a-b)
    have hp := (Real.exp_pos (-a)).le
    have hu : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ = Real.exp (-a) * (1 - Real.exp (a-b)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -a + (a-b) = -b by ring]
      _ ≤ Real.exp (-a) * |a-b| :=
        mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (a-b)]) hp
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hu
  exact abs_sub_le_iff.mpr ⟨aux x y hx, by rw [abs_sub_comm]; exact aux y x hy⟩

noncomputable def survive : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, a => 1 - Real.exp (-(survive k a / a))

lemma survive_range (k : ℕ) {a : ℝ} (ha : 1/2 ≤ a) :
    0 ≤ survive k a ∧ survive k a ≤ 1 := by
  induction k with
  | zero => simp [survive]
  | succ k ih =>
    rw [survive]
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg ih.1 (by linarith)))), sub_le_self _ (Real.exp_pos _).le⟩

lemma inv_lip {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    |1/a - 1/b| ≤ 4 * |a-b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  rw [div_sub_div _ _ ha'.ne' hb'.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos ha' hb'), div_le_iff₀ (mul_pos ha' hb'), abs_sub_comm b a]
  have hab := mul_le_mul ha hb (by norm_num) ha'.le
  nlinarith [mul_nonneg (abs_nonneg (a-b)) (sub_nonneg.mpr hab)]

lemma survive_lip (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ Lip (survive k) K := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro a b _ _
    simp [survive]
  | succ k ih =>
    obtain ⟨K, hK, hF⟩ := ih
    refine ⟨2*K+4, by positivity, ?_⟩
    intro a b ha hb
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    have h1 := survive_range k ha
    have h2 := survive_range k hb
    rw [survive, survive, sub_sub_sub_cancel_left, abs_sub_comm]
    refine (exp_neg_lip (div_nonneg h1.1 ha'.le) (div_nonneg h2.1 hb'.le)).trans ?_
    have h3 : |1/a| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ ha']; linarith
    calc
      _ = |(survive k a - survive k b) * (1/a) + survive k b * (1/a - 1/b)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (K * |a-b|) * 2 + 1 * (4 * |a-b|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg h2.1]
        exact add_le_add (mul_le_mul (hF _ _ ha hb) h3 (abs_nonneg _) (by positivity))
          (mul_le_mul h2.2 (inv_lip ha hb) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
