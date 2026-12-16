import Mathlib
namespace OMA.S_oeis_a284156
def s (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- `m` is 4-untouchable: `m` is in the image of `s_3` but not in the image of `s_4`. -/
def IsUntouchable4 (m : ℕ) : Prop :=
  (∃ n : ℕ, s^[3] n = m) ∧ ¬ ∃ n : ℕ, s^[4] n = m

end OMA.S_oeis_a284156
namespace OMA.R_oeis_a284156_R1

open OMA.S_oeis_a284156
open Filter

/-- The known zero-density theorem for odd numbers outside the fourth iterate image. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Odd m ∧ ¬ ∃ n : ℕ, s^[4] n = m} : ℝ) / (x : ℝ))
    atTop (nhds 0)

/-- Existence of the asymptotic density of the even fourth-layer difference. -/
def H2 : Prop :=
  ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / (x : ℝ))
    atTop (nhds d)

end OMA.R_oeis_a284156_R1
namespace EvenAliquot

open OMA.S_oeis_a284156 OMA.R_oeis_a284156_R1 Filter

lemma divisor_le_sum {d n : ℕ} (h : d ∈ n.properDivisors) : d ≤ s n :=
  Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h

lemma even_bound {n : ℕ} (h : Even n) : n ≤ 2 * s n := by
  obtain ⟨a, rfl⟩ := h
  by_cases ha : a = 0
  · simp [ha]
  have hd : a ∈ (a+a).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_add (dvd_refl a) (dvd_refl a), by omega⟩
  have := divisor_le_sum hd
  omega

lemma odd_to_even {n : ℕ} (ho : Odd n) (he : Even (s n)) : ∃ t, n = t * t := by
  by_contra hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hd : ∀ d : ℕ, d ∣ n → Odd d := by
    intro d h
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd]
    exact fun h' => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h'.trans h))
  have hz : (∑ d ∈ n.divisors, (d : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun d _ => n / d)
    · intro d h
      have hdn := (Nat.mem_divisors.mp h).1
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]
      exact (hd d hdn).add_odd (hd _ (Nat.div_dvd_of_dvd hdn))
    · intro d h _ heq
      apply hn
      exact ⟨d, by simpa [heq] using (Nat.div_mul_cancel (Nat.mem_divisors.mp h).1).symm⟩
    · intro d h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp h).1, hn0⟩
    · intro d h
      exact Nat.div_div_self (Nat.mem_divisors.mp h).1 hn0
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd,
    Nat.sum_divisors_eq_sum_properDivisors_add_self] at hz
  exact Nat.not_even_iff_odd.mpr (he.add_odd ho) hz

lemma root_cases {t x L : ℕ} (hL : 0 < L) (h : s (t*t) ≤ x) :
    t ≤ L^2 ∨ t ≤ x / L ∨ (t ≤ x ∧ Nat.Prime t) := by
  by_cases ht : t ≤ L^2
  · exact Or.inl ht
  have ht1 : 1 < t := lt_of_le_of_lt (Nat.one_le_pow 2 L hL) (not_le.mp ht)
  have hp : 0 < t := by omega
  by_cases hpr : t.Prime
  · refine Or.inr (Or.inr ⟨?_, hpr⟩)
    exact le_trans (divisor_le_sum (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hp ht1⟩)) h
  let p := t.minFac
  have hp2 : 1 < p := (Nat.minFac_prime (by omega : t ≠ 1)).one_lt
  obtain ⟨q, hq⟩ : ∃ q, t = p*q := Nat.minFac_dvd t
  have hpq : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p)
    rw [← hq, ← pow_two]
    exact Nat.minFac_sq_le_self hp hpr
  have hLq : L ≤ q := by
    by_contra! hqL
    have hle := Nat.mul_le_mul (hpq.trans hqL.le) hqL.le
    rw [← hq, ← pow_two] at hle
    exact ht hle
  have hd : t*q ∈ (t*t).properDivisors := by
    rw [Nat.mem_properDivisors_iff_exists (by positivity)]
    exact ⟨p, hp2, by calc
      t*t = t*(p*q) := congrArg (t * ·) hq
      _ = t*q*p := by ring⟩
  exact Or.inr (Or.inl ((Nat.le_div_iff_mul_le hL).mpr
    ((Nat.mul_le_mul_left t hLq).trans ((divisor_le_sum hd).trans h))))

def oddHits (x : ℕ) : Set ℕ :=
  {m | m ≤ x ∧ Even m ∧ ∃ n, Odd n ∧ s n = m}

lemma oddHits_finite (x : ℕ) : (oddHits x).Finite :=
  (Set.finite_le_nat x).subset fun _ hm => hm.1

lemma oddHits_le (x L : ℕ) (hL : 0 < L) :
    (oddHits x).ncard ≤ L^2 + 1 + (x/L + 1) + x.primeCounting := by
  let A := Set.Iic (L^2) ∪ Set.Iic (x/L)
  let B : Set ℕ := ↑x.primesLE
  have hfin : (A ∪ B).Finite := ((Set.finite_Iic _).union
    (Set.finite_Iic _)).union (Finset.finite_toSet _)
  have hsub : oddHits x ⊆ (fun t => s (t*t)) '' (A ∪ B) := by
    rintro m ⟨hm, he, n, ho, rfl⟩
    obtain ⟨t, rfl⟩ := odd_to_even ho he
    refine ⟨t, ?_, rfl⟩
    rcases root_cases hL hm with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Nat.mem_primesLE.mpr h)
  refine (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans ((Set.ncard_union_le A B).trans ?_))
  have hA := Set.ncard_union_le (Set.Iic (L^2)) (Set.Iic (x/L))
  rw [Set.ncard_Iic_nat, Set.ncard_Iic_nat] at hA
  unfold B
  rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
  exact Nat.add_le_add_right hA _

lemma primes_sparse :
    Tendsto (fun x : ℕ => (x.primeCounting : ℝ) / x) atTop (nhds 0) := by
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hup := (Real.tendsto_log_atTop.comp hcast).const_div_atTop (Real.log 4 + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    eventually_gt_atTop 0] with x h hx
  rw [Nat.floor_natCast] at h
  change (x.primeCounting : ℝ) / x ≤ (Real.log 4 + 1) / Real.log x
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < x), div_mul_eq_mul_div]
  exact h

lemma oddHits_sparse :
    Tendsto (fun x : ℕ => ((oddHits x).ncard : ℝ) / x) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun x =>
    ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  let L := l + 1
  have hL : 0 < L := Nat.succ_pos _
  have hlt : 1 / (L : ℝ) < ε := by simpa [L] using hl
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hzero := (hcast.const_div_atTop ((L : ℝ)^2 + 2)).add primes_sparse
  filter_upwards [hzero.eventually (gt_mem_nhds (show (0:ℝ)+0 < ε - 1 / (L : ℝ) by linarith)),
    eventually_gt_atTop 0] with x hx hpos
  have hb := (Nat.cast_le (α := ℝ)).mpr (oddHits_le x L hL)
  push_cast at hb
  have hdiv : ((x / L : ℕ) : ℝ) ≤ (x : ℝ) / L := Nat.cast_div_le
  have heq : ((x : ℝ) / L) / x = 1 / (L : ℝ) := by
    have : (0 : ℝ) < x := by positivity
    field_simp
  change ((L:ℝ)^2 + 2) / x + (x.primeCounting : ℝ) / x < ε - 1 / (L : ℝ) at hx
  calc
    _ ≤ (((L:ℝ)^2 + 2) + x.primeCounting + ((x:ℝ) / L)) / x :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ < ε := by rw [add_div, add_div, heq]; linarith

def hits (k x : ℕ) : Set ℕ :=
  {m | m ≤ x ∧ Even m ∧ ∃ n, s^[k] n = m}

lemma hits_finite (k x : ℕ) : (hits k x).Finite :=
  (Set.finite_le_nat x).subset fun _ hm => hm.1

def chains : ℕ → ℕ → Finset ℕ
  | 0, x => (Finset.range (x+1)).filter Even
  | k+1, x => ((chains k (2*x)).image s).filter fun m => m ≤ x ∧ Even m

lemma mem_chains_zero {x m : ℕ} : m ∈ chains 0 x ↔ m ≤ x ∧ Even m := by
  simp [chains]

lemma mem_chains_succ {k x m : ℕ} :
    m ∈ chains (k+1) x ↔ m ≤ x ∧ Even m ∧ ∃ y ∈ chains k (2*x), s y = m := by
  rw [chains, Finset.mem_filter, Finset.mem_image]
  tauto

lemma chains_sub (k x : ℕ) : ↑(chains k x) ⊆ hits k x := by
  induction k generalizing x with
  | zero =>
    intro m hm
    obtain ⟨h, e⟩ := mem_chains_zero.mp hm
    exact ⟨h, e, m, rfl⟩
  | succ k ih =>
    intro m hm
    obtain ⟨h, e, y, hy, rfl⟩ := mem_chains_succ.mp hm
    obtain ⟨n, rfl⟩ := (ih _ hy).2.2
    exact ⟨h, e, n, Function.iterate_succ_apply' _ _ _⟩

lemma chains_nested (k x : ℕ) : chains (k+1) x ⊆ chains k x := by
  induction k generalizing x with
  | zero =>
    intro m hm
    obtain ⟨h, e, _⟩ := mem_chains_succ.mp hm
    exact mem_chains_zero.mpr ⟨h, e⟩
  | succ k ih =>
    intro m hm
    obtain ⟨h, e, y, hy, hsy⟩ := mem_chains_succ.mp hm
    exact mem_chains_succ.mpr ⟨h, e, y, ih _ hy, hsy⟩

def bad (k x : ℕ) := hits k x \ ↑(chains k x)

lemma bad_step (k x : ℕ) :
    (bad (k+1) x).ncard ≤ (bad k (2*x)).ncard + (oddHits x).ncard := by
  have hf : (bad k (2*x)).Finite := (hits_finite _ _).sdiff
  have hsub : bad (k+1) x ⊆ s '' bad k (2*x) ∪ oddHits x := by
    rintro m ⟨⟨hm, he, n, rfl⟩, hno⟩
    rw [Function.iterate_succ_apply'] at hm he hno ⊢
    by_cases hy : Even (s^[k] n)
    · left
      refine ⟨s^[k] n, ⟨⟨(even_bound hy).trans (Nat.mul_le_mul_left 2 hm), hy, n, rfl⟩, ?_⟩, rfl⟩
      intro h
      exact hno (mem_chains_succ.mpr ⟨hm, he, _, h, rfl⟩)
    · exact Or.inr ⟨hm, he, _, Nat.not_even_iff_odd.mp hy, rfl⟩
  exact (Set.ncard_le_ncard hsub ((hf.image _).union (oddHits_finite x))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le hf) _))

lemma bad_sparse (k : ℕ) :
    Tendsto (fun x : ℕ => ((bad k x).ncard : ℝ) / x) atTop (nhds 0) := by
  induction k with
  | zero =>
    have hz (x : ℕ) : bad 0 x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro m ⟨⟨h, e, _⟩, hnot⟩
      exact hnot (mem_chains_zero.mpr ⟨h, e⟩)
    simpa only [hz, Set.ncard_empty, Nat.cast_zero, zero_div] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  | succ k ih =>
    have hd : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun x => by simp; omega) tendsto_id
    have hup := ((ih.comp hd).const_mul (2:ℝ)).add oddHits_sparse
    rw [mul_zero, zero_add] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun x => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hb := (Nat.cast_le (α := ℝ)).mpr (bad_step k x)
    rw [Nat.cast_add] at hb
    refine (div_le_div_of_nonneg_right hb (by positivity : (0:ℝ) ≤ x)).trans_eq ?_
    rw [add_div, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hx' : (0:ℝ) < x := by positivity
    field_simp

lemma hits_nested (k x : ℕ) : hits (k+1) x ⊆ hits k x := by
  rintro m ⟨h, e, n, rfl⟩
  exact ⟨h, e, s n, (Function.iterate_succ_apply _ _ _).symm⟩

lemma layer_sub (x : ℕ) :
    {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} = hits 3 x \ hits 4 x := by
  ext m
  constructor
  · rintro ⟨h, he, h3, h4⟩
    exact ⟨⟨h, he, h3⟩, fun h' => h4 h'.2.2⟩
  · rintro ⟨⟨h, he, h3⟩, h4⟩
    exact ⟨h, he, h3, fun h' => h4 ⟨h, he, h'⟩⟩

def layer (x : ℕ) : Finset ℕ := chains 3 x \ chains 4 x

lemma layer_identity (x : ℕ) :
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / x =
      ((layer x).card : ℝ) / x + (((bad 3 x).ncard : ℝ) / x - ((bad 4 x).ncard : ℝ) / x) := by
  have hc : (chains 4 x : Set ℕ) ⊆ ↑(chains 3 x) := chains_nested 3 x
  rw [layer_sub, Set.cast_ncard_sdiff (hits_nested 3 x) (hits_finite 3 x),
    ← Set.ncard_coe_finset (layer x), layer, Finset.coe_sdiff,
    Set.cast_ncard_sdiff hc (Finset.finite_toSet _), bad, bad,
    Set.cast_ncard_sdiff (chains_sub 3 x) (hits_finite 3 x),
    Set.cast_ncard_sdiff (chains_sub 4 x) (hits_finite 4 x)]
  ring

theorem density_iff_finite :
    H2 ↔ ∃ d : ℝ, Tendsto (fun x : ℕ => ((layer x).card : ℝ) / x) atTop (nhds d) := by
  unfold H2
  simp_rw [layer_identity]
  have h := (bad_sparse 3).sub (bad_sparse 4)
  rw [sub_zero] at h
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by simpa only [add_sub_cancel_right, sub_zero] using hd.sub h⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by simpa only [add_zero] using hd.add h⟩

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

lemma truncRatio_full {x n : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    truncRatio x n = (s n : ℝ) / n := by
  have hf : (range (x+1)).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hn.ne'⟩, fun h =>
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hn h.1).trans hx), h.1⟩⟩
  unfold truncRatio weight
  rw [← sum_filter, hf]
  have hsum : (∑ d ∈ n.divisors, (1:ℝ) / d) * n = (s n : ℝ) + n := by
    rw [sum_mul]
    have hs : (∑ d ∈ n.divisors, ((n/d : ℕ) : ℝ)) = (s n : ℝ) + n := by
      rw [← Nat.cast_sum, Nat.sum_div_divisors n (fun i => i),
        Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.cast_add]
      rfl
    rw [← hs]
    apply sum_congr rfl
    intro d hd
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd', div_mul_eq_mul_div, one_mul]
  rw [eq_div_iff (by positivity : (n:ℝ) ≠ 0), sub_mul, hsum, one_mul, add_sub_cancel_right]

noncomputable def prediction (k x : ℕ) : ℝ :=
  (∑ i ∈ range x, if Even (i+1) then survive k ((s (i+1) : ℝ) / (i+1:ℕ)) else 0) / x

theorem prediction_limit (k : ℕ) : ∃ d, Tendsto (prediction k) atTop (nhds d) := by
  obtain ⟨K, hK, hF⟩ := survive_lip k
  obtain ⟨d, hd⟩ := mean_converges hK hF
  refine ⟨d, hd.congr' (Eventually.of_forall ?_)⟩
  intro x
  unfold prediction meanAt
  congr 1
  apply sum_congr rfl
  intro i hi
  unfold obs
  rw [truncRatio_full (Nat.succ_pos i) (mem_range.mp hi)]

noncomputable def discrepancy (x : ℕ) : ℝ :=
  ((layer x).card : ℝ) / x - (prediction 3 x - prediction 4 x)

theorem density_iff_discrepancy :
    H2 ↔ ∃ d : ℝ, Tendsto discrepancy atTop (nhds d) := by
  obtain ⟨c, h3⟩ := prediction_limit 3
  obtain ⟨b, h4⟩ := prediction_limit 4
  rw [density_iff_finite]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d - (c-b), hd.sub (h3.sub h4)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d + (c-b), by simpa only [discrepancy, sub_add_cancel] using hd.add (h3.sub h4)⟩

theorem density_of_prediction (h : Tendsto discrepancy atTop (nhds 0)) : H2 :=
  density_iff_discrepancy.mpr ⟨0, h⟩


lemma binomial_tail (r q : ℕ) (hq : 0 < q) :
    |(if r = 0 then (1:ℝ) else 0) -
      (∑ j ∈ range q, (-1:ℝ)^j * r.choose j)| ≤ (r.choose q : ℝ) := by
  cases q with
  | zero => omega
  | succ q =>
    cases r with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ r =>
      have h : (∑ j ∈ range (q+1), (-1:ℝ)^j * (r+1).choose j) =
          (-1:ℝ)^q * r.choose q := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := r) (m := q))
      rw [h, if_neg (Nat.succ_ne_zero _), zero_sub, abs_neg, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact_mod_cast (show r.choose q ≤ (r+1).choose (q+1) by
        rw [Nat.choose_succ_succ]; omega)

noncomputable def remTerm (q : ℕ) : ℝ := (2:ℝ)^q / q.factorial

lemma rem_small : Tendsto remTerm atTop (nhds 0) :=
  (Real.summable_pow_div_factorial 2).tendsto_atTop_zero

lemma exponential_tail (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |Real.exp (-u) - ∑ j ∈ range q, (-1:ℝ)^j * (u^j / j.factorial)| ≤ remTerm q * 2 := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hx : ‖(↑(-u : ℝ):ℂ)‖ / (q.succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, div_le_iff₀ (by positivity),
      Nat.cast_succ]
    linarith
  have hh := Complex.exp_bound' (x := ↑(-u : ℝ)) (n := q) hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at hh
  have habs : |u|^q / (q.factorial:ℝ) * 2 ≤ remTerm q * 2 := by
    unfold remTerm
    gcongr
  refine le_trans ?_ (hh.trans habs)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simp only [← mul_div_assoc, ← mul_pow, neg_one_mul, le_refl]

noncomputable def defect (r : ℕ) (u : ℝ) (j : ℕ) :=
  (r.choose j : ℝ) - u^j / j.factorial

lemma vacancy_bound (r : ℕ) (u : ℝ) (hu : |u| ≤ 2) (q : ℕ) (hq : 3 ≤ q) :
    |(if r = 0 then (1:ℝ) else 0) - Real.exp (-u) -
      (∑ j ∈ range q, (-1:ℝ)^j * defect r u j)| ≤ defect r u q + 3 * remTerm q := by
  have hpow : u^q / (q.factorial:ℝ) ≤ remTerm q := by
    unfold remTerm
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_abs_self _).trans ((abs_pow u q).le.trans (pow_le_pow_left₀ (abs_nonneg _) hu _))
  simp only [defect, mul_sub, sum_sub_distrib]
  rw [sub_sub_sub_comm]
  have h1 := (abs_le.mp (binomial_tail r q (by omega)))
  have h2 := (abs_le.mp (exponential_tail u hu q hq))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def momentError (A : ℕ → Finset ℕ) (r : ℕ → ℕ → ℕ) (u : ℕ → ℝ)
    (q x : ℕ) : ℝ := (∑ m ∈ A x, defect (r x m) (u m) q) / x

noncomputable def vacancyError (A : ℕ → Finset ℕ) (r : ℕ → ℕ → ℕ) (u : ℕ → ℝ)
    (x : ℕ) : ℝ :=
  (∑ m ∈ A x, ((if r x m = 0 then (1:ℝ) else 0) - Real.exp (-u m))) / x

lemma sieve_bound {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    {x : ℕ} (hx : 0 < x) (hA : (A x).card ≤ x+1) (hu : ∀ m ∈ A x, |u m| ≤ 2)
    (q : ℕ) (hq : 3 ≤ q) :
    |vacancyError A r u x - ∑ j ∈ range q, (-1:ℝ)^j * momentError A r u j x| ≤
      momentError A r u q x + 6 * remTerm q := by
  have hx' : (0:ℝ) < x := by positivity
  have hc : ((A x).card : ℝ) ≤ 2 * x := by exact_mod_cast (by omega : (A x).card ≤ 2 * x)
  have hpos : 0 ≤ remTerm q := by unfold remTerm; positivity
  have hsum := sum_le_sum (s := A x) (fun m hm =>
    vacancy_bound (r x m) (u m) (hu m hm) q hq)
  have hh := (abs_sum_le_sum_abs _ _).trans hsum
  rw [sum_sub_distrib, sum_comm (s := A x) (t := range q), sum_add_distrib,
    sum_const, nsmul_eq_mul] at hh
  unfold vacancyError momentError
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, ← sub_div, abs_div, abs_of_pos hx', div_le_iff₀ hx',
    add_mul, div_mul_cancel₀ _ hx'.ne']
  exact hh.trans (add_le_add_right (by nlinarith) _)

lemma sieve_limit {A : ℕ → Finset ℕ} {r : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    (hA : ∀ x, (A x).card ≤ x+1) (hu : ∀ x, ∀ m ∈ A x, |u m| ≤ 2)
    (h : ∀ j, Tendsto (momentError A r u j) atTop (nhds 0)) :
    Tendsto (vacancyError A r u) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq, hsmall⟩ := ((eventually_ge_atTop 3).and
    (rem_small.eventually (gt_mem_nhds (show 0 < ε/12 by positivity)))).exists
  have hsum : Tendsto (fun x => ∑ j ∈ range q, (-1:ℝ)^j * momentError A r u j x)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum (range q) (fun j _ => (h j).const_mul ((-1:ℝ)^j))
  have hpos : (0:ℝ) < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop 0, (h q).eventually (gt_mem_nhds hpos),
      Metric.tendsto_nhds.mp hsum _ hpos] with x hx hq' hs
  rw [Real.dist_eq, sub_zero] at hs ⊢
  have hh := abs_le.mp (sieve_bound (r := r) hx (hA x) (hu x) q hq)
  rw [abs_lt] at hs ⊢
  constructor <;> linarith

def incoming (k x m : ℕ) : ℕ := ((chains k (2*x)).filter (fun y => s y = m)).card

noncomputable def rate (k m : ℕ) : ℝ :=
  survive k ((s m : ℝ)/m) / ((s m : ℝ)/m)

lemma rate_bound (k x : ℕ) (m : ℕ) (hm : m ∈ chains 0 x) : |rate k m| ≤ 2 := by
  by_cases h : m = 0
  · simp [h, rate]
  have he := (mem_chains_zero.mp hm).2
  have hm' : (0:ℝ) < m := by positivity
  have ha : 1/2 ≤ (s m : ℝ)/m := by
    rw [le_div_iff₀ hm']
    have h' : (m:ℝ) ≤ 2 * s m := by exact_mod_cast even_bound he
    linarith
  have ha' : 0 < (s m:ℝ)/m := by linarith
  have hs := survive_range k ha
  unfold rate
  rw [abs_of_nonneg (div_nonneg hs.1 ha'.le), div_le_iff₀ ha']
  linarith

lemma chains_by_count (k x : ℕ) :
    chains (k+1) x = (chains 0 x).filter (fun m => 0 < incoming k x m) := by
  ext m
  simp only [mem_chains_succ, mem_filter, mem_chains_zero, incoming,
    Finset.card_pos, Finset.Nonempty, and_assoc]

lemma pred_sum (k x : ℕ) : prediction (k+1) x =
    (∑ m ∈ chains 0 x, (1 - Real.exp (-rate k m))) / x := by
  rw [chains, sum_filter, sum_range_succ']
  simp only [rate, Nat.cast_zero, div_zero, neg_zero, Real.exp_zero, sub_self, ite_self,
    add_zero, prediction, survive]

lemma vacancy_eq (k x : ℕ) : vacancyError (chains 0) (incoming k) (rate k) x =
    prediction (k+1) x - ((chains (k+1) x).card : ℝ) / x := by
  rw [pred_sum, chains_by_count, ← sub_div, ← sum_boole]
  unfold vacancyError
  rw [← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  by_cases h : incoming k x m = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

def CollisionEstimate (k : ℕ) : Prop :=
  ∃ r : ℕ → ℕ → ℕ,
    Tendsto (fun x : ℕ => (((chains 0 x).filter (fun m => incoming k x m ≠ r x m)).card : ℝ) / x)
      atTop (nhds 0) ∧
    ∀ j : ℕ, Tendsto (momentError (chains 0) r (rate k) j) atTop (nhds 0)

lemma vacancy_sparse {k : ℕ} (h : CollisionEstimate k) :
    Tendsto (vacancyError (chains 0) (incoming k) (rate k)) atTop (nhds 0) := by
  obtain ⟨r, he, hr⟩ := h
  have hA (x : ℕ) : (chains 0 x).card ≤ x+1 := by
    rw [chains]
    exact (Finset.card_filter_le _ _).trans_eq (card_range _)
  have hs := sieve_limit hA (rate_bound k) hr
  have hsub : Tendsto (fun x => vacancyError (chains 0) (incoming k) (rate k) x -
      vacancyError (chains 0) r (rate k) x) atTop (nhds 0) := by
    have hn := he.neg
    rw [neg_zero] at hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hn he ?_ ?_
    all_goals
      intro x
      have hle : |vacancyError (chains 0) (incoming k) (rate k) x -
          vacancyError (chains 0) r (rate k) x| ≤
          (((chains 0 x).filter (fun m => incoming k x m ≠ r x m)).card : ℝ) / x := by
        unfold vacancyError
        rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib, ← sum_boole]
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro m _
        rw [sub_sub_sub_cancel_right]
        by_cases hm : incoming k x m = r x m
        · simp [hm]
        · simp only [hm, ne_eq, not_false_eq_true, if_true]
          split <;> split <;> norm_num
      first | exact (abs_le.mp hle).1 | exact (abs_le.mp hle).2
  simpa only [sub_add_cancel, add_zero] using hsub.add hs

lemma layer_count (x : ℕ) : ((layer x).card : ℝ) =
    ((chains 3 x).card : ℝ) - ((chains 4 x).card : ℝ) := by
  have hs : chains 4 x ⊆ chains 3 x := chains_nested 3 x
  rw [layer, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]

lemma difference_formula (a b c d x : ℝ) :
    a - b / x - (c - d / x) = (d-b)/x - (c-a) := by ring

theorem density_of_collisions (h2 : CollisionEstimate 2) (h3 : CollisionEstimate 3) : H2 := by
  apply density_of_prediction
  have h := (vacancy_sparse h3).sub (vacancy_sparse h2)
  rw [sub_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [vacancy_eq 3 x, vacancy_eq 2 x, discrepancy, layer_count]
  exact difference_formula (prediction 4 x) (↑(chains 4 x).card) (prediction 3 x)
    (↑(chains 3 x).card) x

def RegularWeight (f : ℕ → ℝ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ j ∈ range T, ∃ c : ℝ,
    Tendsto (meanAt (fun i => if i%T = j then f i else 0)) atTop (nhds c)

noncomputable def arriving (f b : ℕ → ℝ) (x : ℕ) :=
  meanAt (fun i => if ((i+1:ℕ):ℝ) * b i ≤ x then f i else 0) x

noncomputable def inverseMean (f b : ℕ → ℝ) := meanAt (fun i => f i / b i)

lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c)) := by
  have hc' : 0 < c := by linarith
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd := hcast.atTop_div_const hc'
  have hs := hf.comp (tendsto_nat_floor_atTop.comp hd)
  have ht := hs.mul (tendsto_nat_floor_div_atTop.comp hd)
  rw [mul_one] at ht
  apply (ht.div_const c).congr'
  filter_upwards [(tendsto_nat_floor_atTop.comp hd).eventually (eventually_gt_atTop 0)]
    with x hx
  let y := ⌊(x:ℝ)/c⌋₊
  have hy : 0 < y := hx
  have hn : y ≤ x := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ (x:ℝ)/c)).trans
      (div_le_self (by positivity) hc)
  have hset : (range x).filter (fun i => ((i+1:ℕ):ℝ) * c ≤ x) = range y := by
    ext i
    have hi : i < y ↔ ((i+1:ℕ):ℝ) * c ≤ x := by
      change i+1 ≤ ⌊(x:ℝ)/c⌋₊ ↔ _
      rw [Nat.le_floor_iff (by positivity : 0 ≤ (x:ℝ)/c), le_div_iff₀ hc']
    rw [mem_filter, mem_range, mem_range, ← hi]
    exact and_iff_right_of_imp (fun h => h.trans_le hn)
  change meanAt f y * ((y : ℝ)/((x:ℝ)/c)) / c = _
  unfold arriving meanAt
  rw [← sum_filter, hset]
  have hx' : (0:ℝ) < x := by exact_mod_cast hy.trans_le hn
  have hy' : (0:ℝ) < y := by positivity
  field_simp

lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0) := by
  let g (j i : ℕ) := if i%T = j then f i else 0
  let H (j x : ℕ) := arriving (g j) (fun _ => b j) x - meanAt (g j) x / b j
  have hH (j : ℕ) (hj : j ∈ range T) : Tendsto (H j) atTop (nhds 0) := by
    obtain ⟨d, hd⟩ := hf T hT j hj
    simpa only [sub_self] using (constant_cutoff (hb j) hd).sub (hd.div_const (b j))
  have hh := tendsto_finsetSum (range T) hH
  rw [sum_const_zero] at hh
  apply hh.congr
  intro x
  simp only [H, arriving, inverseMean, meanAt, div_right_comm _ (x:ℝ) (b _)]
  rw [sum_sub_distrib]
  congr 1
  · rw [← sum_div, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
    · simp [g, hp.map_mod_nat i]
    · intro j _ hj
      simp [g, Ne.symm hj]
  · rw [← sum_div]
    congr 1
    simp_rw [sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
    · simp [g, hp.map_mod_nat i]
    · intro j _ hj
      simp [g, Ne.symm hj]

lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a := by
  have ha' : 0 < a := by linarith
  have hb' := ha'.trans_le hb
  rw [div_sub_div _ _ ha'.ne' hb'.ne', div_le_iff₀ (mul_pos ha' hb')]
  have ht' : t ≤ a*b := ht.trans (one_le_mul_of_one_le_of_one_le ha (ha.trans hb))
  nlinarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hb)]

noncomputable def deviation (t a v x : ℝ) := (if v*a ≤ x then t else 0) - t/a

lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a) := by
  unfold deviation
  have hi := inv_cost ha hb ht'
  have hm := mul_le_mul_of_nonneg_left hb hv
  split <;> split <;> linarith

lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x := by
  have hc : t/b ≤ t/a := div_le_div_of_nonneg_left ht (by linarith) hb
  have hi := inv_cost ha (show a ≤ a+δ by linarith) ht'
  have he := div_nonneg (sub_nonneg.mpr hb) hδ.le
  unfold deviation
  by_cases h : b ≤ a+δ
  · have hm := mul_le_mul_of_nonneg_left h hv
    split <;> split <;> linarith
  · have hl : 1 ≤ (b-a)/δ := (le_div_iff₀ hδ).mpr (by linarith)
    split <;> split <;> linarith

lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x := by
  have hx' : (0:ℝ) < x := by positivity
  have hlo := sum_le_sum (s := range x) fun i _ =>
    deviation_lower (x:ℝ) (ha i) (hb i) (hf i).1 (hf i).2
      (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ)) hδ
  have hup := sum_le_sum (s := range x) fun i _ =>
    deviation_upper (x:ℝ) (ha i) (hb i) (hf i).1 (hf i).2
      (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ))
  unfold arriving inverseMean meanAt
  simp only [deviation, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div] at hlo hup
  constructor
  · rw [div_right_comm _ (x:ℝ) δ, ← sub_div, div_sub' hx'.ne', ← sub_div, ← sub_div,
      div_le_div_iff_of_pos_right hx']
    simpa only [sum_sub_distrib] using hlo
  · rw [← sub_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hx']
    simpa only [sum_sub_distrib] using hup

def ApproxSlope (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → ℝ) (T : ℕ), 0 < T ∧ Function.Periodic a T ∧
    (∀ i, 1 ≤ a i) ∧ (∀ i, a i ≤ b i) ∧
    ∀ᶠ x in atTop, meanAt (fun i => b i - a i) x < ε

theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,T,hT,hp,ha,hb',herr⟩ := hb (min δ (δ*δ)) (by positivity)
  have h1 := periodic_transfer hf ha hT hp
  have h2 := periodic_transfer (b := fun i => a i + δ) hf (fun i => by
    simpa only using (show 1 ≤ a i + δ by linarith [ha i])) hT
    (fun i => by dsimp; rw [hp i])
  filter_upwards [h1.eventually_lt_const hδ, h2.eventually_const_lt (neg_lt_zero.mpr hδ),
    herr, eventually_gt_atTop 0] with x hhi hlo he hx
  obtain ⟨hl, hu⟩ := arrival_bounds ha hb' hf' hδ hx
  obtain ⟨h3, h4⟩ := lt_min_iff.mp he
  have h5 := (div_lt_iff₀ hδ).mpr h4
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hd : ε = 4*δ := by unfold δ; ring
  constructor <;> linarith

noncomputable def aliSlope (i : ℕ) : ℝ :=
  2 * (if Even (i+1) then (s (i+1) : ℝ) / (i+1:ℕ) else 1)

noncomputable def smallSlope (D i : ℕ) : ℝ :=
  2 * (if Even (i+1) then truncRatio D (i+1) else 1)

lemma slope_period {D : ℕ} (hD : 2 ≤ D) :
    Function.Periodic (smallSlope D) D.factorial := by
  intro i
  have h2 := Nat.dvd_factorial (by decide : 0 < 2) hD
  simp only [smallSlope, show i + D.factorial + 1 = i + 1 + D.factorial by omega,
    even_iff_two_dvd, ← Nat.dvd_add_iff_left h2, truncRatio_period]

lemma slope_le (D i : ℕ) : smallSlope D i ≤ aliSlope i := by
  unfold smallSlope aliSlope
  split
  · have h := truncRatio_mono (i+1) (Nat.le_add_right D (i+1))
    rw [truncRatio_full (x := D + (i+1)) (by omega) (by omega)] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · exact le_rfl

lemma slope_error {D x : ℕ} (hD : 2 ≤ D) (hx : D ≤ x) :
    meanAt (fun i => aliSlope i - smallSlope D i) x ≤
      2 * ∑ d ∈ Ico (D+1) (x+1), 1/(d:ℝ)^2 := by
  have hLip : Lip id 1 := by intro a b _ _; simp
  have h := mean_error zero_le_one hLip hD hx
  rw [one_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by norm_num))
  unfold meanAt
  rw [← sub_div, ← sum_sub_distrib, ← mul_div_assoc, mul_sum]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [aliSlope, smallSlope, obs, id_eq,
    truncRatio_full (Nat.succ_pos i) (mem_range.mp hi)]
  split <;> ring

lemma ali_approx : ApproxSlope aliSlope := by
  intro ε hε
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε/2) (by positivity)
  let D := N + 2
  have hD : 2 ≤ D := by omega
  refine ⟨smallSlope D, D.factorial, Nat.factorial_pos D, slope_period hD, ?_, slope_le D, ?_⟩
  · intro i
    unfold smallSlope
    split
    next he => linarith [truncRatio_lower hD he]
    next => norm_num
  filter_upwards [eventually_ge_atTop D] with x hx
  have h := hN (x+1) (by omega) (D+1) (by omega)
  rw [Real.dist_eq] at h
  refine lt_of_le_of_lt (slope_error hD hx) ?_
  rw [sum_Ico_eq_sub _ (by omega)]
  linarith [(le_abs_self _).trans_lt h]

theorem aliquot_transfer {f : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Tendsto (fun x => arriving f aliSlope x - inverseMean f aliSlope x) atTop (nhds 0) :=
  weight_transfer hf hf' ali_approx

open Finset

lemma even_to_odd {n : ℕ} (he : Even n) (ho : Odd (s n)) :
    ∃ t, n = t*t ∨ n = 2*(t*t) := by
  by_cases h0 : n = 0
  · exact ⟨0, Or.inl h0⟩
  obtain ⟨k,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h0
  have hs : Odd (∑ d ∈ (2^k*v).divisors, d) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ho.add_even he
  rw [((Nat.coprime_two_left.mpr hv).pow_left k).sum_divisors_mul] at hs
  have he' : Even (s v) := by
    by_contra hn
    have hv' : Even (∑ d ∈ v.divisors, d) := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      exact (Nat.not_even_iff_odd.mp hn).add_odd hv
    exact (Nat.not_even_iff_odd.mpr hs) (hv'.mul_left _)
  obtain ⟨t, rfl⟩ := odd_to_even hv he'
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a,rfl⟩
  · refine ⟨2^a*t, Or.inl ?_⟩
    rw [pow_add]; ring
  · refine ⟨2^a*t, Or.inr ?_⟩
    rw [pow_add, two_mul, pow_add]; ring

def exits (x : ℕ) :=
  (range (x+1)).filter (fun n => Even n ∧ ¬Even (s n))

lemma exits_le (x : ℕ) : (exits x).card ≤ 2 * (x.sqrt + 1) := by
  let S := range (x.sqrt+1)
  let A := S.image (fun t => t*t)
  let B := S.image (fun t => 2*(t*t))
  have hs : exits x ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hx, he, ho⟩ := mem_filter.mp hn
    have hnx := Nat.le_of_lt_succ (mem_range.mp hx)
    obtain ⟨t, ht⟩ := even_to_odd he (Nat.not_even_iff_odd.mp ho)
    have ht' : t ∈ S := mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega)))
    rcases ht with h|h
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨t,ht',h.symm⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨t,ht',h.symm⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [two_mul, ← card_range (x.sqrt+1)]
  exact Nat.add_le_add card_image_le card_image_le

lemma exits_zero : Tendsto (fun x : ℕ => ((exits x).card : ℝ) / x) atTop (nhds 0) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m*m)] with x hx
    exact Nat.le_sqrt.mpr hx
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp ht).const_div_atTop 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 1)] with x hx hx'
  have h1 : (1:ℝ) ≤ x.sqrt := by exact_mod_cast hx'
  have h2 : (x.sqrt:ℝ) * x.sqrt ≤ x := by exact_mod_cast Nat.sqrt_le x
  have h3 : ((exits x).card:ℝ) ≤ 2 * (x.sqrt + 1:ℝ) := by exact_mod_cast exits_le x
  change ((exits x).card:ℝ) / x ≤ 4 / x.sqrt
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

lemma chains_cutoff (k x z m : ℕ) (hx : m ≤ x) (hz : m ≤ z) :
    m ∈ chains k x ↔ m ∈ chains k z := by
  induction k generalizing x z m with
  | zero => simp [mem_chains_zero, hx, hz]
  | succ k ih =>
    rw [mem_chains_succ, mem_chains_succ]
    constructor
    · rintro ⟨_, he, y, hy, rfl⟩
      have hy' := chains_sub k (2*x) hy
      exact ⟨hz, he, y, (ih _ _ y hy'.1 ((even_bound hy'.2.1).trans
        (Nat.mul_le_mul_left 2 hz))).mp hy, rfl⟩
    · rintro ⟨_, he, y, hy, rfl⟩
      have hy' := chains_sub k (2*z) hy
      exact ⟨hx, he, y, (ih _ _ y hy'.1 ((even_bound hy'.2.1).trans
        (Nat.mul_le_mul_left 2 hx))).mp hy, rfl⟩

noncomputable def mark (k i : ℕ) : ℝ := if i+1 ∈ chains k (i+1) then 1 else 0

def sources (k x : ℕ) : Finset ℕ :=
  (chains k (2*x)).filter fun y => 0 < y ∧ s y ≤ x

def edgeSources (k x : ℕ) : Finset ℕ :=
  (chains k (2*x)).filter fun y => s y ∈ chains 0 x

lemma arrival_sources (k x : ℕ) :
    2 * arriving (mark k) aliSlope (2*x) = ((sources k x).card:ℝ) / x := by
  let A := (range (2*x)).filter fun i => i+1 ∈ chains k (i+1) ∧ s (i+1) ≤ x
  have hcard : A.card = (sources k x).card := by
    apply card_bij (fun i _ => i+1)
    · intro i hi
      obtain ⟨h, hmem, hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(chains_cutoff k (i+1) (2*x) (i+1) le_rfl
        (mem_range.mp h)).mp hmem, Nat.succ_pos i, hl⟩
    · intro i _ j _ heq
      omega
    · intro y hy
      obtain ⟨hc,hp,hl⟩ := mem_filter.mp hy
      have hx := (chains_sub k (2*x) hc).1
      cases y with
      | zero => omega
      | succ i =>
        exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hx,
          (chains_cutoff _ _ _ _ hx le_rfl).mp hc, hl⟩, rfl⟩
  have hs : (∑ i ∈ range (2*x),
      if ((i+1:ℕ):ℝ) * aliSlope i ≤ ((2*x:ℕ):ℝ) then mark k i else 0) = (A.card : ℝ) := by
    unfold A
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases hi : i+1 ∈ chains k (i+1)
    · have he := (chains_sub _ _ hi).2.1
      have hmul : ((i+1:ℕ):ℝ) * aliSlope i = ((2*s (i+1):ℕ):ℝ) := by
        rw [aliSlope, if_pos he, Nat.cast_mul, Nat.cast_ofNat]
        have hp : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
        field_simp
      simp only [hmul, Nat.cast_le, mark, hi, if_true, true_and]
      simp only [show 2*s (i+1) ≤ 2*x ↔ s (i+1) ≤ x by omega]
    · simp [mark, hi]
  unfold arriving meanAt
  rw [hs, hcard, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

lemma count_incoming (k x : ℕ) :
    (∑ m ∈ chains 0 x, (incoming k x m : ℝ)) = ((edgeSources k x).card : ℝ) := by
  simpa [incoming, edgeSources] using
    sum_fiberwise_eq_sum_filter (chains k (2*x)) (chains 0 x) s (fun _ => (1:ℝ))

lemma source_error (k x : ℕ) :
    |((sources k x).card:ℝ) - (edgeSources k x).card| ≤ (exits (2*x)).card + 1 := by
  have h1 : sources k x ⊆ edgeSources k x ∪ exits (2*x) := by
    intro y hy
    obtain ⟨hc, _, hl⟩ := mem_filter.mp hy
    have h := chains_sub _ _ hc
    by_cases he : Even (s y)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc, mem_chains_zero.mpr ⟨hl, he⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le h.1), h.2.1, he⟩)
  have h2 : edgeSources k x ⊆ sources k x ∪ {0} := by
    intro y hy
    obtain ⟨hc, hy'⟩ := mem_filter.mp hy
    by_cases h : y = 0
    · exact mem_union_right _ (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hc, Nat.pos_of_ne_zero h, (mem_chains_zero.mp hy').1⟩)
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_singleton] at h4
  rify at h3 h4
  have h5 : (0:ℝ) ≤ (exits (2*x)).card := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma twice_top : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun x => by simp; omega) tendsto_id

noncomputable def totalIncoming (k x : ℕ) : ℝ :=
  (∑ m ∈ chains 0 x, (incoming k x m : ℝ)) / x

lemma total_arrival (k : ℕ) :
    Tendsto (fun x : ℕ => totalIncoming k x - 2 * arriving (mark k) aliSlope (2*x))
      atTop (nhds 0) := by
  have h := ((exits_zero.comp twice_top).const_mul (2:ℝ)).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [mul_zero, add_zero] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop 0] with x hx hx'
  rw [Real.dist_eq, sub_zero, arrival_sources, totalIncoming, count_incoming,
    abs_sub_comm, ← sub_div, abs_div, Nat.abs_cast]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (source_error k x) (by positivity)) ?_
  apply lt_of_eq_of_lt _ hx
  rw [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  have : (0:ℝ) < x := by positivity
  field_simp

theorem incoming_transfer {k : ℕ} (hf : RegularWeight (mark k)) :
    Tendsto (fun x => totalIncoming k x - 2 * inverseMean (mark k) aliSlope (2*x))
      atTop (nhds 0) := by
  have hb (i) : 0 ≤ mark k i ∧ mark k i ≤ 1 := by
    unfold mark
    split <;> norm_num
  have ht := (total_arrival k).add (((aliquot_transfer hf hb).comp twice_top).const_mul (2:ℝ))
  rw [mul_zero, add_zero] at ht
  apply ht.congr
  intro x
  simp only [Function.comp_apply]
  ring

lemma regular_mark_zero : RegularWeight (mark 0) := by
  intro T hT j _
  refine ⟨_, periodic_mean _ (show 0 < 2*T by omega) ?_⟩
  intro i
  have hmod : (i + 2*T)%T = i%T := by rw [Nat.add_mul_mod_self_right]
  have he : Even (i + 2*T + 1) ↔ Even (i+1) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  simp only [hmod, mark, mem_chains_zero, le_refl, true_and, he]

noncomputable def expectedMass (k x : ℕ) : ℝ :=
  (∑ m ∈ chains 0 x, rate k m) / x

lemma expected_limit (k : ℕ) : ∃ d, Tendsto (expectedMass k) atTop (nhds d) := by
  obtain ⟨K,hK,hF⟩ := survive_lip k
  let F := fun a => survive k a / a
  have hl : Lip F (2*K + 4) := by
    intro a b ha hb
    have ha' : 0 < a := by linarith
    have h2 := survive_range k hb
    have h3 : |1/a| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ ha']; linarith
    calc
      _ = |(survive k a - survive k b) * (1/a) + survive k b * (1/a - 1/b)| := by
        unfold F
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (K * |a-b|) * 2 + 1 * (4 * |a-b|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg h2.1]
        exact add_le_add (mul_le_mul (hF _ _ ha hb) h3 (abs_nonneg _) (by positivity))
          (mul_le_mul h2.2 (inv_lip ha hb) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  obtain ⟨d, hd⟩ := mean_converges (by positivity) hl
  refine ⟨d, hd.congr ?_⟩
  intro x
  rw [expectedMass, chains, sum_filter, sum_range_succ', meanAt]
  have hz : rate k 0 = 0 := by simp [rate]
  simp only [hz, ite_self, add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [obs, truncRatio_full (Nat.succ_pos i) (mem_range.mp hi), F, rate]

lemma inverse_zero (x : ℕ) : 2 * inverseMean (mark 0) aliSlope x = expectedMass 0 x := by
  rw [expectedMass, chains, sum_filter, sum_range_succ', inverseMean, meanAt,
    ← mul_div_assoc, mul_sum]
  have hz : rate 0 0 = 0 := by simp [rate]
  simp only [hz, ite_self, add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases he : Even (i+1)
  · simp only [mark, mem_chains_zero, le_refl, he, and_self, if_true, aliSlope, rate, survive]
    rw [← mul_div_assoc, mul_one, ← mul_one (2:ℝ)]
    ring
  · simp [aliSlope, mark, mem_chains_zero, he]

lemma moment_one (k x : ℕ) :
    momentError (chains 0) (incoming k) (rate k) 1 x =
      totalIncoming k x - expectedMass k x := by
  simp only [momentError, defect, Nat.choose_one_right, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, sum_sub_distrib, sub_div, totalIncoming, expectedMass]

theorem first_moment :
    Tendsto (momentError (chains 0) (incoming 0) (rate 0) 1) atTop (nhds 0) := by
  obtain ⟨d, hd⟩ := expected_limit 0
  have ht := (incoming_transfer regular_mark_zero).add ((hd.comp twice_top).sub hd)
  rw [sub_self, add_zero] at ht
  apply ht.congr
  intro x
  simp only [Function.comp_apply, inverse_zero, moment_one]
  ring

open Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c5a70afa55747a328a8be5cb3ac010dc9b565b7/proofs/oeis-a346509.lean#L9-L101 (via LTS Wiki)
private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0) := by
  intro hs
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0
  have hq_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (2 * (q.totient : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : ∑' n, f n - ε < ∑' n, f n))).exists
  have htail : ∑' n, f (n + N) < ε := by have := hs.sum_add_tsum_nat_add N; linarith
  have hnp_sum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let B_N : ℝ := ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt.residueClass a n
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) 2, (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ C_np + B_N + ε / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hsum_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx1)
    let g_np : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
    let g_p : ℕ → ℝ := fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x
    have hgnp_le : ∀ n, g_np n ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) := by
      intro n; dsimp only [g_np]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hx1.le
    have hgnp_sum : Summable g_np := hnp_sum.of_nonneg_of_le (fun n => by
      dsimp only [g_np]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity) hgnp_le
    have hgp_sum : Summable g_p := hsum_all.of_nonneg_of_le
      (fun n => by dsimp only [g_p]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity)
      (fun n => div_le_div_of_nonneg_right (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
    have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x = (∑' n, g_np n) + (∑' n, g_p n) := by
      rw [← hgnp_sum.tsum_add hgp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [g_np, g_p]; rw [← add_div]; split_ifs <;> simp
    have h1 : ∑' n, g_np n ≤ C_np := hgnp_sum.tsum_le_tsum hgnp_le hnp_sum
    have h2 : ∑' n, g_p n = (∑ n ∈ Finset.range N, g_p n) + ∑' n, g_p (n + N) := (hgp_sum.sum_add_tsum_nat_add N).symm
    have h2a : ∑ n ∈ Finset.range N, g_p n ≤ B_N := Finset.sum_le_sum fun n _ => by
      dsimp only [g_p]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ArithmeticFunction.vonMangoldt.residueClass_apply_zero]
      · have hnn := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        split_ifs
        · exact div_le_self hnn (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
        · rw [zero_div]; exact hnn
    have h2b_le : ∀ n, g_p (n + N) ≤ (x - 1)⁻¹ * f (n + N) := fun n => by
      dsimp only [g_p, f]
      by_cases hpr : (n + N).Prime
      · by_cases hmod : ((n + N : ℕ) : ZMod q) = a
        · rw [if_pos hpr, if_pos ⟨hpr, hmod⟩]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = Real.log (n + N : ℕ) := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hmod, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          rw [hrc]
          have hm : (0 : ℝ) < (n + N : ℕ) := by exact_mod_cast hpr.pos
          have hlog : (x - 1) * Real.log (n + N : ℕ) ≤ ((n + N : ℕ) : ℝ) ^ (x - 1) := by
            rw [← Real.log_rpow hm]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm (x - 1))]
          have hrpow : ((n + N : ℕ) : ℝ) ^ x = ((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ) := by
            conv_lhs => rw [show x = (x - 1) + 1 by ring]
            rw [Real.rpow_add hm, Real.rpow_one]
          rw [hrpow, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (((n + N : ℕ) : ℝ)⁻¹ * (((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ))) = ((n + N : ℕ) : ℝ) ^ (x - 1) := by field_simp
          linarith
        · rw [if_pos hpr, if_neg (fun h => hmod h.2), mul_zero]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = 0 := by
            rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem]; simpa using hmod
          rw [hrc, zero_div]
      · rw [if_neg hpr, if_neg (fun h => hpr h.1), zero_div, mul_zero]
    have h2b : ∑' n, g_p (n + N) ≤ ε / (x - 1) := by
      have hs_tail : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).mpr hs
      have hgp_tail : Summable (fun n => g_p (n + N)) := (summable_nat_add_iff N).mpr hgp_sum
      calc ∑' n, g_p (n + N) ≤ ∑' n, (x - 1)⁻¹ * f (n + N) := hgp_tail.tsum_le_tsum h2b_le (hs_tail.mul_left _)
        _ = (x - 1)⁻¹ * ∑' n, f (n + N) := tsum_mul_left
        _ ≤ (x - 1)⁻¹ * ε := mul_le_mul_of_nonneg_left htail.le (by positivity)
        _ = ε / (x - 1) := by rw [div_eq_inv_mul]
    have hlow := hC hx
    linarith
  let K : ℝ := max 1 (C + C_np + B_N)
  have hK : 1 ≤ K := le_max_left _ _
  let x0 : ℝ := 1 + min 1 (ε / (2 * K))
  have hx0 : x0 ∈ Set.Ioc (1 : ℝ) 2 := ⟨by dsimp only [x0]; linarith [lt_min one_pos (show 0 < ε / (2 * K) by positivity)],
    by dsimp only [x0]; linarith [min_le_left (1 : ℝ) (ε / (2 * K))]⟩
  have hb := hbound x0 hx0
  have hsub : (q.totient : ℝ)⁻¹ - ε = ε := by dsimp only [ε]; field_simp; ring
  have hpos : 0 < x0 - 1 := sub_pos.mpr hx0.1
  have hle : x0 - 1 ≤ ε / (2 * K) := by rw [show x0 - 1 = min 1 (ε / (2 * K)) by dsimp only [x0]; ring]; exact min_le_right _ _
  have h1 : ε / (x0 - 1) ≤ K := by
    have : (q.totient : ℝ)⁻¹ / (x0 - 1) - ε / (x0 - 1) ≤ C + C_np + B_N := by linarith
    rw [← sub_div, hsub] at this
    exact this.trans (le_max_right _ _)
  have h2 : 2 * K ≤ ε / (x0 - 1) := (le_div_iff₀ hpos).mpr (by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * K by positivity)).mp hle; linarith)
  linarith

lemma large_prime_set (T : ℕ) (hT : 0 < T) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1) ∧ C < ∑ p ∈ P, (1:ℝ)/p := by
  have : NeZero T := ⟨hT.ne'⟩
  let f (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod T) = -1 then 1/n else 0
  have hns : ¬ Summable f := not_summable_prime_recip_mod (isUnit_one.neg)
  have ht : Tendsto (fun N => ∑ n ∈ range N, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => by unfold f; split <;> positivity)).mp hns
  obtain ⟨N,hN⟩ := (ht.eventually_gt_atTop C).exists
  refine ⟨(range N).filter (fun p => p.Prime ∧ (p:ZMod T) = -1), ?_, ?_⟩
  · intro p hp
    obtain ⟨_, hpr, he⟩ := mem_filter.mp hp
    exact ⟨hpr, (ZMod.natCast_eq_zero_iff _ _).mp (by simp [he])⟩
  · rw [sum_filter]
    exact hN
noncomputable def dvdInd (p i : ℕ) : ℝ := if p ∣ i+1 then 1 else 0

lemma dvmean {p : ℕ} (hp : 0 < p) :
    Tendsto (meanAt (dvdInd p)) atTop (nhds (1/(p:ℝ))) := by
  have hp' : (0:ℝ) < p := by positivity
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hp'
  apply ((tendsto_nat_floor_div_atTop.comp hd).div_const (p:ℝ)).congr
  intro x
  unfold meanAt dvdInd
  rw [sum_boole, Nat.card_multiples, Function.comp_apply, Nat.floor_div_natCast,
    Nat.floor_natCast, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ hp'.ne']

lemma dvprod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (meanAt (fun i => dvdInd p i * dvdInd q i)) atTop
      (nhds (if p = q then 1 / (p:ℝ) else 1 / (p:ℝ) * (1/q))) := by
  by_cases h : p = q
  · subst q
    rw [if_pos rfl]
    apply (dvmean hp.pos).congr
    intro x
    unfold meanAt
    congr 1
    apply sum_congr rfl
    intro i _
    unfold dvdInd
    split <;> simp_all
  rw [if_neg h, div_mul_div_comm, mul_one, ← Nat.cast_mul]
  have hc := (Nat.coprime_primes hp hq).mpr h
  apply (dvmean (Nat.mul_pos hp.pos hq.pos)).congr
  intro x
  unfold meanAt
  congr 1
  apply sum_congr rfl
  intro i _
  have hh : p*q ∣ i+1 ↔ p ∣ i+1 ∧ q ∣ i+1 := by
    exact ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [dvdInd, hh, ite_mul, one_mul, zero_mul, ite_and]

noncomputable def numP (P : Finset ℕ) (i : ℕ) := ∑ p ∈ P, dvdInd p i

noncomputable def massP (P : Finset ℕ) := ∑ p ∈ P, (1:ℝ) / p

lemma mean_sum {P : Finset ℕ} {f : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (h : ∀ p ∈ P, Tendsto (meanAt (f p)) atTop (nhds (d p))) :
    Tendsto (meanAt (fun i => ∑ p ∈ P, f p i)) atTop (nhds (∑ p ∈ P, d p)) := by
  apply (tendsto_finsetSum P h).congr
  intro x
  unfold meanAt
  rw [← sum_div, sum_comm]

noncomputable def secondP (P : Finset ℕ) :=
  ∑ p ∈ P, ∑ q ∈ P, if p = q then 1/(p:ℝ) else 1/(p:ℝ)*(1/q)

lemma mean_sq {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (fun i => (numP P i)^2)) atTop (nhds (secondP P)) := by
  have he (i : ℕ) : numP P i ^ 2 = ∑ p ∈ P, ∑ q ∈ P, dvdInd p i * dvdInd q i := by
    unfold numP
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  unfold secondP
  refine mean_sum (f := fun p i => ∑ q ∈ P, dvdInd p i * dvdInd q i) ?_
  intro p h
  refine mean_sum (f := fun q i => dvdInd p i * dvdInd q i) ?_
  exact fun q g => dvprod (hp p h) (hp q g)

lemma second_le (P : Finset ℕ) : secondP P ≤ massP P ^ 2 + massP P := by
  unfold secondP massP
  rw [pow_two, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  have he : (1:ℝ)/p = ∑ q ∈ P, if p = q then (1:ℝ)/p else 0 := by simp [hp]
  conv_rhs => rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_add_of_nonneg_left (by positivity)
  · simp

noncomputable def penalty (P : Finset ℕ) (i : ℕ) :=
  (numP P i - massP P)^2 + 2 * massP P * ∑ p ∈ P, dvdInd (p*p) i

lemma mean_penalty {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (meanAt (penalty P)) atTop
      (nhds (secondP P - 2*massP P * massP P + massP P^2 +
        2*massP P * ∑ p ∈ P, 1/(p:ℝ)^2)) := by
  have h1 : Tendsto (meanAt (numP P)) atTop (nhds (massP P)) :=
    mean_sum (f := dvdInd) (fun p h => dvmean (hp _ h).pos)
  have h2 : Tendsto (meanAt (fun i => ∑ p ∈ P, dvdInd (p*p) i)) atTop
      (nhds (∑ p ∈ P, 1/(p:ℝ)^2)) := by
    apply mean_sum (f := fun p => dvdInd (p*p))
    intro p h
    simpa only [Nat.cast_mul, pow_two] using dvmean (Nat.mul_pos (hp p h).pos (hp p h).pos)
  have hh := (((mean_sq hp).sub (h1.const_mul (2*massP P))).add
    (tendsto_const_nhds (x := massP P ^ 2))).add (h2.const_mul (2*massP P))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx' : (0:ℝ) < x := by positivity
  unfold meanAt penalty
  have he (u v : ℝ) : (u-v)^2 = u^2 - 2*v*u + v^2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  field_simp

def sig (n : ℕ) := ∑ d ∈ n.divisors, d

lemma prime_square_forced {p n T : ℕ} (hp : Nat.Prime p) (ht : T ∣ p+1)
    (hn : ¬ T ∣ sig n) (hd : p ∣ n) : p*p ∣ n := by
  obtain ⟨v, rfl⟩ := hd
  by_cases hv : p ∣ v
  · exact mul_dvd_mul_left _ hv
  exfalso
  apply hn
  unfold sig
  rw [(hp.coprime_iff_not_dvd.mpr hv).sum_divisors_mul, hp.divisors]
  rw [sum_insert (by simp [hp.ne_one.symm]), sum_singleton, Nat.add_comm 1 p]
  exact dvd_mul_of_dvd_left ht _

noncomputable def badMod (T i : ℕ) : ℝ := if T ∣ sig (i+1) then 0 else 1

lemma penalty_le {P : Finset ℕ} {T : ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ T ∣ p+1)
    (x : ℕ) : massP P ^ 2 * meanAt (badMod T) x ≤ meanAt (penalty P) x := by
  unfold meanAt
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have hm : 0 ≤ massP P := by unfold massP; positivity
  unfold badMod penalty
  split
  next =>
    have hs : 0 ≤ ∑ p ∈ P, dvdInd (p*p) i := sum_nonneg fun p _ => by
      unfold dvdInd; split <;> norm_num
    rw [mul_zero]
    positivity
  next hn =>
    have h : numP P i = ∑ p ∈ P, dvdInd (p*p) i := by
      unfold numP
      apply sum_congr rfl
      intro p hp
      have he : p ∣ i+1 ↔ p*p ∣ i+1 :=
        ⟨prime_square_forced (hP p hp).1 (hP p hp).2 hn, fun h => (dvd_mul_right p p).trans h⟩
      simp only [dvdInd, he]
    rw [← h, mul_one]
    nlinarith [sq_nonneg (numP P i)]

theorem mod_sparse (T : ℕ) (hT : 0 < T) :
    Tendsto (meanAt (badMod T)) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    refine Eventually.of_forall fun x => ha.trans_le ?_
    unfold meanAt
    exact div_nonneg (sum_nonneg fun i _ => by unfold badMod; split <;> norm_num) (by positivity)
  intro ε hε
  let S := ∑' n : ℕ, 1/(n:ℝ)^2
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hs0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  obtain ⟨P,hP,hbig⟩ := large_prime_set T hT ((1 + 2*S)/ε)
  change (1+2*S)/ε < massP P at hbig
  have hm : 0 < massP P := lt_trans (by positivity) hbig
  have hc : (∑ p ∈ P, 1/(p:ℝ)^2) ≤ S := hs.sum_le_tsum P (fun _ _ => by positivity)
  have hlim := mean_penalty (P := P) (fun p h => (hP p h).1)
  have hup : secondP P - 2*massP P * massP P + massP P^2 +
      2*massP P * (∑ p ∈ P, 1/(p:ℝ)^2) < massP P ^ 2 * ε := by
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hbig) hm
    nlinarith [second_le P, mul_le_mul_of_nonneg_left hc hm.le]
  filter_upwards [hlim.eventually_lt_const hup] with x hx
  exact lt_of_mul_lt_mul_left ((penalty_le hP x).trans_lt hx) (by positivity)

def Converges (g : ℕ → ℝ) : Prop := ∃ d, Tendsto g atTop (nhds d)

lemma converges_approx {g : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ z : ℕ → ℝ, Converges z ∧ ∀ᶠ x in atTop, |g x - z x| < ε) : Converges g := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨z,⟨d,hd⟩,he'⟩ := h (ε/3) he
  obtain ⟨N,hN⟩ := eventually_atTop.1 he'
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq (ε/3) he
  refine ⟨N+M, fun m hm n hn => ?_⟩
  have h1 := hN m (by omega)
  have h2 := hN n (by omega)
  have h3 := hM m (by omega) n (by omega)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith

lemma periodic_weight {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    Converges (meanAt (fun i => f i * w i)) := by
  classical
  choose! c hc using hf T hT
  refine ⟨_, (tendsto_finsetSum (range T) (fun j hj => (hc j hj).mul_const (w j))).congr ?_⟩
  intro x
  simp only [meanAt, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
  · simp [hp.map_mod_nat i]
  · intro j _ h
    simp [Ne.symm h]

lemma regular_mul {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    RegularWeight (fun i => f i * w i) := by
  intro M hM j _
  let v (i : ℕ) := if i%M = j then w i else 0
  have hv : Function.Periodic v (M*T) := by
    intro i
    have hper : w (i+M*T) = w i := by simpa using hp.nat_mul M i
    simp [v, Nat.add_mul_mod_self_left, hper]
  simpa only [Converges, v, mul_ite, mul_zero] using periodic_weight hf (Nat.mul_pos hM hT) hv

lemma inv_mean_limit {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Converges (inverseMean f b) := by
  apply converges_approx
  intro ε hε
  obtain ⟨a,T,hT,hp,ha,hab,he⟩ := hb ε hε
  have hw : Function.Periodic (fun i => (a i)⁻¹) T := fun i => by simp [hp i]
  refine ⟨inverseMean f a, ?_, ?_⟩
  · simpa only [inverseMean, div_eq_mul_inv] using periodic_weight hf hT hw
  filter_upwards [he] with x hx
  rw [abs_sub_comm]
  unfold inverseMean meanAt
  rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hx
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have hle := div_le_div_of_nonneg_left (hf' i).1 (by linarith [ha i] : 0 < a i) (hab i)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact inv_cost (ha i) (hab i) (hf' i).2

lemma regular_close {f g h : ℕ → ℝ} (hf : RegularWeight f)
    (hh : Tendsto (meanAt h) atTop (nhds 0)) (he : ∀ i, |g i - f i| ≤ h i) :
    RegularWeight g := by
  intro T hT j hj
  obtain ⟨c,hc⟩ := hf T hT j hj
  have hz : Tendsto (fun x => meanAt (fun i => if i%T = j then g i else 0) x -
      meanAt (fun i => if i%T = j then f i else 0) x) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hh.eventually_lt_const hε] with x hx
    rw [Real.dist_eq, sub_zero]
    unfold meanAt at hx ⊢
    rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hx
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    split
    · exact he i
    · rw [sub_self, abs_zero]
      exact (abs_nonneg _).trans (he i)
  exact ⟨c, by simpa only [sub_add_cancel, zero_add] using hz.add hc⟩

noncomputable def mask (T j y : ℕ) : ℝ :=
  if 0 < y ∧ Even y ∧ (y-1)%T = j then 1 else 0

noncomputable def edgeWeight (k T j i : ℕ) := mark k i * mask T j (s (i+1))

lemma edge_regular {k T j : ℕ} (hreg : RegularWeight (mark k))
    (hT : 0 < T) (hj : j < T) : RegularWeight (edgeWeight k T j) := by
  let w (i : ℕ) : ℝ := if T ∣ j+1+(i+1) then 1 else 0
  have hw : Function.Periodic w T := by
    intro i
    simp only [w, show j+1+(i+T+1) = j+1+(i+1)+T by omega,
      ← Nat.dvd_add_iff_left (dvd_refl T)]
  apply regular_close (regular_mul hreg hT hw) (mod_sparse (2*T) (by omega))
  intro i
  by_cases hc : i+1 ∈ chains k (i+1)
  case neg =>
    simp only [edgeWeight, mark, if_neg hc, zero_mul, sub_zero, abs_zero, badMod]
    split <;> norm_num
  have he := (chains_sub _ _ hc).2.1
  have hp : 0 < s (i+1) := by have := even_bound he; omega
  unfold badMod
  split
  next hh =>
    have hsig : 2*T ∣ s (i+1) + (i+1) := by
      unfold sig at hh
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh
      exact hh
    have he' : Even (s (i+1)) := by
      have h2 := (dvd_mul_right 2 T).trans hsig
      rw [even_iff_two_dvd] at he ⊢
      exact (Nat.dvd_add_iff_left he).mpr h2
    have hz := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left T 2).trans hsig)
    have hiff : (s (i+1)-1)%T = j ↔ T ∣ j+1+(i+1) := by
      rw [← Nat.modEq_zero_iff_dvd]
      constructor
      · intro h
        have hh : Nat.ModEq T (s (i+1)-1) j := by
          rw [Nat.ModEq, h, Nat.mod_eq_of_lt hj]
        have hh' := (hh.add_right 1).add_right (i+1)
        rw [Nat.sub_add_cancel hp] at hh'
        exact hh'.symm.trans hz
      · intro h
        have hh := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (i+1)) (hz.trans h.symm)
        rw [← Nat.sub_add_cancel hp] at hh
        have h' := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hh
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hj] at h'
    simp only [edgeWeight, mask, hp, he', true_and, hiff, w, sub_self, abs_zero, le_refl]
  next =>
    simp only [edgeWeight, mark, if_pos hc, one_mul, mask, w]
    split <;> split <;> norm_num

lemma sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
    ∑ y ∈ chains k x, g y = ∑ i ∈ range x, mark k i * g (i+1) := by
  have he : chains k x = (range (x+1)).filter (fun y => y ∈ chains k y) := by
    ext y
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · intro h
      have hy := (chains_sub _ _ h).1
      exact ⟨hy, (chains_cutoff _ _ _ _ hy le_rfl).mp h⟩
    · rintro ⟨hy,h⟩
      exact (chains_cutoff _ _ _ _ hy le_rfl).mpr h
  rw [he, sum_filter, sum_range_succ']
  simp only [hg, ite_self, add_zero, mark, ite_mul, one_mul, zero_mul]

noncomputable def rowMean (T j x : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ m ∈ chains 0 x, g m * mask T j m) / x

lemma edge_identity (k T j x : ℕ) :
    rowMean T j x (incoming k x ·) =
      2 * arriving (edgeWeight k T j) aliSlope (2*x) := by
  have he : ∑ m ∈ chains 0 x, (incoming k x m : ℝ) * mask T j m =
      ∑ y ∈ (chains k (2*x)).filter (fun y => s y ∈ chains 0 x), mask T j (s y) := by
    rw [← sum_fiberwise_eq_sum_filter]
    apply sum_congr rfl
    intro m _
    rw [← nsmul_eq_mul, incoming, ← sum_const]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  unfold rowMean arriving meanAt
  rw [he, sum_filter, sum_by_mark k (2*x) _ (by simp [s, mask]), Nat.cast_mul,
    Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i+1 ∈ chains k (i+1)
  · have hev := (chains_sub _ _ hi).2.1
    have hmul : ((i+1:ℕ):ℝ) * aliSlope i = ((2*s (i+1):ℕ):ℝ) := by
      rw [aliSlope, if_pos hev, Nat.cast_mul, Nat.cast_ofNat]
      have hp : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
      field_simp
    simp only [edgeWeight, mark, if_pos hi, one_mul, hmul, Nat.cast_mul, Nat.cast_ofNat,
      mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), Nat.cast_le, mem_chains_zero]
    by_cases h : Even (s (i+1))
    · simp [h]
    · simp [h,mask]
  · simp [edgeWeight, mark, hi]

lemma edge_limit {k T j : ℕ} (hreg : RegularWeight (mark k)) (hT : 0 < T) (hj : j < T) :
    Converges (fun x => rowMean T j x (incoming k x ·)) := by
  have hw := edge_regular hreg hT hj
  have hb (i : ℕ) : 0 ≤ edgeWeight k T j i ∧ edgeWeight k T j i ≤ 1 := by
    unfold edgeWeight mark mask
    split <;> split <;> norm_num
  obtain ⟨d,hd⟩ := inv_mean_limit hw hb ali_approx
  have ht := (aliquot_transfer hw hb).add hd
  simp only [sub_add_cancel, zero_add] at ht
  refine ⟨2*d, ((ht.comp twice_top).const_mul (2:ℝ)).congr ?_⟩
  intro x
  exact (edge_identity k T j x).symm

def excess (k x m : ℕ) : ℕ := incoming k x m - 1

def ExcessLimits (k : ℕ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ j < T,
    Converges (fun x => rowMean T j x (excess k x ·))

lemma row_identity (k T j x : ℕ) :
    meanAt (fun i => if i%T = j then mark (k+1) i else 0) x =
      rowMean T j x (incoming k x ·) - rowMean T j x (excess k x ·) := by
  have hc : ∑ y ∈ chains (k+1) x, mask T j y =
      ∑ i ∈ range x, if i%T = j then mark (k+1) i else 0 := by
    rw [sum_by_mark _ _ _ (by simp [mask])]
    apply sum_congr rfl
    intro i _
    by_cases hi : i+1 ∈ chains (k+1) (i+1)
    · have he := (chains_sub _ _ hi).2.1
      simp [mask,mark,hi,he]
    · simp [mark,hi]
  unfold meanAt rowMean
  rw [← hc, chains_by_count, sum_filter, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  simp only [excess]
  rw [← sub_mul]
  by_cases h : 0 < incoming k x m
  · rw [if_pos h, Nat.cast_sub (show 1 ≤ incoming k x m from h), Nat.cast_one, sub_sub_cancel, one_mul]
  · simp [Nat.eq_zero_of_not_pos h]

lemma regular_next {k : ℕ} (h : RegularWeight (mark k)) (he : ExcessLimits k) :
    RegularWeight (mark (k+1)) := by
  intro T hT j hj
  obtain ⟨a,ha⟩ := edge_limit h hT (mem_range.mp hj)
  obtain ⟨b,hb⟩ := he T hT j (mem_range.mp hj)
  exact ⟨a-b, (ha.sub hb).congr fun x => (row_identity k T j x).symm⟩

lemma regular_count {k : ℕ} (h : RegularWeight (mark k)) :
    Converges (fun x => ((chains k x).card : ℝ) / x) := by
  obtain ⟨a,ha⟩ := h 1 Nat.one_pos 0 (by simp)
  simp only [Nat.mod_one, if_true] at ha
  have hz (k x : ℕ) : 0 ∈ chains k x := by
    induction k generalizing x with
    | zero => simp [mem_chains_zero]
    | succ k ih =>
      exact mem_chains_succ.mpr ⟨Nat.zero_le _, by simp, 0, ih _, by simp [s]⟩
  have hh := ha.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [add_zero] at hh
  refine ⟨a, hh.congr ?_⟩
  intro x
  have he := sum_by_mark k x (fun y => if y = 0 then (0:ℝ) else 1) (by simp)
  simp only [Nat.succ_ne_zero, if_false, mul_one] at he
  have hsize : (∑ y ∈ chains k x, if y = 0 then (0:ℝ) else 1) + 1 =
      ((chains k x).card:ℝ) := by
    have h1 : ∑ y ∈ chains k x, (if y = 0 then (1:ℝ) else 0) = 1 := by simp [hz]
    calc
      _ = (∑ y ∈ chains k x, if y = 0 then (0:ℝ) else 1) +
            (∑ y ∈ chains k x, if y = 0 then (1:ℝ) else 0) := by rw [h1]
      _ = ∑ _ ∈ chains k x, (1:ℝ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        split <;> simp
      _ = _ := by simp
  rw [meanAt, ← add_div, ← he, hsize]

theorem density_of_excess (he : ∀ k < 4, ExcessLimits k) : H2 := by
  have h (k : ℕ) (hk : k ≤ 4) : RegularWeight (mark k) := by
    induction k with
    | zero => exact regular_mark_zero
    | succ k ih => exact regular_next (ih (by omega)) (he k hk)
  obtain ⟨a,ha⟩ := regular_count (h 3 (by decide))
  obtain ⟨b,hb⟩ := regular_count (h 4 le_rfl)
  apply density_iff_finite.mpr
  refine ⟨a-b, (ha.sub hb).congr ?_⟩
  intro x
  rw [layer_count, sub_div]

noncomputable def cost (D T : ℕ) (δ : ℝ) (i : ℕ) :=
  badMod (T * D.factorial) i + (aliSlope i - smallSlope D i) / δ

lemma cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ᶠ x in atTop, meanAt (cost D T δ) x < ε := by
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε*δ/4) (by positivity)
  let D := N+2
  have hD : 2 ≤ D := by omega
  refine ⟨D,hD,?_⟩
  have hm := mod_sparse (T*D.factorial) (by positivity)
  filter_upwards [hm.eventually_lt_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop D] with x hx hx'
  have h := hN (x+1) (by omega) (D+1) (by omega)
  rw [Real.dist_eq] at h
  have ht := slope_error hD hx'
  rw [sum_Ico_eq_sub _ (by omega)] at ht
  have he : meanAt (fun i => aliSlope i - smallSlope D i) x / δ < ε/2 := by
    rw [div_lt_iff₀ hδ]
    linarith [(le_abs_self _).trans_lt h]
  rw [show meanAt (cost D T δ) x = meanAt (badMod (T * D.factorial)) x +
      meanAt (fun i => aliSlope i - smallSlope D i) x / δ by
    unfold cost meanAt
    rw [sum_add_distrib, ← sum_div, add_div, div_right_comm]]
  linarith

lemma good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : cost D T δ i < 1) :
    T * D.factorial ∣ sig (i+1) ∧ aliSlope i - smallSlope D i < δ := by
  unfold cost badMod at h
  split at h
  next hh =>
    refine ⟨hh, ?_⟩
    rw [zero_add, div_lt_iff₀ hδ, one_mul] at h
    exact h
  next => linarith [div_nonneg (sub_nonneg.mpr (slope_le D i)) hδ.le]

lemma ali_product {i : ℕ} (he : Even (i+1)) :
    ((i+1:ℕ):ℝ) * aliSlope i = 2 * s (i+1) := by
  rw [aliSlope, if_pos he]
  have h : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

lemma close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ)
    (hi : cost D T δ i < 1) (hj : cost D T δ j < 1)
    (he : Even (i+1)) (he' : Even (j+1)) (hij : i < j) (hx : j < x)
    (heq : s (i+1) = s (j+1)) : Nat.ModEq T i j ∧ (j:ℝ) - i < δ * x := by
  obtain ⟨hu,hi'⟩ := good_cost hδ hi
  obtain ⟨hv,_⟩ := good_cost hδ hj
  unfold sig at hu hv
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, ← s, heq] at hu
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, ← s] at hv
  have hmod := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (s (j+1)))
    ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hres := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod
  refine ⟨hres.of_dvd (dvd_mul_right _ _), ?_⟩
  have hper := slope_period hD
  have ha : smallSlope D i = smallSlope D j := by
    rw [← hper.map_mod_nat i, ← hper.map_mod_nat j, show i % D.factorial = j % D.factorial from hres.of_dvd (dvd_mul_left D.factorial T)]
  have hb : 1 ≤ smallSlope D j := by
    rw [smallSlope, if_pos he']
    linarith [truncRatio_lower hD he']
  have hh := ali_product he
  rw [heq, ← ali_product he'] at hh
  rw [ha] at hi'
  have hx' : (i:ℝ)+1 ≤ x := by exact_mod_cast (by omega : i+1 ≤ x)
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  push_cast at hh
  nlinarith [mul_lt_mul_of_pos_left hi' (by positivity : 0 < (i:ℝ)+1),
    mul_le_mul_of_nonneg_left (slope_le D j) (by positivity : 0 ≤ (j:ℝ)+1),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hij'.le)]

theorem localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) < ε*x ∧
      ∀ i j : ℕ, i < j → j < x → i ∉ E → j ∉ E → Even (i+1) → Even (j+1) →
      s (i+1) = s (j+1) → Nat.ModEq T i j ∧ (j:ℝ) - i < δ*x := by
  obtain ⟨D,hD,hm⟩ := cost_mean hT hδ hε
  filter_upwards [hm, eventually_gt_atTop 0] with x hx hx'
  let E := (range x).filter fun i => 1 ≤ cost D T δ i
  refine ⟨E, ?_, ?_⟩
  · rw [meanAt, div_lt_iff₀ (by positivity : (0:ℝ) < x)] at hx
    unfold E
    rw [← sum_boole]
    refine lt_of_le_of_lt (sum_le_sum ?_) hx
    intro i _
    split
    next h => exact h
    next =>
      have h := div_nonneg (sub_nonneg.mpr (slope_le D i)) hδ.le
      unfold cost badMod
      split <;> linarith
  · intro i j hij hj hi' hj' he he' heq
    have hgood (u : ℕ) (hu : u < x) (hne : u ∉ E) : cost D T δ u < 1 :=
      lt_of_not_ge fun h => hne (mem_filter.mpr ⟨mem_range.mpr hu,h⟩)
    exact close_pair hD hδ (hgood i (hij.trans hj) hi') (hgood j hj hj') he he' hij hj heq


def value (i : ℕ) := s (i+1)

noncomputable def repeats (A : Finset ℕ) :=
  A.filter fun j => ∃ i ∈ A, i < j ∧ value i = value j

noncomputable def nearby (A : Finset ℕ) (T x : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact A.filter fun j => ∃ i ∈ A, i < j ∧ value i = value j ∧
    Nat.ModEq T i j ∧ (j:ℝ) - i < δ*x

theorem repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ, (∀ i ∈ A, i < x ∧ Even (i+1)) →
      (((repeats A \ nearby A T x δ).card : ℕ) : ℝ) < ε*x := by
  classical
  filter_upwards [localize_collisions hT hδ (show 0 < ε/2 by positivity)] with x hx
  obtain ⟨E,hE,hcl⟩ := hx
  intro A hA
  let B := repeats A \ nearby A T x δ
  have hno {j : ℕ} (hj : j ∈ B \ E) {i : ℕ} (hi : i ∈ A) (hij : i < j)
      (hv : value i = value j) : i ∈ E := by
    obtain ⟨hb, hje⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hb
    have ha := hA j (mem_filter.mp hr).1
    by_contra he
    exact hn (mem_filter.mpr ⟨(mem_filter.mp hr).1, i, hi, hij, hv,
      hcl i j hij ha.1 he hje (hA i hi).2 ha.2 hv⟩)
  have hmap : Set.MapsTo value ↑(B \ E) ↑(E.image value) := by
    intro j hj
    obtain ⟨_,i,hi,hij,hv⟩ := mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1
    exact mem_image.mpr ⟨i,hno hj hi hij hv,hv⟩
  have hinj : Set.InjOn value ↑(B \ E) := by
    intro i hi j hj hv
    have hiA := (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
    have hjA := (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).1
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((Finset.mem_sdiff.mp hi).2 (hno hj hiA h hv))
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp hj).2 (hno hi hjA h hv.symm))
  have hle := (card_le_card_of_injOn value hmap hinj).trans card_image_le
  have hsub : B ⊆ (B \ E) ∪ E := by
    intro i hi
    by_cases h : i ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hc : (B.card:ℝ) ≤ 2 * (E.card:ℝ) := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast (by omega : B.card ≤ 2*E.card)
  change (B.card:ℝ) < ε*x
  linarith
lemma repeats_count (A : Finset ℕ) :
    (repeats A).card + (A.image value).card = A.card := by
  have hsub : repeats A ⊆ A := filter_subset _ _
  have hb : (A \ repeats A).card = (A.image value).card := by
    apply card_bij (fun i _ => value i)
    · intro i hi
      exact mem_image_of_mem _ (Finset.mem_sdiff.mp hi).1
    · intro i hi j hj hv
      obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hj,hnj⟩ := Finset.mem_sdiff.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (hnj (mem_filter.mpr ⟨hj,i,hi,h,hv⟩))
      · exact h
      · exact False.elim (hni (mem_filter.mpr ⟨hi,j,hj,h,hv.symm⟩))
    · intro y hy
      let B := A.filter fun i => value i = y
      have hn : B.Nonempty := by
        obtain ⟨i,hi,h⟩ := mem_image.mp hy
        exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      obtain ⟨hi,hv⟩ := mem_filter.mp (min'_mem B hn)
      refine ⟨B.min' hn, Finset.mem_sdiff.mpr ⟨hi,?_⟩,hv⟩
      intro hr
      obtain ⟨_,j,hj,hlt,hjv⟩ := mem_filter.mp hr
      exact (not_lt_of_ge (min'_le B j (mem_filter.mpr ⟨hj,hjv.trans hv⟩))) hlt
  rw [← hb, card_sdiff_of_subset hsub, Nat.add_sub_of_le (card_le_card hsub)]
end EvenAliquot
#print axioms EvenAliquot.density_of_excess
#print axioms EvenAliquot.repeats_local
#print axioms EvenAliquot.first_moment
#print axioms EvenAliquot.density_of_collisions
#print axioms EvenAliquot.repeats_count
