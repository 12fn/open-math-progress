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

#print axioms density_of_collisions
#print axioms EvenAliquot.density_of_prediction
