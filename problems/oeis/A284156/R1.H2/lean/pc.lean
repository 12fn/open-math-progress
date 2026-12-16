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
