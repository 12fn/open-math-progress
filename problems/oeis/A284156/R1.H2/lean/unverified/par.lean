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
