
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
