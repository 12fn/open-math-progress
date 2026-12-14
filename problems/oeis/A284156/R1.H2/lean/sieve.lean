import Mathlib
namespace EvenAliquot
open Filter Finset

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
