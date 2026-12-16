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
