import OMAStatements.S_oeis_a384955

/-!
# Partial results on the decimal multinomial fixed points

The main conclusions are `fixed_through_270`, `fixed_below_ten_pow_390`,
`two_fifths_nonzero`, `arbitrarily_sparse` and `signature_reformulation`.
The finite exclusions reduce to exact inequalities for integers. The
construction in `nonfixed_matching_ends` explains why matching a bounded
number of digits at both ends leaves arbitrarily large cases.
-/

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

/-- The factorial denominator is an exact divisor at every list of digits. -/
theorem denominator_dvd (ds : List ℕ) :
    (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    exact (Nat.mul_dvd_mul (dvd_refl d.factorial) ih).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

theorem fixed_product {n : ℕ} (hn : a n = n) :
    n * ((Nat.digits 10 n).map Nat.factorial).prod = (Nat.digits 10 n).sum.factorial := by
  conv_lhs => lhs; rw [← hn]
  exact Nat.div_mul_cancel (denominator_dvd (Nat.digits 10 n))

/-- A bound charging one decimal place to each digit and one extra place to each zero. -/
theorem denominator_places (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * (ds.map Nat.factorial).prod ≤ 10 ^ (ds.sum + ds.count 0) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hs := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    have hb := hd d List.mem_cons_self
    have h : 10 * d.factorial ≤ 10 ^ (d + (if d = 0 then 1 else 0)) := by
      interval_cases d <;> decide
    calc
      _ = (10 * d.factorial) * (10 ^ ds.length * (ds.map Nat.factorial).prod) := by
        simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ _ := Nat.mul_le_mul h hs
      _ = _ := by
        rw [← pow_add]
        simp only [List.sum_cons, List.count_cons, beq_iff_eq]
        congr 1
        omega

theorem fixed_factorial_lt {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum.factorial <
      10 ^ ((Nat.digits 10 n).sum + (Nat.digits 10 n).count 0) := by
  rw [← fixed_product hn]
  apply lt_of_lt_of_le _ (denominator_places _ fun _ h => Nat.digits_lt_base (by decide) h)
  apply Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide))
  exact List.prod_pos fun x hx => by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.factorial_pos d

theorem trailing_le {n t : ℕ} (hn : a n = n) (ht : 10 ^ t ∣ n) :
    t ≤ (Nat.digits 10 n).sum / 4 := by
  let s := (Nat.digits 10 n).sum
  have h : 5 ^ t ∣ s.factorial := by
    apply (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) t).trans
    apply ht.trans
    exact ⟨_, (fixed_product hn).symm⟩
  exact ((Nat.prime_five.pow_dvd_iff_le_factorization s.factorial_ne_zero).mp h).trans
    (Nat.factorization_factorial_le_div_pred Nat.prime_five s)

theorem trailing_digits (m t : ℕ) (hm : 0 < m) :
    Nat.digits 10 (10 ^ t * m) = List.replicate t 0 ++ Nat.digits 10 m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, Nat.digits_base_mul (by decide) (Nat.mul_pos (by positivity) hm),
      ih, List.replicate_succ, List.cons_append]

theorem factorial_lt_with_internal_zeros (m t : ℕ) (hm : 0 < m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) :
    (Nat.digits 10 m).sum.factorial <
    10 ^ ((Nat.digits 10 m).sum + (Nat.digits 10 m).sum / 4 + (Nat.digits 10 m).count 0) := by
  have h := fixed_factorial_lt hn
  have ht := trailing_le hn (dvd_mul_right (10 ^ t) m)
  rw [trailing_digits m t hm] at h ht
  simp at h ht
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem factorial_large {s : ℕ} (hs : 45 ≤ s) : 10 ^ (s + s/4) ≤ s.factorial := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 49
    · interval_cases s <;> decide
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 4 := ⟨s - 4, by omega⟩
      have hu : 45 ≤ u := by omega
      have prev := ih u (by omega) hu
      rw [show u + 4 + (u + 4)/4 = (u + u/4) + 5 by omega, pow_add]
      calc
        _ ≤ u.factorial * 10^5 := Nat.mul_le_mul_right _ prev
        _ ≤ u.factorial * ((u+1)*(u+2)*(u+3)*(u+4)) := by
          apply Nat.mul_le_mul_left
          calc
            10^5 ≤ (45+1)*(45+2)*(45+3)*(45+4) := by decide
            _ ≤ _ := by gcongr
        _ = _ := by simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem dense_sum_lt (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m)
    (hn : a (10 ^ t * m) = 10 ^ t * m) : (Nat.digits 10 m).sum < 45 := by
  have h := factorial_lt_with_internal_zeros m t hm hn
  rw [List.count_eq_zero.mpr hz, Nat.add_zero] at h
  by_contra! hc
  exact h.not_ge (factorial_large hc)

/-- Read the decimal suffix while consuming the required sum and denominator. -/
def compatible : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, s, q =>
    if n = 0 then s == 0 && q == 1
    else
      let d := n % 10
      let f := d.factorial
      d ≤ s && q % f == 0 && compatible k (n / 10) (s - d) (q / f)

theorem compatible_self (k n : ℕ) :
    compatible k n (Nat.digits 10 n).sum ((Nat.digits 10 n).map Nat.factorial).prod = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn, compatible]
    · rw [compatible, if_neg hn, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn),
        List.sum_cons, List.map_cons, List.prod_cons]
      simp [Nat.factorial_pos, ih]

def leaf (s sf q : ℕ) : Bool :=
  let n := sf / q
  n == 1 || n == 1512 || n % 9 != s % 9 || !(compatible (2*s+1) n s q)

theorem leaf_sound {s q n : ℕ} (hs : (Nat.digits 10 n).sum = s)
    (hq : ((Nat.digits 10 n).map Nat.factorial).prod = q)
    (hn : a n = n) (hc : leaf s s.factorial q = true) : n = 1 ∨ n = 1512 := by
  have hval : s.factorial / q = n := by simpa only [a, hs, hq] using hn
  have hmod := Nat.modEq_digits_sum 9 10 (by decide) n
  change n % 9 = _ at hmod
  rw [hs] at hmod
  have hcmp := compatible_self (2*s+1) n
  rw [hs, hq] at hcmp
  simpa [leaf, hval, hmod, hcmp] using hc

/-- Split off a single digit value without assumptions on the order. -/
theorem remove_value (ds : List ℕ) (d : ℕ) :
    let rest := ds.filter (· != d)
    ds.sum = ds.count d * d + rest.sum ∧
    (ds.map Nat.factorial).prod = d.factorial ^ ds.count d * (rest.map Nat.factorial).prod := by
  induction ds with
  | nil => simp
  | cons e ds ih =>
    by_cases he : e = d
    · subst e
      simp [List.count_cons_self, Nat.mul_add, ih.1, ih.2, pow_succ, Nat.add_assoc,
        Nat.add_comm, Nat.mul_assoc, Nat.mul_comm]
    · simp [List.count_cons_of_ne he, he, ih.1, ih.2, Nat.add_left_comm, Nat.mul_left_comm, Nat.mul_comm]

def allDenominators (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, q => test q
  | k+1, s, q =>
    let d := k+2
    (List.range (s / d + 1)).all fun c =>
      allDenominators test k (s - c*d) (q * d.factorial^c)

theorem allDenominators_sound (test : ℕ → Bool) (k : ℕ) (ds : List ℕ) (q : ℕ)
    (hd : ∀ x ∈ ds, x ≤ k+1) (hc : allDenominators test k ds.sum q = true) :
    test (q * (ds.map Nat.factorial).prod) = true := by
  induction k generalizing ds q with
  | zero =>
    have h : (ds.map Nat.factorial).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      have hv' := hd v hv
      interval_cases v <;> rfl
    simpa [h, allDenominators] using hc
  | succ k ih =>
    let d := k+2
    let c := ds.count d
    let rest := ds.filter (· != d)
    obtain ⟨hs, hq⟩ := remove_value ds d
    change ds.sum = c*d + rest.sum at hs
    change (ds.map Nat.factorial).prod = d.factorial^c * (rest.map Nat.factorial).prod at hq
    have hc' : c ≤ ds.sum / d := (Nat.le_div_iff_mul_le (by dsimp [d]; omega)).mpr (by omega)
    have branch := List.all_eq_true.mp hc c (List.mem_range.mpr (Nat.lt_succ_of_le hc'))
    change allDenominators test k (ds.sum - c*d) (q * d.factorial^c) = true at branch
    rw [show ds.sum - c*d = rest.sum by omega] at branch
    rw [hq, ← Nat.mul_assoc]
    apply ih rest _ _ branch
    intro x hx
    obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
    have hx' := hd x hx
    simp only [bne_iff_ne, d] at hne
    omega

def checkSum (s : ℕ) : Bool :=
  allDenominators (leaf s s.factorial) 8 s 1

theorem checkSum_sound {n : ℕ} (hn : a n = n) (hc : checkSum (Nat.digits 10 n).sum = true) :
    n = 1 ∨ n = 1512 := by
  apply leaf_sound rfl rfl hn
  simpa using allDenominators_sound _ 8 (Nat.digits 10 n) 1 (fun _ h => by
    have := Nat.digits_lt_base (by decide : 1 < 10) h
    omega) hc

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

/-- Split a digit multiplicity before reducing the smaller sums in the kernel. -/
theorem split_check {test : ℕ → Bool} {k s q : ℕ}
    (h : ∀ c : Fin (s/(k+2)+1),
      allDenominators test k (s-c.val*(k+2)) (q*(k+2).factorial^c.val) = true) :
    allDenominators test (k+1) s q = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact h ⟨c, List.mem_range.mp hc⟩

theorem check_0 : checkSum 0 = true := by
  decide +kernel
theorem check_1 : checkSum 1 = true := by
  decide +kernel
theorem check_2 : checkSum 2 = true := by
  decide +kernel
theorem check_3 : checkSum 3 = true := by
  decide +kernel
theorem check_4 : checkSum 4 = true := by
  decide +kernel
theorem check_5 : checkSum 5 = true := by
  decide +kernel
theorem check_6 : checkSum 6 = true := by
  decide +kernel
theorem check_7 : checkSum 7 = true := by
  decide +kernel
theorem check_8 : checkSum 8 = true := by
  decide +kernel
theorem check_9 : checkSum 9 = true := by
  decide +kernel
theorem check_10 : checkSum 10 = true := by
  decide +kernel
theorem check_11 : checkSum 11 = true := by
  decide +kernel
theorem check_12 : checkSum 12 = true := by
  decide +kernel
theorem check_13 : checkSum 13 = true := by
  decide +kernel
theorem check_14 : checkSum 14 = true := by
  decide +kernel
theorem check_15 : checkSum 15 = true := by
  decide +kernel
theorem check_16 : checkSum 16 = true := by
  decide +kernel
theorem check_17 : checkSum 17 = true := by
  decide +kernel
theorem check_18 : checkSum 18 = true := by
  decide +kernel
theorem check_19 : checkSum 19 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_20 : checkSum 20 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_21 : checkSum 21 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_22 : checkSum 22 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_23 : checkSum 23 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_24 : checkSum 24 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_25 : checkSum 25 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_26 : checkSum 26 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_27 : checkSum 27 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_28 : checkSum 28 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_29 : checkSum 29 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_30 : checkSum 30 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_31 : checkSum 31 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_32 : checkSum 32 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_33 : checkSum 33 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_34 : checkSum 34 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_35 : checkSum 35 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_36 : checkSum 36 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_37 : checkSum 37 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_38 : checkSum 38 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_39 : checkSum 39 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_40 : checkSum 40 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_41 : checkSum 41 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_42 : checkSum 42 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_43 : checkSum 43 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel
theorem check_44 : checkSum 44 = true := by
  unfold checkSum
  apply split_check
  intro c
  fin_cases c <;> decide +kernel

theorem fixed_below_45 {n : ℕ} (hs : (Nat.digits 10 n).sum < 45) (hn : OMA.S_oeis_a384955.a n = n) : n = 1 ∨ n = 1512 := by
  apply checkSum_sound hn
  generalize (Nat.digits 10 n).sum = s at hs ⊢
  interval_cases s
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def otherMass (d : ℕ) : ℕ := if d = 4 ∨ d = 8 then 0 else d

theorem denominator_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.factorial_pos d

theorem denominator_valuation_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map otherMass).sum + 12 * (ds.map Nat.factorial).prod.factorization 2 ≤
      9 * ds.sum + 12 * (ds.map Nat.factorial).prod.factorization 5 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hd' := hd d List.mem_cons_self
    have h₁ : otherMass d + 12 * d.factorial.factorization 2 ≤
        9*d + 12 * d.factorial.factorization 5 := by
      interval_cases d <;> decide +kernel
    simp only [List.map_cons, List.sum_cons, List.prod_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply]
    omega

theorem fixed_valuation_bound {n : ℕ} (hn : a n = n) :
    let ds := Nat.digits 10 n
    let s := ds.sum
    (ds.map otherMass).sum + 3*(Nat.digits 5 s).sum + 12*n.factorization 5 ≤
      12*(Nat.digits 2 s).sum + 12*n.factorization 2 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let q := (ds.map Nat.factorial).prod
  have hp : n*q = s.factorial := fixed_product hn
  have hn' : n ≠ 0 := by
    rintro rfl
    simp [a] at hn
  have hfac (p : ℕ) : n.factorization p + q.factorization p = s.factorial.factorization p := by
    rw [← hp, Nat.factorization_mul hn' (denominator_pos ds).ne', Finsupp.add_apply]
  have h₂ := hfac 2
  have h₅ := hfac 5
  have h := denominator_valuation_bound ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  change _ + 12*q.factorization 2 ≤ 9*s + 12*q.factorization 5 at h
  have e₂ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_two
  have e₅ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have hs₂ : (Nat.digits 2 s).sum ≤ s := Nat.digit_sum_le _ _
  have hs₅ : (Nat.digits 5 s).sum ≤ s := Nat.digit_sum_le _ _
  change (ds.map otherMass).sum + 3*(Nat.digits 5 s).sum + 12*n.factorization 5 ≤ 12*(Nat.digits 2 s).sum + 12*n.factorization 2
  omega

theorem shifted_valuation (p m t : ℕ) (hm : 0 < m)
    (hp : (10 : ℕ).factorization p = 1) :
    (10^t*m).factorization p = t + m.factorization p := by
  rw [Nat.factorization_mul (by positivity) hm.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp, nsmul_eq_mul, Nat.mul_one, Nat.cast_id]

theorem stripped_valuation_bound (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    (ds.map otherMass).sum + 3*(Nat.digits 5 ds.sum).sum + 12*m.factorization 5 ≤
      12*(Nat.digits 2 ds.sum).sum + 12*m.factorization 2 := by
  have h := fixed_valuation_bound hn
  dsimp only at h ⊢
  rw [trailing_digits m t hm, shifted_valuation 2 m t hm (by decide +kernel),
    shifted_valuation 5 m t hm (by decide +kernel)] at h
  simp [otherMass] at h ⊢
  omega

theorem binary_sum_large (s : ℕ) (hs : 64 ≤ s) : 12*(Nat.digits 2 s).sum < s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 128
    · have table : ∀ i : Fin 64, 12 * (Nat.digits 2 (64+i.val)).sum < 64+i.val := by
        decide +kernel
      simpa [Nat.add_sub_of_le hs] using table ⟨s-64, by omega⟩
    · have hh := ih (s/2) (by omega) (by omega)
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < s), List.sum_cons]
      omega

theorem digit_sum_obstruction (s : ℕ) (hs : 45 ≤ s) :
    12*(Nat.digits 2 s).sum < s + 3*(Nat.digits 5 s).sum := by
  by_cases h : s < 64
  · have table : ∀ i : Fin 19, 12*(Nat.digits 2 (45+i.val)).sum <
        (45+i.val) + 3*(Nat.digits 5 (45+i.val)).sum := by decide +kernel
    simpa [Nat.add_sub_of_le hs] using table ⟨s-45, by omega⟩
  · have := binary_sum_large s (by omega)
    omega

theorem sum_otherMass {ds : List ℕ} (h₄ : 4 ∉ ds) (h₈ : 8 ∉ ds) :
    (ds.map otherMass).sum = ds.sum := by
  have h : ds.map otherMass = ds.map id := by
    apply List.map_congr_left
    intro d hd
    have h₄' : d ≠ 4 := by rintro rfl; contradiction
    have h₈' : d ≠ 8 := by rintro rfl; contradiction
    simp [otherMass, h₄', h₈']
  simp [h]

theorem odd_sum_lt (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hn : a (10^t*m) = 10^t*m) :
    (Nat.digits 10 m).sum < 45 := by
  have h := stripped_valuation_bound m t hm hn
  dsimp only at h
  rw [sum_otherMass h₄ h₈, Nat.factorization_eq_zero_of_not_dvd hodd] at h
  by_contra! hs
  have := digit_sum_obstruction _ hs
  omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem denominator_three (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod.factorization 3 ≤ ds.sum/3 + ds.sum/9 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hd' := hd d List.mem_cons_self
    have he : d.factorial.factorization 3 = d/3+d/9 := by interval_cases d <;> decide +kernel
    simp only [List.map_cons, List.prod_cons, List.sum_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply, he]
    omega

theorem factorial_three_lower (s : ℕ) : s/3 + s/9 + s/27 ≤ s.factorial.factorization 3 := by
  have hv (n : ℕ) :
      n.factorial.factorization 3 = n/3 + (n/3).factorial.factorization 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.factorization_def n.factorial Nat.prime_three, Nat.factorization_def (n/3).factorial Nat.prime_three]
    rw [← padicValNat_mul_div_factorial (p := 3) n, padicValNat_factorial_mul, Nat.add_comm]
  have e₀ := hv s
  have e₁ := hv (s/3)
  have e₂ := hv (s/9)
  norm_num [Nat.div_div_eq_div_mul] at e₁ e₂
  omega

theorem three_factor_fixed {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum/27 ≤ n.factorization 3 := by
  let ds := Nat.digits 10 n
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h := factorial_three_lower ds.sum
  have hd := denominator_three ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  have he : n * (ds.map Nat.factorial).prod = ds.sum.factorial := fixed_product hn
  rw [← he, Nat.factorization_mul ne (denominator_pos ds).ne', Finsupp.add_apply] at h
  change ds.sum/27 ≤ n.factorization 3
  omega

theorem nine_dvd_sum {n : ℕ} (hn : a n = n) (hs : 54 ≤ (Nat.digits 10 n).sum) :
    9 ∣ (Nat.digits 10 n).sum := by
  have h := three_factor_fixed hn
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h₉ : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) ne).mpr (by omega)
  have hm := Nat.modEq_digits_sum 9 10 (by decide) n
  change n%9 = _ at hm
  omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def nonzeroPlace (d : ℕ) : ℕ := if d = 0 then 0 else 1

def weight (b d : ℕ) : ℕ :=
  b*(d-1) + 8*(d/5) - Nat.clog 10 (d.factorial^8)

/-- A finite verification on the digit alphabet. -/
def digitEstimate (b : ℕ) : Prop := ∀ d : Fin 10,
  10^(weight b d.val + b*nonzeroPlace d.val) * d.val.factorial^8 ≤
    10^(b*d.val + 8*d.val.factorial.factorization 5)

theorem weight_places (b : ℕ) (he : digitEstimate b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 10) :
    10^((ds.map (weight b)).sum + b*(ds.map nonzeroPlace).sum) * (ds.map Nat.factorial).prod^8 ≤
      10^(b*ds.sum + 8*(ds.map Nat.factorial).prod.factorization 5) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have H := Nat.mul_le_mul (he ⟨d, hd d List.mem_cons_self⟩)
      (ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_pow,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply]
    dsimp only at H
    convert H using 1 <;> ring_nf

theorem fixed_budget (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    (ds.map (weight b)).sum + 8 * Nat.log 10 ds.sum.factorial < b*ds.sum + 8*(ds.sum/4) := by
  let ds := Nat.digits 10 m
  let s := ds.sum
  let q := (ds.map Nat.factorial).prod
  let r := (ds.map nonzeroPlace).sum
  let W := (ds.map (weight b)).sum
  have hp := fixed_product hn
  rw [trailing_digits m t hm] at hp
  simp at hp
  change 10^t*m*q = s.factorial at hp
  have hv := congrArg (fun v : ℕ => v.factorization 5) hp
  rw [Nat.factorization_mul (Nat.mul_pos (by positivity) hm).ne' (denominator_pos ds).ne',
    Finsupp.add_apply, shifted_valuation 5 m t hm (by decide +kernel)] at hv
  change t + m.factorization 5 + q.factorization 5 = s.factorial.factorization 5 at hv
  have ht : t+q.factorization 5 ≤ s/4 := by
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_five s
    omega
  have hlen := Nat.lt_base_pow_length_digits (b := 10) (m := m) (by decide)
  have hm8 : m^8 < 10^(b*r) := by
    have h := Nat.pow_lt_pow_left hlen (by decide : 8 ≠ 0)
    rw [← pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [ds,r,Nat.mul_comm] using hr))
  have hd := weight_places b he ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  change 10^(W+b*r)*q^8 ≤ 10^(b*s+8*q.factorization 5) at hd
  have hlog := Nat.pow_log_le_self 10 s.factorial_ne_zero
  have hp8 : (10^t)^8 * m^8 * q^8 = s.factorial^8 := by rw [← hp]; simp [mul_pow]
  change W + 8 * Nat.log 10 s.factorial < b*s + 8*(s/4)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(W + 8*Nat.log 10 s.factorial) ≤ 10^W * s.factorial^8 := by
      rw [pow_add, Nat.mul_comm 8, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
    _ = (10^t)^8 * (10^W * q^8) * m^8 := by rw [← hp8]; ring
    _ < (10^t)^8 * (10^W * q^8) * 10^(b*r) := by
      have hq : 0 < q := denominator_pos ds
      gcongr
    _ = 10^(8*t) * (10^(W+b*r)*q^8) := by rw [pow_add, ← pow_mul, Nat.mul_comm t 8]; ring
    _ ≤ 10^(8*t) * 10^(b*s+8*q.factorization 5) := Nat.mul_le_mul_left _ hd
    _ = 10^(8*t+(b*s+8*q.factorization 5)) := (pow_add ..).symm
    _ ≤ 10^(b*s+8*(s/4)) := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 4096 in
theorem factorial_sparse_tail {s : ℕ} (hs : 479 ≤ s) :
    2*s+s/4 ≤ Nat.log 10 s.factorial := by
  apply (Nat.le_log_iff_pow_le (by decide) s.factorial_ne_zero).mpr
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 483
    · interval_cases s <;> decide +kernel
    · obtain ⟨u,rfl⟩ : ∃ u, s = u+4 := ⟨s-4, by omega⟩
      have hu : 479 ≤ u := by omega
      have prev := ih u (by omega) hu
      rw [show 2*(u+4)+(u+4)/4 = (2*u+u/4)+9 by omega, pow_add]
      calc
        _ ≤ u.factorial * 10^9 := Nat.mul_le_mul_right _ prev
        _ ≤ u.factorial * ((u+1)*(u+2)*(u+3)*(u+4)) := by
          apply Nat.mul_le_mul_left
          calc
            10^9 ≤ (479+1)*(479+2)*(479+3)*(479+4) := by decide
            _ ≤ _ := by gcongr
        _ = _ := by simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem three_dvd_sum {n : ℕ} (hn : a n = n) (hs : 27 ≤ (Nat.digits 10 n).sum) :
    3 ∣ (Nat.digits 10 n).sum := by
  have h := three_factor_fixed hn
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h₃ : 3 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) ne).mpr (by omega)
  have hm := Nat.modEq_digits_sum 3 10 (by decide) n
  change n%3 = _ at hm
  omega

def stripBlock (n k : ℕ) : ℕ := if n % (10^k) = 0 then n/(10^k) else n

def profile (n : ℕ) := ((Nat.digits 10 n).sum, ((Nat.digits 10 n).map Nat.factorial).prod)

theorem stripBlock_profile (n k : ℕ) : profile (stripBlock n k) = profile n := by
  unfold stripBlock
  split
  · rename_i hz
    have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)
    rw [Nat.mul_comm] at h
    by_cases hn : n/(10^k) = 0
    · rw [hn, Nat.mul_zero] at h
      simp [hn,h]
    · conv_rhs => rw [← h]
      simp [profile, trailing_digits _ _ (Nat.pos_of_ne_zero hn)]
  · rfl

def compact (n : ℕ) : ℕ :=
  [64,32,16,8,4,2,1].foldl stripBlock n

theorem compact_profile (n : ℕ) : profile (compact n) = profile n := by
  have h (ks : List ℕ) (m : ℕ) : profile (ks.foldl stripBlock m) = profile m := by
    induction ks generalizing m with
    | nil => rfl
    | cons k ks ih => exact (ih _).trans (stripBlock_profile m k)
  exact h _ _

def fastLeaf (s sf q : ℕ) : Bool :=
  let n := sf/q
  n == 1 || n == 1512 || n % 9 != s % 9 || !(compatible (2*s+1) (compact n) s q)

theorem fastLeaf_sound {n : ℕ} (hn : a n = n)
    (hc : fastLeaf (profile n).1 (profile n).1.factorial (profile n).2 = true) :
    n = 1 ∨ n = 1512 := by
  have hp : (profile n).1.factorial/(profile n).2 = n := hn
  have h := compatible_self (2*(profile n).1+1) (compact n)
  change compatible _ _ (profile (compact n)).1 (profile (compact n)).2 = true at h
  rw [compact_profile] at h
  have hm : n%9 = (profile n).1%9 := Nat.modEq_digits_sum 9 10 (by decide) n
  simpa [fastLeaf, hp, h, hm] using hc

theorem remove_weight (w : ℕ → ℕ) (ds : List ℕ) (d : ℕ) :
    (ds.map w).sum = ds.count d * w d + ((ds.filter (· != d)).map w).sum := by
  induction ds with
  | nil => simp
  | cons e es ih =>
    by_cases h : e = d
    · subst e
      simp [List.count_cons_self, Nat.add_mul, ih, Nat.add_comm, Nat.add_assoc]
    · simp [List.count_cons_of_ne h, h, ih, Nat.add_left_comm]

def limitedCount (d w s b : ℕ) : ℕ :=
  if w = 0 then s/d else min (s/d) (b/w)

def weightedDenominators (w : ℕ → ℕ) (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, q => test q
  | k+1, s, b, q =>
    let d := k+2
    (List.range (limitedCount d (w d) s b + 1)).all fun c =>
      weightedDenominators w test k (s-c*d) (b-c*w d) (q*d.factorial^c)

theorem weightedDenominators_sound (w : ℕ → ℕ) (test : ℕ → Bool) (k : ℕ)
    (ds : List ℕ) (b q : ℕ) (hd : ∀ x ∈ ds, x ≤ k+1) (hb : (ds.map w).sum ≤ b)
    (hc : weightedDenominators w test k ds.sum b q = true) :
    test (q*(ds.map Nat.factorial).prod) = true := by
  induction k generalizing ds b q with
  | zero =>
    apply allDenominators_sound test 0 ds q hd
    exact hc
  | succ k ih =>
    let d := k+2
    let c := ds.count d
    let rest := ds.filter (· != d)
    obtain ⟨hs, hq⟩ := remove_value ds d
    change ds.sum = c*d + rest.sum at hs
    change (ds.map Nat.factorial).prod = d.factorial^c * (rest.map Nat.factorial).prod at hq
    have hw := remove_weight w ds d
    change (ds.map w).sum = c*w d + (rest.map w).sum at hw
    have hcs : c ≤ ds.sum / d := (Nat.le_div_iff_mul_le (by dsimp [d]; omega)).mpr (by omega)
    have hlim : c ≤ limitedCount d (w d) ds.sum b := by
      unfold limitedCount
      split
      · exact hcs
      · rename_i hw'
        exact le_min hcs ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hw')).mpr (by omega))
    have branch := List.all_eq_true.mp hc c (List.mem_range.mpr (Nat.lt_succ_of_le hlim))
    change weightedDenominators w test k (ds.sum-c*d) (b-c*w d) (q*d.factorial^c) = true at branch
    rw [show ds.sum-c*d = rest.sum by omega] at branch
    rw [hq, ← Nat.mul_assoc]
    apply ih rest _ _ _ (by omega) branch
    intro x hx
    obtain ⟨hx,hne⟩ := List.mem_filter.mp hx
    have hx' := hd x hx
    simp only [bne_iff_ne,d] at hne
    omega

def spend (s : ℕ) := 8 * Nat.log 10 s.factorial

def allowance (b s : ℕ) := b*s+8*(s/4)

def checkDensity (b s : ℕ) : Bool :=
  if s < 45 || (27 ≤ s && s%3 != 0) || (54 ≤ s && s%9 != 0) then true
  else if allowance b s ≤ spend s then true
  else weightedDenominators (weight b) (fastLeaf s s.factorial) 8 s
    (allowance b s - spend s - 1) 1

theorem checkDensity_sound (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkDensity b (Nat.digits 10 m).sum = true) :
    10^t*m = 1 ∨ 10^t*m = 1512 := by
  let n := 10^t*m
  let ds := Nat.digits 10 m
  let s := ds.sum
  have hshift : profile n = profile m := by simp [profile,n,trailing_digits m t hm]
  change 45 ≤ s at hs
  have hsum : (Nat.digits 10 n).sum = s := congrArg Prod.fst hshift
  have h₃ : s%3 = 0 := by
    have h := three_dvd_sum hn (by rw [hsum]; omega)
    rw [hsum] at h
    omega
  have h₉ (hh : 54 ≤ s) : s%9 = 0 := by
    have h := nine_dvd_sum hn (by rw [hsum]; exact hh)
    rw [hsum] at h
    omega
  have hw := fixed_budget b m t he hm hr hn
  change (ds.map (weight b)).sum + spend s < allowance b s at hw
  change checkDensity b s = true at hc
  have hsmall : ¬s < 45 := Nat.not_lt.mpr hs
  have hsieve : (decide (54 ≤ s) && (s%9 != 0)) = false := by
    by_cases hh : 54 ≤ s <;> simp [hh,h₉]
  simp only [checkDensity, decide_eq_false hsmall, h₃, bne_self_eq_false, Bool.and_false,
    hsieve, Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬allowance b s ≤ spend s)] at hc
  apply fastLeaf_sound hn
  rw [hshift]
  have hd : ∀ x ∈ ds, x ≤ 8+1 := fun x hx => by
    have h := Nat.digits_lt_base (by decide : 1 < 10) hx
    omega
  have h := weightedDenominators_sound (weight b) (fastLeaf s s.factorial) 8 ds
    (allowance b s - spend s - 1) 1 hd (by omega) hc
  simpa [profile, ds, s] using h

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

def decimalSum (n : ℕ) := (Nat.digits 10 n).sum

theorem decimalSum_step (n : ℕ) : decimalSum n = n%10 + decimalSum (n/10) := by
  by_cases h : n = 0
  · simp [h,decimalSum]
  · exact congrArg List.sum (Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h))

theorem decimalSum_add_carry (u v c : ℕ) (hc : c ≤ 1) :
    decimalSum (u+v+c) ≤ decimalSum u + decimalSum v + c := by
  generalize he : u+v = k
  induction k using Nat.strong_induction_on generalizing u v c with
  | h k ih =>
    rw [← he]
    by_cases hk : k = 0
    · obtain rfl : u = 0 := by omega
      obtain rfl : v = 0 := by omega
      interval_cases c <;> decide
    · have ht := ih (u/10+v/10) (by omega) (u/10) (v/10) ((u%10+v%10+c)/10) (by omega) rfl
      have hq : (u+v+c)/10 = u/10 + v/10 + (u%10+v%10+c)/10 := by omega
      rw [decimalSum_step (u+v+c), decimalSum_step u, decimalSum_step v, hq]
      omega

theorem decimalSum_add (u v : ℕ) : decimalSum (u+v) ≤ decimalSum u + decimalSum v := by
  simpa using decimalSum_add_carry u v 0 (by decide)

theorem sum_of_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    decimalSum (Nat.ofDigits 10 ds) = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh := hd d List.mem_cons_self
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    rw [Nat.ofDigits_cons, List.sum_cons, decimalSum_step]
    rw [show (d + 10 * Nat.ofDigits 10 ds)%10 = d by omega,
      show (d + 10 * Nat.ofDigits 10 ds)/10 = Nat.ofDigits 10 ds by omega, h]

theorem decimalSum_split (n k : ℕ) :
    decimalSum (n%10^k) + decimalSum (n/10^k) = decimalSum n := by
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10),
    Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 10)]
  rw [sum_of_digits _ (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)),
    sum_of_digits _ (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)),
    ← List.sum_append, List.take_append_drop]
  rfl

def positiveResidue (n modulus : ℕ) := (n-1)%modulus + 1

theorem folded_sum_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    decimalSum (positiveResidue n (10^k-1)) ≤ decimalSum n := by
  let B := 10^k
  have hB : 1 < B := Nat.one_lt_pow hk.ne' (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n < B
    · have h : n-1 < B-1 := by omega
      change decimalSum ((n-1)%(B-1)+1) ≤ _
      rw [Nat.mod_eq_of_lt h, Nat.sub_add_cancel hn]
    · let q := n/B
      let r := n%B
      have hq : 0 < q := Nat.div_pos (by omega) (by omega)
      have hnq : n = B*q+r := (Nat.div_add_mod n B).symm
      have he : n = (q+r)+(B-1)*q := by
        calc
          _ = B*q+r := hnq
          _ = ((B-1)+1)*q+r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ B)]
          _ = _ := by ring
      have hlt : q+r < n := by
        have : 0 < (B-1)*q := Nat.mul_pos (by omega) hq
        omega
      have hh := ih (q+r) hlt (by omega : 0 < q+r)
      have hz : positiveResidue n (B-1) = positiveResidue (q+r) (B-1) := by
        unfold positiveResidue
        rw [show n-1 = ((q+r)-1)+(B-1)*q by omega, Nat.add_mul_mod_self_left]
      change decimalSum (positiveResidue n (B-1)) ≤ _
      rw [hz]
      apply hh.trans
      have h := decimalSum_split n k
      change decimalSum r + decimalSum q = decimalSum n at h
      exact (decimalSum_add q r).trans (by omega)

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def delta (d : ℕ) := d.factorial.factorization 2 - d/5
def threes (d : ℕ) := d/3 + d/9
def sevens (d : ℕ) := d/7
def fives (d : ℕ) := d/5
def total (f : ℕ → ℕ) (ds : List ℕ) := (ds.map f).sum

theorem denominator_decomposition (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod =
      2^(total delta ds) * 10^(total fives ds) * 3^(total threes ds) * 7^(total sevens ds) := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hs : d.factorial = 2^(delta d)*10^(fives d)*3^(threes d)*7^(sevens d) := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    rw [h,hs]
    unfold total
    ring

def proxy (s h v x : ℕ) : ℕ := s.factorial / (3^v * 7^x) * 5^h

theorem fixed_proxy {n : ℕ} (hn : a n = n) :
    let ds := Nat.digits 10 n
    proxy ds.sum (total delta ds) (total threes ds) (total sevens ds) =
      10^(total delta ds + total fives ds)*n := by
  let ds := Nat.digits 10 n
  have he := fixed_product hn
  change n * (ds.map Nat.factorial).prod = ds.sum.factorial at he
  rw [denominator_decomposition ds (fun _ hx => Nat.digits_lt_base (by decide) hx)] at he
  change proxy ds.sum (total delta ds) (total threes ds) (total sevens ds) = 10^(total delta ds + total fives ds)*n
  generalize total delta ds = h at he ⊢
  generalize total threes ds = v at he ⊢
  generalize total sevens ds = x at he ⊢
  generalize total fives ds = w at he ⊢
  change proxy ds.sum h v x = 10^(h+w)*n
  have hd : ds.sum.factorial = (n*2^h*10^w)*(3^v*7^x) := by rw [← he]; ring
  rw [proxy, hd, Nat.mul_div_cancel _ (by positivity), pow_add]
  have hm : 2^h * 5^h = 10^h := by rw [← mul_pow]; rfl
  calc
    _ = (2^h*5^h)*10^w*n := by ring
    _ = _ := by rw [hm]

theorem fixed_folded {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k) :
    let ds := Nat.digits 10 n
    decimalSum (positiveResidue (proxy ds.sum (total delta ds) (total threes ds)
      (total sevens ds)) (10^k-1)) ≤ ds.sum := by
  dsimp only
  rw [fixed_proxy hn]
  have hn' : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h := folded_sum_le (10^(total delta (Nat.digits 10 n)+total fives (Nat.digits 10 n))*n) k
    (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hn')) hk
  apply h.trans
  simp [decimalSum, trailing_digits n _ (Nat.pos_of_ne_zero hn')]

theorem signature_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    4*total delta ds ≤ 3*ds.sum ∧
    9*total threes ds ≤ 4*ds.sum ∧ 7*total sevens ds ≤ ds.sum ∧
    total threes ds ≤ total delta ds ∧ 2*total sevens ds ≤ total threes ds ∧
    3*total sevens ds ≤ total delta ds := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have h' : 4*delta d ≤ 3*d ∧ 9*threes d ≤ 4*d ∧ 7*sevens d ≤ d ∧
        threes d ≤ delta d ∧ 2*sevens d ≤ threes d ∧ 3*sevens d ≤ delta d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons] at h ⊢
    omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def charge : ℕ → ℕ
  | 2 => 13 | 3 => 25 | 4 => 36 | 5 => 55 | 6 => 65 | 7 => 74 | 8 => 83 | 9 => 91
  | _ => 0

theorem charge_eq (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total charge ds = total (weight 16) ds := by
  have he : ∀ d : Fin 10, charge d.val = weight 16 d.val := by decide +kernel
  exact congrArg List.sum (List.map_congr_left fun d hd' => he ⟨d,hd d hd'⟩)

theorem charge_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    12*total delta ds ≤ total charge ds ∧ 22*total threes ds ≤ total charge ds ∧
    74*total sevens ds ≤ total charge ds ∧
    8*total delta ds+9*total threes ds+7*total sevens ds ≤ total charge ds := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : 12*delta d ≤ charge d ∧ 22*threes d ≤ charge d ∧ 74*sevens d ≤ charge d ∧
        8*delta d+9*threes d+7*sevens d ≤ charge d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons] at h ⊢
    omega

theorem total_shift (f : ℕ → ℕ) (hf : f 0 = 0) (m t : ℕ) :
    total f (Nat.digits 10 (10^t*m)) = total f (Nat.digits 10 m) := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [total, trailing_digits m t (Nat.pos_of_ne_zero hm), hf]

theorem scaled_candidate (n c H V X : ℕ) (hn : a n = n) :
    let ds := Nat.digits 10 n
    let h := total delta ds
    let v := total threes ds
    let x := total sevens ds
    let g := 10^c*2^H*3^V*7^X
    h ≤ H → v ≤ V → x ≤ X → g ∣ ds.sum.factorial →
    let Q := ds.sum.factorial/g * 2^(H-h) * 3^(V-v) * 7^(X-x)
    10^c * Q = 10^(total fives ds)*n := by
  intro ds h v x g hh hv hx hg Q
  have e := Nat.div_mul_cancel hg
  have en := fixed_product hn
  change n * (ds.map Nat.factorial).prod = ds.sum.factorial at en
  rw [denominator_decomposition ds (fun _ hz => Nat.digits_lt_base (by decide) hz)] at en
  apply Nat.mul_right_cancel (m := 2^h*3^v*7^x) (by positivity)
  calc
    10^c*Q*(2^h*3^v*7^x) =
        (ds.sum.factorial/g) * (10^c * (2^(H-h)*2^h) * (3^(V-v)*3^v) * (7^(X-x)*7^x)) := by
      dsimp [Q]
      ring
    _ = ds.sum.factorial := by
      rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hh, Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hx]
      exact e
    _ = _ := by rw [← en]; dsimp [h,v,x]; ring

def decimalTotal (f : ℕ → ℕ) (n : ℕ) := total f (Nat.digits 10 n)

theorem decimalTotal_step (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    decimalTotal f n = f (n%10) + decimalTotal f (n/10) := by
  by_cases hn : n = 0
  · simp [hn,hf]
  · simp [decimalTotal,total,Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]

/-- Nine bits per three-digit block encode its decimal weight. -/
def chargeTable : ℕ := 0x88c2600f776b699ec35b2da13017c3bdcad263aed5cae803e1dee66e3257cb252a95eeef73375a6c05aaa5389c76b95b8d364ad9569f49249b4d264b016ca34c230fe7f67b1d7cb555a611a813a1d186bb592a53e8c409d4d0685b2b94a9c491fce8682d96d6cae52a71247f3a1a0b65b84c05f0ef72b498ebb572ba02f97839dbaca5facd4ca67c3c1cede6a3056caa4ea75dee76f35596b856a85289472b75a8cb60ab9469745229a4ca60ae15c9b48210ee7763afd6cad51a410a79361b176b3552852e843c9b4c060572993a94451dcd8602994d5ca64ea51147736180a653803e1dee66e3257cb252a95f0f073b79a8c15b2a93a9d77b9dbcd565ae15aa14a251ccde6ab3184af52261168b6e35196c25c295348e40a0592c15c2bd4a92439ecdc6e5f2d95aa44d21cf8703198d64aa50a611c7b38190ae5752a75288b409b8c657251294a9d4a22d026e3195c944a7bbbdccdd69b016aa94e271dee76f35596b856a85289473379aacc612bd489845a2dbad56630d72a64da3d048269b2d84b957a7122853c1e180b857a9938893f1c8ca655aab5489b489f8e6672d16952a14c23d0a723396c9c4e4e25116823c194b44e20905389445a08f0652d138824176b95b8d364ad9569f49249cadd6a32d82ae51a5d148a6e35196c25c295348e40a05a6cb612e55e9c48a14f07864b0570af52a490e7b371b96cae52a71247f3a1a0b65b55a8d3491439d0d25d281413e9747214f6682e94488444922902783716ca0441b8dd248a409e0dc5b281106e376d34992c05b28d308c3f9fda4ca60ae15c9b48210ee7764b0570af52a490e7b371b980b857a9938893f1c8ca655b2b94a9c491fce8682d96d469b49224fe6c3095490484c2410e7e3a184ac4a1e8f518843d9c8d055250f862313f9dcdc652d9207a3112090fe7737194b6481e8c4482467b1d7cb555a611a813a1d18ebf5b2b54690429e4d86c5f2d95aa44d21cf8703198d6aad5226d227e3999cb45a55a8d3491439d0d25d281413090439f8e8612b1287a3d46a14f87334958963f190c902793819cba4a1f8cc4c263a1b0c65a280f464260c864e86c31968a03d19098321961aed64a94fa310275341a176b3552852e843c9b4c060592a94298471ece0642b95d52a14c23d0a723396c9c4e4fa5d1c853d9a0ba512211118843d9c8d055250f86231409e4e0672e9287e3313098ea6d3216ca23e1989c341a34180ae4e220c44c1a06834d0602b9388831130681a0d5b2b94a9c491fce8682d96d5ca64ea51147736180a65352a75288b409b8c65725129389445a08f0652d13882414922902783716ca0441b8dcfe7737194b6481e8c448243a1b0c65a280f464260c864d0602b9388831130681a0d2d94c94411b890320d00000b653251046e240c83400005b2b94a9c491fce8682d96d5ca64ea51147736180a65352a75288b409b8c65725129389445a08f0652d13882414922902783716ca0441b8dcfe7737194b6481e8c448243a1b0c65a280f464260c864d0602b9388831130681a0d2d94c94411b890320d00000b653251046e240c8340000

def blockCharge (d : ℕ) : ℕ := (chargeTable >>> (9*d)) % 512

theorem blockCharge_table : ∀ d : Fin 1000, blockCharge d.val =
    charge (d.val%10) + charge (d.val/10%10) + charge (d.val/100) := by decide +kernel

theorem charge_step (n : ℕ) :
    decimalTotal charge n = blockCharge (n%1000) + decimalTotal charge (n/1000) := by
  have ht := blockCharge_table ⟨n%1000, Nat.mod_lt _ (by decide)⟩
  dsimp only at ht
  rw [decimalTotal_step charge rfl n, decimalTotal_step charge rfl (n/10),
    decimalTotal_step charge rfl (n/10/10), ht]
  rw [show n%1000%10 = n%10 by omega, show n%1000/10%10 = n/10%10 by omega,
    show n%1000/100 = n/10/10%10 by omega, show n/10/10/10 = n/1000 by omega]
  omega

def exceedsCharge : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, cap =>
    let c := blockCharge (n%1000)
    if cap < c then true else exceedsCharge k (n/1000) (cap-c)

theorem exceedsCharge_sound (k n b : ℕ) (hh : exceedsCharge k n b = true) :
    b < decimalTotal charge n := by
  induction k generalizing n b with
  | zero => cases hh
  | succ k ih =>
    rw [exceedsCharge] at hh
    rw [charge_step n]
    split at hh
    · omega
    · have := ih _ _ hh
      omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def halfCap (s : ℕ) := allowance 16 s - spend s - 1
def tens (s : ℕ) := s/5 + s/25 + s/125
def divisor (s B : ℕ) := 10^(tens s)*2^(B/12)*3^(B/22)*7^(B/74)

def halfRows (B u : ℕ) : Bool :=
  (List.range (B/74+1)).all fun x =>
    (List.range (B/22+1)).all fun v =>
      if v < 2*x then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x || B < 8*h+9*v+7*x then true else
          exceedsCharge 12 (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x)) B

def checkHalf (s : ℕ) : Bool :=
  if s < 45 || (27 ≤ s && s%3 != 0) || (54 ≤ s && s%9 != 0) then true
  else if allowance 16 s ≤ spend s then true
  else
    let B := halfCap s
    let g := divisor s B
    s.factorial % g == 0 && halfRows B (s.factorial/g)

theorem halfRows_sound {B u h v x : ℕ} (hc : halfRows B u = true)
    (hh : 12*h ≤ B) (hv : 22*v ≤ B) (hx : 74*x ≤ B)
    (hvh : v ≤ h) (hxv : 2*x ≤ v) (hxh : 3*x ≤ h) (hc' : 8*h+9*v+7*x ≤ B) :
    B < decimalTotal charge (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x)) := by
  have rx := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega : x < B/74+1))
  have rv := List.all_eq_true.mp rx v (List.mem_range.mpr (by omega : v < B/22+1))
  simp only [if_neg (by omega : ¬v < 2*x)] at rv
  have rh := List.all_eq_true.mp rv h (List.mem_range.mpr (by omega : h < B/12+1))
  simp only [decide_eq_false (by omega : ¬h < v), decide_eq_false (by omega : ¬h < 3*x),
    decide_eq_false (by omega : ¬B < 8*h+9*v+7*x), Bool.or_self, Bool.false_eq_true,
    if_false] at rh
  exact exceedsCharge_sound _ _ _ rh

theorem checkHalf_sound (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkHalf (Nat.digits 10 m).sum = true) : False := by
  let n := 10^t*m
  let ds := Nat.digits 10 n
  let s := (Nat.digits 10 m).sum
  let B := halfCap s
  have hsum : ds.sum = s := by simp [ds,n,s,trailing_digits m t hm]
  have h₃ : s%3 = 0 := by
    have h := three_dvd_sum hn (by change 27 ≤ ds.sum; rw [hsum]; exact le_trans (by decide) hs)
    change 3 ∣ ds.sum at h
    rw [hsum] at h
    omega
  have h₉ (hh : 54 ≤ s) : s%9 = 0 := by
    have h := nine_dvd_sum hn (by change 54 ≤ ds.sum; rw [hsum]; exact hh)
    change 9 ∣ ds.sum at h
    rw [hsum] at h
    omega
  have hb := fixed_budget 16 m t (by unfold digitEstimate; decide +kernel) hm
    (by change 8*_ ≤ 16*total nonzeroPlace (Nat.digits 10 m); omega) hn
  change total (weight 16) (Nat.digits 10 m) + spend s < allowance 16 s at hb
  rw [← charge_eq _ (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hb
  have hB : total charge ds ≤ B := by
    change total charge (Nat.digits 10 (10^t*m)) ≤ allowance 16 s - spend s - 1
    rw [total_shift charge rfl]
    omega
  have hsmall : ¬s < 45 := Nat.not_lt.mpr hs
  have hsieve : (decide (54 ≤ s) && (s%9 != 0)) = false := by
    by_cases hh : 54 ≤ s <;> simp [hh,h₉]
  change checkHalf s = true at hc
  simp only [checkHalf, decide_eq_false hsmall, h₃, bne_self_eq_false, Bool.and_false, hsieve,
    Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬allowance 16 s ≤ spend s),
    Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hg,hrows⟩ := hc
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hh,hv,hx,hcomb⟩ := charge_bounds ds hd
  obtain ⟨_,_,_,hvh,hxv,hxh⟩ := signature_bounds ds hd
  have hg' : divisor s B ∣ ds.sum.factorial := by rw [hsum]; exact Nat.dvd_of_mod_eq_zero hg
  have he := scaled_candidate n (tens s) (B/12) (B/22) (B/74) hn
    (by change total delta ds ≤ B/12; omega) (by change total threes ds ≤ B/22; omega)
    (by change total sevens ds ≤ B/74; omega) hg'
  let Q := s.factorial / (divisor s B) * 2^(B/12-total delta ds) *
    3^(B/22-total threes ds) * 7^(B/74-total sevens ds)
  change 10^(tens s) * (ds.sum.factorial / (divisor s B) * _ * _ * _) = 10^(total fives ds)*n at he
  rw [hsum] at he
  change 10^(tens s)*Q = 10^(total fives ds)*n at he
  have hQ := congrArg (fun z => total charge (Nat.digits 10 z)) he
  change total charge (Nat.digits 10 (10^(tens s)*Q)) = total charge (Nat.digits 10 (10^(total fives ds)*n)) at hQ
  rw [total_shift charge rfl, total_shift charge rfl] at hQ
  have bad := halfRows_sound hrows (hh.trans hB) (hv.trans hB) (hx.trans hB) hvh hxv hxh (hcomb.trans hB)
  change B < total charge (Nat.digits 10 Q) at bad
  rw [hQ] at bad
  exact (Nat.not_lt.mpr hB) bad

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem halfRows_intro (B u : ℕ) (h : ∀ x : Fin (B/74+1),
    (List.range (B/22+1)).all (fun v =>
      if v < 2*x.val then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x.val || B < 8*h+9*v+7*x.val then true else
          exceedsCharge 12 (u*2^(B/12-h)*3^(B/22-v)*7^(B/74-x.val)) B) = true) :
    halfRows B u = true := List.all_eq_true.mpr fun x hx => h ⟨x,List.mem_range.mp hx⟩

theorem build_half (s B u : ℕ) (hB : halfCap s = B)
    (hg : s.factorial % divisor s B = 0) (hu : s.factorial / divisor s B = u)
    (hr : halfRows B u = true) : checkHalf s = true := by
  unfold checkHalf
  split
  · rfl
  · split
    · rfl
    · simp only [hB,hg,hu,beq_self_eq_true,Bool.true_and,hr]

private theorem half_45 : checkHalf 45 = true := by
  apply build_half 45 359 215580637218074028285172788 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_48 : checkHalf 48 = true := by
  apply build_half 48 375 266334478665986313801453467232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_51 : checkHalf 51 = true := by
  apply build_half 51 383 332784931093149899094916107306384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_54 : checkHalf 54 = true := by
  apply build_half 54 399 4127198715417245048575149562813774368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_63 : checkHalf 63 = true := by
  apply build_half 63 431 29538812722011812587324025265140563354209430564608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_72 : checkHalf 72 = true := by
  apply build_half 72 471 9050893626410325149203404754167305254631441893911954701254656 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_81 : checkHalf 81 = true := by
  apply build_half 81 495 71404745442702568625887710873386760740994646817565501902349403774433624064 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_90 : checkHalf 90 = true := by
  apply build_half 90 511 30499932168774527481608120811020351705792772042437408018005713892496607627855105292763136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_99 : checkHalf 99 = true := by
  apply build_half 99 535 22808013015250782481726384352062713632077026045690478334438317837675843090702676109749023056866247180288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_108 : checkHalf 108 = true := by
  apply build_half 108 551 5395491451657854035684127581477554527240805919403748825497486779914043650484501738225141757419531223000399468986105856 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_117 : checkHalf 117 = true := by
  apply build_half 117 567 40425573351644515157080481980530544300103531558371218709864636888867976933241404211730787867733074545237494984012945454826844158164992 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_126 : checkHalf 126 = true := by
  apply build_half 126 575 8051887603288963749818667242607599131050722313414223383488339662268293562065282307128578883072358855378753087072300903059430473051938845970785107968 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_135 : checkHalf 135 = true := by
  apply build_half 135 583 456614707717132662093833547171429253927165656372732965945915071559186355009352375392037649129913249404417184575084965142370178826825715745408533739597984073716334592 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_144 : checkHalf 144 = true := by
  apply build_half 144 599 22427867939933755019706564990746931777977404966688824493891562421304991213440651224856064743232484291108673052122345908545506437092068355979532219028159162833697912884867403469553664 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_153 : checkHalf 153 = true := by
  apply build_half 153 599 810732143227244658720377319682680347699640514602581653984343598938128147730670098442811483215405615410861160470565977792473490729699778270648890358797254798422414688859462073037073383550035949518848 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_162 : checkHalf 162 = true := by
  apply build_half 162 599 496900170973052320808235065219066124116666858164506747787353480320273660803820608085613380209110770407921326703164135278836354686774783493605698542058376991390370236961058565402494430096730678761315643126565870501888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_171 : checkHalf 171 = true := by
  apply build_half 171 599 501475961970401389294587399549815910067477519594090681908023613436857265154812085856914982549415338336452952216203573475166282925260547076457509408552658779247349971619658860767920008122772009887131417075993288320267273213359530442752 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_180 : checkHalf 180 = true := by
  apply build_half 180 607 40589475937344412309415620595945563107997388322879669653031919360461404704187762150508750517153816862197406044121158685437497525301272333287855682252950005798776281077167897768538286897246544821876967644530364008511456888234867854097333196100693131264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_189 : checkHalf 189 = true := by
  apply build_half 189 607 1029385987761956807546158517778383146559022445543853809808506022642994679928498077351046774419718959025488277518268080459889659789278789853350023869618147806614487814708067742864130782663383318778928537204212212052398617278707774252775185348108065544847537899777172701184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_198 : checkHalf 198 = true := by
  apply build_half 198 599 8007142967209014746058329639988276644116234319558634358677050946580221518182979317487175718086363561195638499102723029446120941042275580239333280901520740598181028673131802085679251230981862829237059843964921153925403598532801966654896248110598019936369179792311437499715342688245887533056 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_207 : checkHalf 207 = true := by
  apply build_half 207 591 98365999407371925305513632296462251072258687281399874853610390152059793199392220424749397237083784926825367124347545569154262063628161098573802094693163693057625179895701803020473437981104772516403023179183591848640374606127560826315003484603797632519218932954489641717374903857958418629315879603262269161472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_216 : checkHalf 216 = true := by
  apply build_half 216 591 850311061345414643684018009139828829545470476778475616725061000478242226647924307427448958896343272218081341781195470933413527684447853193835711404763288632638394724407445893944945573507745761420282695197479530504146714913055378952048197046775466661909499872064111564904987957036622359097041092277895761376453294444849695555584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_225 : checkHalf 225 = true := by
  apply build_half 225 583 2137329573970413950848322836358039717910640166675131436368389459289058753619373637986891735255175297837522147759455804518840795861312828254400023423771752088081135606689404567569514712963494057629192493357716477348196269980045317704560409377528117553300913137010017031080240963700089810648260253473204171454478205907255678849086413154242502066176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_234 : checkHalf 234 = true := by
  apply build_half 234 575 769494811175449531871406670086336628673085401434723426176478435261141274953911477118986481034947478072792079993148016834757537634532183308621081360164336382451195943196306941499026316903167226689129630692888967900917388930167863527707999353106234218121757780224884529907163232422365643451254728154053876285675165615444482679111005061660872470715889799525960878391296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_243 : checkHalf 243 = true := by
  apply build_half 243 567 58705655744677742042649680784690398799844333266075067872974401185066019101043303777591905248753708797648398060470882421621215236750730210493052398268728419444092537969858496550997889645821943835492559388667767848719838794421569681261303325551343969608111890015840765704957708522717608852711313750212411110588988706191300642063007553285888171216123694510455195815451671851926318248624128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_252 : checkHalf 252 = true := by
  apply build_half 252 559 41645032858927728470677023692669657067061125154274065920405211938950073165289443013296290977870626120104300232501469152639693745947950686286908594159140718826900678807062489608837117373245859774209726996963491533941772544109762706457624512820806782907098903554932175300103285459808212159930141969818019556161241623638322470511961036533305132944050645942208729032586078491425622315702166765638968898748416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_261 : checkHalf 261 = true := by
  apply build_half 261 551 4071871245798187773826960190039949548964932118349067969410987200471361287611692507554124168553194118454649128332441488730810180821078844975352000021547998484341483142166504287164621248188174164311963976713736590953052414362074885865466983095537222593790791467151132920865803934617870538523916261703866499028745432500157471935366979427438810576938308569112710604921881162559560577773789291805748390515742455734106276640063488 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_270 : checkHalf 270 = true := by
  apply build_half 270 535 1628155438271750555360701595677887745624550097163406034101500882890468046232741434015539044207686010141981830069552621621268017283757026857619635446185482488322210957762980688852813549369030398402307102140906506451904929804996805748189621498150560443682951797107648928146803528477689129751239495010946717891954401501819667302718474831358775576032485280751094638342092852484864910845112439953375586804033783292552363748022873024831877894681657344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_279 : checkHalf 279 = true := by
  apply build_half 279 519 878352948446759276184414775282463714952700414466356913629933490653215105476281121797965768411941148616994601252361884798545547331950891929759779160169236568438201632232165824536879407829421265443658300112561731053373986886599085834315131561637889511557472907485762067572639515542535965741267401214966921689182040821334434662951949645956435403279231941103956289792808575511501250688374322163555699812295942087543313900594472382551204431058798353313746751112532197376 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_288 : checkHalf 288 = true := by
  apply build_half 288 511 1477408563245946364005389279096995538013696316592103047687453502530026944135852969455013226746199642772611631361145423637759094323439064900689491783251040299468885947310848302932804493801210386355731830960098447524103829580882281668774087630948224614832426751653547650867382918748480148015862282282630449391459260107857411424484290936273666783054080551367539866464568927133467898680394805530750609469251899679789467066704732443482439518068141894093155892048835586899751461483223185358848 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_297 : checkHalf 297 = true := by
  apply build_half 297 487 2820581585093635983225711531177157292379964476356195873572027354858275813277316927891199856958393265682423826348181194410031745678727262477523250833553485629483196179338447810225481069597827738617541816707591974645671770923917147510112900164433629369138643724016171256865927895064172051396289090013709874120639450865026500865566481205542564466053911067117800390538653047281151355168817232025719821535174788527780381338499303681232500859617390582427147865923573701857103977374487602034286768146969960147582976 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_306 : checkHalf 306 = true := by
  apply build_half 306 471 353516378989959215995580509940822735200394082588103322384697652079293142181683565001605424135203350048969318343173285116548112371381138036107370157662102697886820467007693597352987948195680004380695491857520868211270210066506649290415392564601542736178633065859163180997125156931243080500726709702232809255693224610748908804612693182648574553265751971233614188579764091426759383106839561349968638878350145668489611274455447537853557772000691283862093436735552320056711036420391041560519131145204145932691154038563073033358016512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_315 : checkHalf 315 = true := by
  apply build_half 315 455 1154249177918017799929231424231365869847976932169891482212608566828211881519703469172331726432619563677401352797823534665335192632075022330593273451206733555271508269215213804340941352917798626644513099635899952685650664213124744641263807841463587411178540380574964080165080932393728468614187301049461891425496457019269686897519655728046695080677867353924944680069617272059012159572471373536604654868287424796863486582655637665605731926809898087632644025533301522901776639665309864912786043093174711715025533830722489624012958359340249265441221902336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_324 : checkHalf 324 = true := by
  apply build_half 324 439 170518469967171238358259901230833904412145011727346010681247815965766477457447928384996125759838692331553506487975735655359802917565237470036667308862775244001434325850245958221253112695541811019476045911073494575481004061793243867662420001611503781509307779319957018368164882819246077326253414431368350756867639567714577615483154718850449564237899095129129870362911861070548561325765710635847942577392057762337361917599557777897290489294462433268382449287447686738213236385736176708639039303155912857585692300877981043728882746431220519182108709964326749875756089301008384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_333 : checkHalf 333 = true := by
  apply build_half 333 415 92383705853305163064560306273022700800237021669283030642635579111613469440648130764269689060292422473324321314139064968038242872319091718951891840608112166146495620001559434887875860403778281134379433090119622354596199438361668899417328628507546324074420013730376848743260047555871314299387528244419287257722386088071747226221216149365132057898343805526804606431191789776394643543276308235214124365557116346258608798971696852976817587130231599404108674017649374997959397756676795491442476233504378832733012063272537269442948585657811302385469598087823440272056420941697079671741656530746867712 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_342 : checkHalf 342 = true := by
  apply build_half 342 399 106355909981180878100072575180877967849289254873330838426898774498544095246077697573199221739828220838999974969627993002678349718357534747410544819040280245852417041554508534001082920432581443588073667026912473237771340365542584967318312375047513960933684920983774510341871561774122480921688018945732773184896826117617970446844940433844494466661540177899897390368558995198231248044517221956134538008467680644230470779425960021698294819076376672002656481360899078649105584469842174599462214489846529199153185785858524658272234336137670460365419568542461480997848336023841297393603465025975477824030208239904407683072 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_351 : checkHalf 351 = true := by
  apply build_half 351 375 93067904774706759369671911845933029662685860866660174021572696360395506787676023300453495092231992414295349097919880455017925069988564970566411043168437545458096606893602157289907004818999049041635797765694492184227364463244378478228871297442757126943368305585404023841053926364764790412091007180691635139505177735366034280068225593745722228155448588193387301647356574545902126534006134707679703581461164432950003706815758740511880443516673034968957033272525381868442366856524780115807608672901301310484196377185462359050938227173142760671631390236268730934564989404918678744323892338570235605460081785241151539365716129347554376679424 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_360 : checkHalf 360 = true := by
  apply build_half 360 359 7178379209176880492025593456060199711452061919583201485668224627425859037582342668346563500084112647357789755894138287338191383184524228859502574344027380710809117947104665766067054360131173109235302525240719056044974930322190040772630909287664261773175273821565938506759331364295639519160258295095680043916716676702050606417453777478218387964701590221757660809875050283027128395980367648029760649259521282247601485266753113914236343555463446854038396014870177567129068976733963962975725913108918274147150516157758456479410461275275156604066999140245863358687673979440310460513452412141892006847874314350327105033963103189541376969811904074789138737867522048 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_369 : checkHalf 369 = true := by
  apply build_half 369 335 990251760091108772313416891656411598966721886247228705616583908887501503949085918733748508879691614461853204239889192599726463462647296523424960443125506682160386629233135917593235632386540746881641477444499234933475887685522129004715730689509272412362749686646010059979292840395051238848072103567163811322472007251810856325163824090920926110927400278319189782030006653123600340871651899886006093672949102692810742424175873866403386560302403840947778995407482618973011768361549893075761750188788906261045766027052676144246596212043268839033914726232313475135368439892476858497020984300230399239002691992157000407974472287295488507633876533293967312603577840217573614716355371597824 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_378 : checkHalf 378 = true := by
  apply build_half 378 311 170089748630531100578662422790403207061215185147397728391803844049411081406284057294479818144926547327035373727831683818280282078235202147861001984288963529897070967900452913012990624915225658998600351530791652523901598039749192872862479048088842873537326934879291610571273791186807830322250523867480693229963141060599399973577284361732149954527123979476460653875605867965911073081617711185736577822365047515270924483847974172455728585129883236518973198994772391818898207541092927290264400397844647500037527326618085407388226901618049209029787925733769798605800078639221368299189628604069921726087230140901468569644509319320141666300146974829348934580447586266293633530790716457208418180386637924532224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_387 : checkHalf 387 = true := by
  apply build_half 387 279 75993915708650032081424603192846013072954795444923736283284914650064405457419614744413009418400041090211071494074591097252244896728709331137303183597518069359833029490461438150726069567886198808771244449966091839388212063045944758775102992638488207977200606923793643078914284907498912643975529433533194932198025683423770397206553788111295979966011126452638998910616658408664613403124384474431983062056038601111716086371659934201843804066942564115387032206209241918696726035839297974512349634221344777121493956346268286398550727915631087711927691935537687753305938718329924606299757790676057076346648087142712624977949206045446385095270155672346061795593083143931311937733469644683678033981081330724855041773563653647581052928 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_396 : checkHalf 396 = true := by
  apply build_half 396 263 1992736524467185647717437349929955191003312570261219248753790899656636549244313355213319968923351828844833792089455356656521505895073543261978581018198070023094120142026850656255679021585726543824860990896688845445175905273259672023699922267494993097853583356486537700248148552501075566233972036966382841351181166248366061803538105632865087946460760917455616591317615368541653791640056395498533896029823385547598752104860395184790134402383186163261922303646604600186191058787723918430872313162474347460557760721710281078082807526579288536023954895815027181218932592680920400949416462837804622467119405414536100717408965765479222226967194972996951964175299622746382855132934155330446654577177670657120940777385465166369687506436147408265171460685824 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_405 : checkHalf 405 = true := by
  apply build_half 405 239 6409873416128386097263654248802104751743916053754221573944000471628375467809248893911737620175697588484418417383174808414936733845399898901031629681715057853576060718737193661876669960383856356681391244377593452128894107250945238158132747145065984881991900037643868816928281936880835899660862637143070914613192247215415000532549736591853493775484887739641660891958971162972320526752907229017470583995061328305141194729191213392433788979738925777447210061340178737126327100504583950658348783599269893121517958587118211773060988906399883101860025631702882527717235348867354611415632141178104046412261871765202323776309535090275740735369801388195643838380801867473133282511796946262482038353677700318862743275058244192992959035476113486617599776533673239947766530190606336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_414 : checkHalf 414 = true := by
  apply build_half 414 207 17624059096500791507188605468891905441481334467071419114757813023554501116114307927045497833166342641226659177935554674516602414853292005558911535575777827526793873979526748115477838396390287018059632325250853565284037749953164815816557161416442362002777917228276933419956450732568698117890628083711833382865581711410230992857957597031025899362517769021274988024559648091332709586477492428354407183455309864279955863534260108643737381307024998977247613883295054955063515797310552236406849859402519232703126292721601258316473800812380442360477829451501197174682068132227137272374099604380866765782309849008053228703652534399666270780262875220547728167521626674014995311310688140562039240745558782478050456597377818226676711840123439239955715155405539466002883840874764123393662636246676205993984 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_423 : checkHalf 423 = true := by
  apply build_half 423 183 841664826230658299368207012226940483799590555428565915735531428838972083405698471513627015693203341034334901113607221249577069950890228309980928092958526463156982358340470990501266287437081294756193456381044256016171154773588376463374945632431927839195190935775250753038500814368083842699285912097629612354190432087213946889495839290221415829905104731530676594209054337781044580577585502614654760514724196430902448280894307550086836321523124785396220354786516276777700304936441099039121089227103452892430733332454297750502128938017421838485499239424561777006686147077319393402523004981710994792222963953560743223198862270240130849892763738486650174619193829354614840132317482721631532085920309177531919809395255461844730956112902599563041082999165927041297688074329845592951755404210708135288601970689001813134278656 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_432 : checkHalf 432 = true := by
  apply build_half 432 159 4866796854099431247013553633371051856677863990581847058534496294354432689530086241568656051997372434060236439676680818912965820956377784220687456731634577343836073492565785426855681660536642357140592938701952302290760681221495843845796270385362675780237414988430546560188035730463323929081337757940087779418978257527769676554888531224246387247758251007606571915974526403531218670574619756550012996069539109563138170517389083682693403436917639859170115221242352541793708561230608298380975271196538771880062045013962794526763894814392219052374365129945091931686619580967707403118001338032853390511624944897923691375850903235571198347452877595184151383692331556769808405368689362489396783543662858922394595264172628364351701931407943081716467575555337117130901726053836407959730617035399902203779391334212291847060376130792459969438769217536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_441 : checkHalf 441 = true := by
  apply build_half 441 127 14254056005846487611395808624718481007206804940460586269067210076527935365811746300402960000561893392164393586554483469706482528588295880928904965010626513187287179527854703509576183875168451560723867955095368645939200381166775962000470152387994416646367304342590060832759983703038891770540541597265389347317726844717603612160727809179747634393796130578353332949334133209593080301581743871308132892310295370039946100700740071015211019042614162324911312784410618746500728506316057337471453347913052817001627280716340486047739419517876783893321559037329852330335150829667010119858317369664395435616289215916801451373536496988482885355630902035643935229810892540687610555729954196212533968794943463017603772638694516807334355134877030790047216277335993668970499099972443055959466207945813645781512682548805901208032770914724542032949055450070147137333634489770835968 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_450 : checkHalf 450 = true := by
  apply build_half 450 95 238834977556304103194542706418730627160192248843839701219302181100547426378339499366825822350424205056021429735979168015027262232780831820551522489271269670003471102023014232835059416758481151951582648704383579614955861580984193648320312099450769009545769485298497173361667822718127702603472145512072923745931387818330889055537422747396678000494907204907152648351541314211389715704039242944877331117608282705267712761526631135763825917661889244424362786019684082841420199082321260074668739822411541954718462407106548120275660049808798501957565964809421218516704715720439350214199748684126816212362184810964954041802379401249180011037210254739267068846943107042474305227887297036804218749307494412548290291138448693747142345243726493708788013959538868292156008507376910182326003646681033568990352374897238289423834929029226428417820187173490052610207891535930315369226370098082074329088 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_459 : checkHalf 459 = true := by
  apply build_half 459 63 5029653942529297681231457801306509690934341450123061932422168734592151602086197486956713230984576516567052665411928652020045908443685115148520520418310955770620727903125252899591325722527295959156240313203067368985215045552084599507594515150875098309352011762892681390595795218605627461393634153651320987443387648565256678798835175620403398828227365487636873024934600087925847614752123713949548170932024546337684027990631679056046565931989474626177357844268421212791754284253730501381784876018931403298518319937224125500545739318812768127181690125556321204291450683764884294108898341730677369571076983801166160059231706962526239214000306582693149409477377701422180666482441964240765851043270722315449660147433301266299867174312797274301703913920254800672953744860378179440651501148336062583068188802454266763238456984449237226106438562532188040533014563543649396987070383123011059890115999387704813520167108608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_468 : checkHalf 468 = true := by
  apply build_half 468 39 601617774237291319303313628813174540698054752244408909881890465065256320402201848552395412530421266055891443925258169605545401781381319588410524217797107341312410254097564315903224449545138373045750796871405765128609678801185324648115712486642543521893429542766907990235576540250983332683121357007448201056247287180463830694323213411045005293874803771701400667008299081426595789542292972395409233169474690492723798629499998245982932654794943624616773679207393030826547898953265519634611192801296537771329784586827498031139271660495554080771134526633550578980631239512716163855274237758572645807585337349509749761868031519505915669105860802795986130977819637924819316990580269560493109924807887117985017636339062130219031143448090609313300383493209080566815738742900295807341068105154947556029188442323275434671000448614296551166316520530473091403920801480892241967440623023887163850447015885966461604268013453915340155607224760139776 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

private theorem half_477 : checkHalf 477 = true := by
  apply build_half 477 7 17108972589718074143952830793629902608076554555453245818343255130543516432376912466379191111965786082205036734049564234861371774961138104459104482535212494659899522507940259887336645113104023424013049368985267957359091851929066647636392705738600295487428650940053510353852459639474359553172800164308378394874578195621283691115658708500040781396853030778257813849856692950471963508932801857372575553419411939681323335748770973750927141300732417102035051697754984343561187933295519151457453789138048055187827977590775000785579513981749607827046276161312517742057997170554688538703689036095806399241086011592997020790226888203087101533653915806041722653430037764243465142432560124591703100088643979486942002854170097571338930915447098888372333024657251637441276280296188483408232272319501403895185152063432262261261612431271509190879459978732133255390601413833379281814639023615443036233836886179885626005055280120422598617062894203619648023806809643832836096 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply halfRows_intro
  intro x
  fin_cases x <;> decide +kernel

theorem checked_half_range {s : ℕ} (hl : 45 ≤ s) (hu : s < 479) (h₃ : 3 ∣ s)
    (h₉ : 54 ≤ s → 9 ∣ s) : checkHalf s = true := by
  by_cases hh : s < 54
  · have h : s = 45 ∨ s = 48 ∨ s = 51 := by omega
    rcases h with rfl | rfl | rfl
    · exact half_45
    · exact half_48
    · exact half_51
  · obtain ⟨i,rfl⟩ := h₉ (by omega)
    have hlo : 6 ≤ i := by omega
    have hhi : i ≤ 53 := by omega
    interval_cases i
    · exact half_54
    · exact half_63
    · exact half_72
    · exact half_81
    · exact half_90
    · exact half_99
    · exact half_108
    · exact half_117
    · exact half_126
    · exact half_135
    · exact half_144
    · exact half_153
    · exact half_162
    · exact half_171
    · exact half_180
    · exact half_189
    · exact half_198
    · exact half_207
    · exact half_216
    · exact half_225
    · exact half_234
    · exact half_243
    · exact half_252
    · exact half_261
    · exact half_270
    · exact half_279
    · exact half_288
    · exact half_297
    · exact half_306
    · exact half_315
    · exact half_324
    · exact half_333
    · exact half_342
    · exact half_351
    · exact half_360
    · exact half_369
    · exact half_378
    · exact half_387
    · exact half_396
    · exact half_405
    · exact half_414
    · exact half_423
    · exact half_432
    · exact half_441
    · exact half_450
    · exact half_459
    · exact half_468
    · exact half_477

theorem half_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : OMA.S_oeis_a384955.a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  let s := (Nat.digits 10 m).sum
  have hsum : (Nat.digits 10 (10^t*m)).sum = s := by simp [s,trailing_digits m t hm]
  by_cases hs : s < 45
  · exact fixed_below_45 (hsum.trans_lt hs) hn
  have hw := fixed_budget 16 m t (by unfold digitEstimate; decide +kernel) hm
    (by change 8*_ ≤ 16*total nonzeroPlace (Nat.digits 10 m); omega) hn
  change _ + 8*Nat.log 10 s.factorial < 16*s + 8*(s/4) at hw
  have h479 : s < 479 := by
    by_contra! hh
    have := factorial_sparse_tail hh
    omega
  exfalso
  apply checkHalf_sound m t hm hr hn (by omega : 45 ≤ s)
  apply checked_half_range (by omega : 45 ≤ s) h479
  · rw [← hsum]
    apply three_dvd_sum hn
    omega
  · intro hh
    rw [← hsum]
    apply nine_dvd_sum hn
    omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

structure Signature where
  sum : ℕ
  excess : ℕ
  three : ℕ
  seven : ℕ
  deriving DecidableEq

def signature (n : ℕ) : Signature :=
  let ds := Nat.digits 10 n
  ⟨ds.sum, total delta ds, total threes ds, total sevens ds⟩

def stripped (n : ℕ) := n.divMaxPow 10

def candidate (z : Signature) : ℕ := stripped (proxy z.sum z.excess z.three z.seven)

theorem shifted_a (n t : ℕ) : a (10^t*n) = a n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [a, trailing_digits n t (Nat.pos_of_ne_zero hn)]

theorem shifted_signature (n t : ℕ) : signature (10^t*n) = signature n := by
  by_cases hn : n = 0
  · simp [hn]
  · have d : delta 0 = 0 := by decide +kernel
    simp [signature,total,trailing_digits n t (Nat.pos_of_ne_zero hn),d,threes,sevens]

theorem stripped_a (n : ℕ) : a (stripped n) = a n := by
  exact (shifted_a (stripped n) (padicValNat 10 n)).symm.trans
    (congrArg a (Nat.pow_padicValNat_mul_divMaxPow 10 n))

theorem stripped_signature (n : ℕ) : signature (stripped n) = signature n :=
  (shifted_signature (stripped n) (padicValNat 10 n)).symm.trans
    (congrArg signature (Nat.pow_padicValNat_mul_divMaxPow 10 n))

theorem candidate_of_signature (n : ℕ) : candidate (signature n) = stripped (a n) := by
  let ds := Nat.digits 10 n
  have hD := Nat.div_mul_cancel (denominator_dvd ds)
  change a n * (ds.map Nat.factorial).prod = ds.sum.factorial at hD
  rw [denominator_decomposition ds (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hD
  change stripped (proxy ds.sum (total delta ds) (total threes ds) (total sevens ds)) = stripped (a n)
  generalize total delta ds = h at hD ⊢
  generalize total threes ds = v at hD ⊢
  generalize total sevens ds = x at hD ⊢
  generalize total fives ds = w at hD
  have he : ds.sum.factorial = (a n * 2^h * 10^w)*(3^v*7^x) := by rw [← hD]; ring
  rw [proxy,he,Nat.mul_div_cancel _ (by positivity)]
  have hp : 2^h*5^h = 10^h := by rw [← mul_pow]; rfl
  have hh : a n * 2^h * 10^w * 5^h = 10^(w+h) * a n := by rw [pow_add, ← hp]; ring
  rw [hh]
  exact Nat.divMaxPow_base_pow_mul (by decide) _ _

theorem self_consistent_fixed {z : Signature} (hc : signature (candidate z) = z) :
    a (a (candidate z)) = a (candidate z) := by
  have h := candidate_of_signature (candidate z)
  rw [hc] at h
  calc
    a (a (candidate z)) = a (stripped (a (candidate z))) := (stripped_a _).symm
    _ = a (candidate z) := congrArg a h.symm

theorem signature_reformulation :
    (type_of% @OMA.S_oeis_a384955.main) ↔
    ∀ z : Signature, signature (candidate z) = z → candidate z = 1 ∨ candidate z = 1512 := by
  constructor
  · intro h z hz
    have hs := candidate_of_signature (candidate z)
    rw [hz] at hs
    obtain hh | hh := (h _).mp (self_consistent_fixed hz)
    · exact Or.inl (hs.trans (by rw [hh]; decide +kernel))
    · exact Or.inr (hs.trans (by rw [hh]; decide +kernel))
  · intro h n
    constructor
    · intro hn
      have hs := candidate_of_signature n
      rw [hn] at hs
      have eq := h (signature n) (hs ▸ stripped_signature n)
      rw [hs] at eq
      have ha : a (stripped n) = n := (stripped_a n).trans hn
      rcases eq with hh | hh
      · rw [hh] at ha
        exact Or.inl ((by decide +kernel : a 1 = 1).symm.trans ha).symm
      · rw [hh] at ha
        exact Or.inr ((by decide +kernel : a 1512 = 1512).symm.trans ha).symm
    · rintro (rfl|rfl) <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem self_pow_bound (s : ℕ) : s^s ≤ 4^s*s.factorial := by
  calc
    s^s ≤ (s+1)^s := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (s+1).ascFactorial s := Nat.pow_succ_le_ascFactorial _ _
    _ = s.factorial * (s+s).choose s := Nat.ascFactorial_eq_factorial_mul_choose s s
    _ ≤ s.factorial * 2^(s+s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 4^s*s.factorial := by rw [← Nat.two_mul, pow_mul, Nat.mul_comm]; rfl

theorem many_internal_zeros (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    ds.sum * Nat.log 10 ds.sum < 2*ds.sum + ds.sum/4 + ds.count 0 := by
  let ds := Nat.digits 10 m
  let s := ds.sum
  let z := ds.count 0
  have h := factorial_lt_with_internal_zeros m t hm hn
  change s.factorial < 10^(s+s/4+z) at h
  have hs : s ≠ 0 := by
    intro hzero
    have he : Nat.ofDigits 10 ds = 0 := by
      have h0 : ∀ d ∈ ds, d = 0 := List.sum_eq_zero_iff.mp hzero
      have he : ds = List.replicate ds.length 0 := List.eq_replicate_iff.mpr ⟨rfl,h0⟩
      rw [he]
      simp
    exact hm.ne' ((Nat.ofDigits_digits 10 m).symm.trans he)
  change s * Nat.log 10 s < 2*s+s/4+z
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(s*Nat.log 10 s) = (10^(Nat.log 10 s))^s := by rw [Nat.mul_comm, pow_mul]
    _ ≤ s^s := Nat.pow_le_pow_left (Nat.pow_log_le_self 10 hs) _
    _ ≤ 4^s*s.factorial := self_pow_bound s
    _ ≤ 10^s*s.factorial := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ < 10^s*10^(s+s/4+z) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = 10^(2*s+s/4+z) := by rw [← pow_add]; congr 1; omega

theorem arbitrarily_sparse (m t k : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hs : 10^(k+3) ≤ (Nat.digits 10 m).sum) :
    k*(Nat.digits 10 m).sum < (Nat.digits 10 m).count 0 := by
  let s := (Nat.digits 10 m).sum
  change 10^(k+3) ≤ s at hs
  have hlog : k+3 ≤ Nat.log 10 s := Nat.le_log_of_pow_le (by decide) hs
  have h' := Nat.mul_le_mul_left s hlog
  rw [Nat.mul_add, Nat.mul_comm s k] at h'
  have h := many_internal_zeros m t hm hn
  change s * Nat.log 10 s < 2*s + s/4 + _ at h
  change k*s < _
  omega

theorem factorial_ninth (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod^9 ≤ (Nat.factorial 9)^ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hv : d.factorial^9 ≤ (Nat.factorial 9)^d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simpa [mul_pow,pow_add] using Nat.mul_le_mul hv (ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)))

theorem fixed_magnitude {n : ℕ} (hn : a n = n) :
    let s := (Nat.digits 10 n).sum
    s.factorial^9 ≤ n^9 * (Nat.factorial 9)^s := by
  dsimp only
  rw [← fixed_product hn, mul_pow]
  exact Nat.mul_le_mul_left _ (factorial_ninth _ fun _ hx => Nat.digits_lt_base (by decide) hx)

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem growing_factorial_ratio (C k s : ℕ) (hk : 0 < k) (hs : 9*k ≤ s)
    (hC : C*(Nat.factorial 9)^k ≤ (9*k).factorial) :
    C^9*(Nat.factorial 9)^s ≤ s.factorial^9 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left hC 9
    rwa [mul_pow, ← pow_mul, Nat.mul_comm k 9] at h
  | succ s hs ih =>
    rw [pow_succ (Nat.factorial 9) s, Nat.factorial_succ s, mul_pow, ← Nat.mul_assoc]
    calc
      _ ≤ s.factorial^9 * (s+1)^9 := Nat.mul_le_mul ih (by
        calc
          Nat.factorial 9 ≤ 10^9 := by decide
          _ ≤ _ := Nat.pow_le_pow_left (by omega) _)
      _ = _ := Nat.mul_comm _ _

theorem magnitude_from_sum {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k)
    (hs : 9*k ≤ (Nat.digits 10 n).sum) :
    (9*k).factorial/(Nat.factorial 9)^k ≤ n := by
  have h := growing_factorial_ratio _ k _ hk hs (Nat.div_mul_le_self _ _)
  have h' := h.trans (fixed_magnitude hn)
  exact (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right h' (by positivity))

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def fit (s h v x : ℕ) : Prop :=
  2*x ≤ v ∧ v+x ≤ h ∧ 2*h ≤ s+2*v ∧ 3*v ≤ s+3*x ∧ 7*v+5*x ≤ s+4*h ∧
  2*h+6*v ≤ 3*s+9*x ∧ 7*h+3*v ≤ 6*s ∧ 2*h+3*v+30*x ≤ 6*s

theorem fits_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    fit ds.sum (total delta ds) (total threes ds) (total sevens ds) := by
  induction ds with
  | nil => simp [total,fit]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : fit d (delta d) (threes d) (sevens d) := by
      have := hd d List.mem_cons_self
      unfold fit
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons, fit] at h hc ⊢
    omega

def chunkSum (r : ℕ) := r - 9*(r/10+r/100)

theorem chunk_sum_step (n : ℕ) : decimalSum n = chunkSum (n%1000) + decimalSum (n/1000) := by
  rw [decimalSum_step n, decimalSum_step (n/10), decimalSum_step (n/10/10),
    show n/10/10/10 = n/1000 by omega]
  unfold chunkSum
  omega

def exceedsSum : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, s =>
    let c := chunkSum (n%1000)
    if s < c then true else exceedsSum k (n/1000) (s-c)

theorem exceedsSum_sound (k n s : ℕ) (h : exceedsSum k n s = true) : s < decimalSum n := by
  induction k generalizing n s with
  | zero => cases h
  | succ k ih =>
    rw [exceedsSum] at h
    rw [chunk_sum_step]
    split at h
    · omega
    · have := ih _ _ h
      omega

def doubleSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => exceedsSum (s+1) n s && doubleSweep s k (2*n)

theorem doubleSweep_sound (s k n j : ℕ) (hj : j < k) (hc : doubleSweep s k n = true) :
    s < decimalSum (n*2^j) := by
  induction k generalizing j n with
  | zero => omega
  | succ k ih =>
    simp only [doubleSweep, Bool.and_eq_true] at hc
    obtain ⟨hh,ht⟩ := hc
    cases j with
    | zero => simpa using exceedsSum_sound _ _ _ hh
    | succ j =>
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ih (2*n) j (by omega) ht

def lowerH (s v x : ℕ) := max (v+x) ((7*v+5*x+3-s)/4)

def upperH (s v x : ℕ) :=
  min (3*s/4) (min ((s+2*v)/2)
    (min ((3*s+9*x-6*v)/2) (min ((6*s-3*v)/7) ((6*s-3*v-30*x)/2))))

theorem fit_interval {s h v x : ℕ} (hf : fit s h v x) (_hh : 4*h ≤ 3*s) :
    lowerH s v x ≤ h ∧ h ≤ upperH s v x := by
  unfold fit at hf
  simp only [lowerH, upperH, max_le_iff, le_min_iff]
  omega

def boxRow (s u x v : ℕ) : Bool :=
  if v < 2*x || s+3*x < 3*v then true else
    let lo := lowerH s v x
    let hi := upperH s v x
    if hi < lo then true else
      doubleSweep s (hi-lo+1) (u * 2^(3*s/4-hi) * 3^(4*s/9-v) * 7^(s/7-x))

def boxTable (s u : ℕ) : Bool :=
  (List.range (s/7+1)).all fun x => (List.range (4*s/9+1)).all (boxRow s u x)

theorem boxTable_sound {s u h v x : ℕ} (hc : boxTable s u = true)
    (hh : 4*h ≤ 3*s) (hv : 9*v ≤ 4*s) (hx : 7*x ≤ s) (hf : fit s h v x) :
    s < decimalSum (u*2^(3*s/4-h)*3^(4*s/9-v)*7^(s/7-x)) := by
  have row := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega : x < s/7+1))
  have cell := List.all_eq_true.mp row v (List.mem_range.mpr (by omega : v < 4*s/9+1))
  obtain ⟨hl,hu⟩ := fit_interval hf hh
  unfold fit at hf
  simp only [boxRow, decide_eq_false (by omega : ¬v < 2*x), decide_eq_false (by omega : ¬s+3*x < 3*v),
    Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬upperH s v x < lowerH s v x)] at cell
  have hhi : upperH s v x ≤ 3*s/4 := min_le_left _ _
  have q := doubleSweep_sound _ _ _ (upperH s v x-h) (by omega) cell
  convert q using 2
  rw [show 3*s/4-h = (3*s/4-upperH s v x)+(upperH s v x-h) by omega, pow_add]
  ring

def excluded (s : ℕ) := ∀ n, decimalSum n = s → a n ≠ n

theorem elimination (s c u : ℕ)
    (he : u * (10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)) = s.factorial)
    (ht : boxTable s u = true) : excluded s := by
  intro n hs hn
  let ds := Nat.digits 10 n
  change ds.sum = s at hs
  let g := 10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)
  have hg : g ∣ s.factorial := ⟨u, by rw [← he]; exact Nat.mul_comm _ _⟩
  have hu : s.factorial/g = u := by rw [← he]; exact Nat.mul_div_cancel _ (by positivity)
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hH,hV,hX,_⟩ := signature_bounds ds hd
  have hf := fits_digits ds hd
  rw [hs] at hH hV hX hf
  have heq := scaled_candidate n c (3*s/4) (4*s/9) (s/7) hn
    (by change total delta ds ≤ _; omega) (by change total threes ds ≤ _; omega)
    (by change total sevens ds ≤ _; omega) (by change g ∣ ds.sum.factorial; rw [hs]; exact hg)
  change 10^c*(ds.sum.factorial/g * 2^(3*s/4-total delta ds) * 3^(4*s/9-total threes ds) *
    7^(s/7-total sevens ds)) = 10^(total fives ds)*n at heq
  rw [hs,hu] at heq
  have h := congrArg (fun z => total id (Nat.digits 10 z)) heq
  rw [total_shift id rfl, total_shift id rfl] at h
  simp only [total, List.map_id] at h
  have bad := boxTable_sound ht hH hV hX hf
  exact bad.not_ge ((h.trans hs).le)

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

def boxGroup (s u x w g : ℕ) : Bool :=
  (List.range w).all fun j =>
    let v := w*g+j
    if 4*s/9 < v then true else boxRow s u x v

theorem boxFromGroups (s u w g : ℕ) (hw : 0 < w) (hc : 4*s/9 < w*g)
    (h : ∀ x : Fin (s/7+1), ∀ k : Fin g, boxGroup s u x.val w k.val = true) :
    boxTable s u = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro v hv
  have hv' := List.mem_range.mp hv
  have hk : v/w < g := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; omega)
  have H := h ⟨x,List.mem_range.mp hx⟩ ⟨v/w,hk⟩
  have r := List.all_eq_true.mp H (v%w) (List.mem_range.mpr (Nat.mod_lt _ hw))
  dsimp only at r
  simpa only [Nat.div_add_mod, if_neg (by omega : ¬4*s/9 < v)] using r

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem exclude_45 : excluded 45 := by
  apply elimination 45 8 339475682190214834160325 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_48 : excluded 48 := by
  apply elimination 48 10 14678928497904889429092453 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_51 : excluded 51 := by
  apply elimination 51 9 218349061406335230257750238375 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_54 : excluded 54 := by
  apply elimination 54 10 90265501985378984188553948544225 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_63 : excluded 63 := by
  apply elimination 63 10 1525982787132297473567488805384420078263125 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_72 : excluded 72 := by
  apply elimination 72 16 649404903871115524925563696791134148447200794161 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_81 : excluded 81 := by
  apply elimination 81 18 16942183898720526081649375780881903226872163050826341523035 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_90 : excluded 90 := by
  apply elimination 90 19 5982730109492921683424368743154462482692710860201879455827717070996025 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem exclude_99 : excluded 99 := by
  apply elimination 99 21 73973506849774027735589410182974463878386309027150914851196780058228078862250465 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_108 : excluded 108 := by
  apply elimination 108 23 14466983503095378701528040052946812175339025577306944181939431840314667493637745308368004175 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_117 : excluded 117 := by
  apply elimination 117 25 11948135084604509593334658176151892917795442126454945256956285270681054729582389009938244121379203689425 (by decide +kernel)
  apply boxFromGroups _ _ 10 6 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_126 : excluded 126 := by
  apply elimination 126 26 14053089946651610455957662051966521368965286683997540548963338422039687638629795628914722386217321789824229573378125 (by decide +kernel)
  apply boxFromGroups _ _ 10 6 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_135 : excluded 135 := by
  apply elimination 135 30 219614487054394640062201157312886382106756281954853580037661787813919189804756256642890018313669930281090042545591186460788375 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_144 : excluded 144 := by
  apply elimination 144 34 6242453863134674159280493576873840010336617595295164767181706384337372867078665334825007175585358122771408075310502417124798597543181881 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_153 : excluded 153 := by
  apply elimination 153 35 621844374791766622652142883607411715402570851229214222416418639840819962460072374957927926299231812622331225622542807970188388317883592716286717922775 (by decide +kernel)
  apply boxFromGroups _ _ 10 7 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_162 : excluded 162 := by
  apply elimination 162 38 75020921738568818969529023604777938816360981344040914825974514197382286625588309563317072945554137440544132797867846137655032363574323952359101932023935633009595 (by decide +kernel)
  apply boxFromGroups _ _ 10 8 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_171 : excluded 171 := by
  apply elimination 171 38 104320663643922854064759908597288899011583569565828552454759643749682329682607114026043091346580766956019559781612366432026161110913721907917560553073097102277321370362536116125 (by decide +kernel)
  apply boxFromGroups _ _ 10 8 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_180 : excluded 180 := by
  apply elimination 180 41 232686202693733862599049582035965612475106294718428622210917411512723310310325871966485045372279702732939171781430536230601320038144975906603343915376945110829291708457968783194867235085125 (by decide +kernel)
  apply boxFromGroups _ _ 10 9 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem exclude_189 : excluded 189 := by
  apply elimination 189 42 23231345701785831678400141545873682952114183904401642642877356603183468403568342800202443927909584294707482661500832065027121564615987738504026776585094496747465861096164697905548785436493707022518833875 (by decide +kernel)
  apply boxFromGroups _ _ 10 9 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_198 : excluded 198 := by
  apply elimination 198 46 12449464581211615725224585329684514433592395897160216317436174078325480159916584599536354351148363524555957424295605533801917216681902680420402315515681829419107109493877780667140460247009829964329723844246539110915 (by decide +kernel)
  apply boxFromGroups _ _ 10 9 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_207 : excluded 207 := by
  apply elimination 207 46 100347319634367649842614785278919968251606693584281692928086215326090895107528653238562640114070441074642837367938669823396506574981948584546562159053891972028135085325957565309196677788459771534774166995621871707364890285812426875 (by decide +kernel)
  apply boxFromGroups _ _ 10 10 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_216 : excluded 216 := by
  apply elimination 216 50 119521371482307913992323961467970778051875744043395496785321341565531861712712222440525811369273680088402824040518938205010824117875910113973783778763775311420216651922910323290105282732495322741348316065399291215656608335732050023053156376725 (by decide +kernel)
  apply boxFromGroups _ _ 10 10 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_225 : excluded 225 := by
  apply elimination 225 53 591354853758658894482460632163400534183776220788272197212116792661321917483950600644587228148284702974593611653865620416232961529234055856215008730290677591070671189683542044703727433774882923604435641022532644046193228465002764033727702347122453733579075 (by decide +kernel)
  apply boxFromGroups _ _ 10 11 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_234 : excluded 234 := by
  apply elimination 234 54 1466760960376057424504709608973905161562095226468947955746990388701298913052816135438126796597380794174551597027994150989382076285124774040250933083085909598315026720869337224018347490448801665016462659535492111781660979678515360486408982390514860130180875039923675162475 (by decide +kernel)
  apply boxFromGroups _ _ 10 11 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_243 : excluded 243 := by
  apply elimination 243 55 5139481495622494340427038612939554534329840356090067115824174826791143653560650247663236177796125493590066234163949260140062793499258847586504611963729881755547502323285305147062019837615081220134680369229868779859394258531071984001678207920786647787215151568012686559346852801439851625 (by decide +kernel)
  apply boxFromGroups _ _ 10 11 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_252 : excluded 252 := by
  apply elimination 252 57 358824020587538855057623628638279596963986443049569367220079774189930551264310834357821525763679967852781308082876033855260562083647574392279775880861303064505508590660894886634839664617717136917963697120669557151481151446107832822048815130221925504750428533018853948146305610747290262955157408346875 (by decide +kernel)
  apply boxFromGroups _ _ 10 12 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_261 : excluded 261 := by
  apply elimination 261 63 48341409321898057286803920203477131395360552251203154104797309311101008487740996057989271605016885692238418467668943814471600689495263267535323477588555408595729812347378540682337580612915573975414674136336626673742843854686874391060664799078754806600931145186525724340972887116095630533584943600756001241842415 (by decide +kernel)
  apply boxFromGroups _ _ 10 12 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_270 : excluded 270 := by
  apply elimination 270 64 443891527443897332742467294000302705864797591059576922870483752393502254021432972590097739771389468653020589637673746411456626915258941844163646999408342490904224559897585162499612471583662650649949092470941313618395319127804662421300329547724337097291346303043158205612177103434433831665974121657178264856525013302323060193575 (by decide +kernel)
  apply boxFromGroups _ _ 10 13 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem named_fixed {n : ℕ} (h : n = 1 ∨ n = 1512) : a n = n := by
  rcases h with rfl | rfl <;> decide +kernel

theorem fixed_no_internal_zeros (m t : ℕ) (hm : 0 < m) (hz : 0 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512 := by
  refine ⟨fun hn => fixed_below_45 ?_ hn, named_fixed⟩
  simpa [trailing_digits m t hm] using dense_sum_lt m t hm hz hn

theorem fixed_odd_without_four_eight (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) :
    a (10^t*m) = 10^t*m ↔ 10^t*m = 1 ∨ 10^t*m = 1512 := by
  refine ⟨fun hn => fixed_below_45 ?_ hn, named_fixed⟩
  simpa [trailing_digits m t hm] using odd_sum_lt m t hm hodd h₄ h₈ hn

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem fixed_injective {n m : ℕ} (hn : a n = n) (hm : a m = m)
    (he : signature n = signature m) : n = m := by
  have h := congrArg candidate he
  rw [candidate_of_signature, candidate_of_signature, hn, hm] at h
  have e := congrArg a h
  rwa [stripped_a, stripped_a, hn, hm] at e

theorem sum_le_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) : ds.sum ≤ 9*ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have h' := hd d List.mem_cons_self
    simp only [List.sum_cons,List.length_cons]
    omega

theorem signature_digit_bound (n L : ℕ) (hn : n < 10^L) :
    let z := signature n
    z.sum < 9*L+1 ∧ z.excess < 9*L+1 ∧ z.three < 9*L+1 ∧ z.seven < 9*L+1 := by
  let ds := Nat.digits 10 n
  have hl : ds.length ≤ L := (Nat.digits_length_le_iff (by decide) _).mpr hn
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  have h := sum_le_length ds hd
  have hh := signature_bounds ds hd
  change ds.sum < _ ∧ total delta ds < _ ∧ total threes ds < _ ∧ total sevens ds < _
  omega

abbrev FixedBelow (L : ℕ) := {n : Fin (10^L) // a n.val = n.val}

theorem fixed_count_bound (L : ℕ) : Fintype.card (FixedBelow L) ≤ (9*L+1)^4 := by
  let encode (n : FixedBelow L) : Fin (9*L+1) × Fin (9*L+1) × Fin (9*L+1) × Fin (9*L+1) :=
    let z := signature n.val.val
    let h := signature_digit_bound n.val.val L n.val.isLt
    (⟨z.sum,h.1⟩,⟨z.excess,h.2.1⟩,⟨z.three,h.2.2.1⟩,⟨z.seven,h.2.2.2⟩)
  have hi : Function.Injective encode := by
    intro m n h
    have h₁ := congrArg (fun q => (q.1 : ℕ)) h
    have h₂ := congrArg (fun q => (q.2.1 : ℕ)) h
    have h₃ := congrArg (fun q => (q.2.2.1 : ℕ)) h
    have h₄ := congrArg (fun q => (q.2.2.2 : ℕ)) h
    apply Subtype.ext
    apply Fin.ext
    apply fixed_injective m.property n.property
    cases he : signature m.val.val
    cases hf : signature n.val.val
    simp [encode,he,hf] at h₁ h₂ h₃ h₄
    simp [*]
  calc
    _ ≤ _ := Fintype.card_le_of_injective encode hi
    _ = _ := by simp [Fintype.card_prod]; ring

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

set_option maxRecDepth 8192

theorem fixed_through_180 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 180) : n = 1 ∨ n = 1512 := by
  by_cases h : decimalSum n < 45
  · exact fixed_below_45 h hn
  let s := decimalSum n
  change ¬s < 45 at h
  change s ≤ 180 at hs
  have h₃ : 3 ∣ s := three_dvd_sum hn (show 27 ≤ s by omega)
  exfalso
  suffices he : excluded s from he n rfl hn
  by_cases ht : s < 54
  · have hh : s = 45 ∨ s = 48 ∨ s = 51 := by omega
    rcases hh with hh | hh | hh <;> rw [hh]
    · exact exclude_45
    · exact exclude_48
    · exact exclude_51
  · have h₉ : 9 ∣ s := nine_dvd_sum hn (show 54 ≤ s by omega)
    obtain ⟨i,hi⟩ := h₉
    have lo : 6 ≤ i := by omega
    have up : i ≤ 20 := by omega
    rw [hi]
    interval_cases i
    · exact exclude_54
    · exact exclude_63
    · exact exclude_72
    · exact exclude_81
    · exact exclude_90
    · exact exclude_99
    · exact exclude_108
    · exact exclude_117
    · exact exclude_126
    · exact exclude_135
    · exact exclude_144
    · exact exclude_153
    · exact exclude_162
    · exact exclude_171
    · exact exclude_180

theorem fixed_below_ten_pow_232 {n : ℕ} (hn : a n = n) (hlen : n < 10^232) : n = 1 ∨ n = 1512 := by
  apply fixed_through_180 hn
  by_contra! hs
  have h₉ := nine_dvd_sum hn (show 54 ≤ decimalSum n by omega)
  have hsk : 9*21 ≤ decimalSum n := by change 9 ∣ decimalSum n at h₉; omega
  have hm := magnitude_from_sum hn 21 (by decide) hsk
  have hnum : 10^232 ≤ (189 : ℕ).factorial/(Nat.factorial 9)^21 := by decide +kernel
  exact (Nat.not_lt_of_ge (hnum.trans hm)) hlen

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

set_option maxRecDepth 8192

theorem fixed_through_270 {n : ℕ} (hn : a n = n) (hs : decimalSum n ≤ 270) : n = 1 ∨ n = 1512 := by
  by_cases h : decimalSum n < 45
  · exact fixed_below_45 h hn
  let s := decimalSum n
  change ¬s < 45 at h
  change s ≤ 270 at hs
  have h₃ : 3 ∣ s := three_dvd_sum hn (show 27 ≤ s by omega)
  exfalso
  suffices he : excluded s from he n rfl hn
  by_cases ht : s < 54
  · have hh : s = 45 ∨ s = 48 ∨ s = 51 := by omega
    rcases hh with hh | hh | hh <;> rw [hh]
    · exact exclude_45
    · exact exclude_48
    · exact exclude_51
  · have h₉ : 9 ∣ s := nine_dvd_sum hn (show 54 ≤ s by omega)
    obtain ⟨i,hi⟩ := h₉
    have lo : 6 ≤ i := by omega
    have up : i ≤ 30 := by omega
    rw [hi]
    interval_cases i
    · exact exclude_54
    · exact exclude_63
    · exact exclude_72
    · exact exclude_81
    · exact exclude_90
    · exact exclude_99
    · exact exclude_108
    · exact exclude_117
    · exact exclude_126
    · exact exclude_135
    · exact exclude_144
    · exact exclude_153
    · exact exclude_162
    · exact exclude_171
    · exact exclude_180
    · exact exclude_189
    · exact exclude_198
    · exact exclude_207
    · exact exclude_216
    · exact exclude_225
    · exact exclude_234
    · exact exclude_243
    · exact exclude_252
    · exact exclude_261
    · exact exclude_270

theorem fixed_below_ten_pow_390 {n : ℕ} (hn : a n = n) (hlen : n < 10^390) : n = 1 ∨ n = 1512 := by
  apply fixed_through_270 hn
  by_contra! hs
  have h₉ := nine_dvd_sum hn (show 54 ≤ decimalSum n by omega)
  have hsk : 9*31 ≤ decimalSum n := by change 9 ∣ decimalSum n at h₉; omega
  have hm := magnitude_from_sum hn 31 (by decide) hsk
  have hnum : 10^390 ≤ (279 : ℕ).factorial/(Nat.factorial 9)^31 := by decide +kernel
  exact (Nat.not_lt_of_ge (hnum.trans hm)) hlen

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def penalty (d : ℕ) := 3*d - 4*delta d

theorem penalty_balance (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total penalty ds + 4*(ds.map Nat.factorial).prod.factorization 2 =
      3*ds.sum + 4*(ds.map Nat.factorial).prod.factorization 5 := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hb : penalty d + 4*d.factorial.factorization 2 = 3*d + 4*d.factorial.factorization 5 := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.prod_cons, List.sum_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply] at h ⊢
    omega

theorem exact_balance {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    let s := ds.sum
    total penalty ds + (Nat.digits 5 s).sum + 4*m.factorization 5 =
      4*(Nat.digits 2 s).sum + 4*m.factorization 2 := by
  let ds := Nat.digits 10 (10^t*m)
  let s := ds.sum
  let D := (ds.map Nat.factorial).prod
  have h : (10^t*m)*D = s.factorial := fixed_product hn
  have e (p : ℕ) (hf : (10 : ℕ).factorization p = 1) : t + m.factorization p + D.factorization p = s.factorial.factorization p
      := by
        rw [← h, Nat.factorization_mul (by positivity) (denominator_pos ds).ne',
            Finsupp.add_apply, shifted_valuation p m t hm hf]
  have h₂ := e 2 (by decide +kernel)
  have h₅ := e 5 (by decide +kernel)
  have hb := penalty_balance ds fun _ hx => Nat.digits_lt_base (by decide) hx
  change total penalty ds + 4*D.factorization 2 = 3*s + 4*D.factorization 5 at hb
  have e₂ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_two
  have e₅ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have l₂ := Nat.digit_sum_le 2 s
  have l₅ := Nat.digit_sum_le 5 s
  have hh : total penalty ds + (Nat.digits 5 s).sum + 4*m.factorization 5 =
      4*(Nat.digits 2 s).sum + 4*m.factorization 2 := by omega
  dsimp only [ds,s] at hh
  rw [total_shift penalty (by decide +kernel), trailing_digits m t hm] at hh
  simpa using hh

theorem penalty_of_odd (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (ho : ds.sum%2 = 1) :
    3 ≤ total penalty ds := by
  induction ds with
  | nil => simp at ho
  | cons d ds ih =>
    have hb := hd d List.mem_cons_self
    have h : d%2 = 1 → 3 ≤ penalty d := by interval_cases d <;> decide +kernel
    simp only [List.sum_cons] at ho
    change 3 ≤ penalty d + total penalty ds
    by_cases hodd : d%2 = 1
    · have := h hodd
      omega
    · have := ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)) (by omega)
      omega

theorem odd_even_sum_balance {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 2 ∣ decimalSum m) :
    6 + (Nat.digits 5 (decimalSum m)).sum ≤ 4*(Nat.digits 2 (decimalSum m)).sum := by
  have hm : 0 < m := by omega
  have he := exact_balance hm hn
  dsimp only at he
  have hv : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [hv] at he
  change 2 ∣ (Nat.digits 10 m).sum at hs
  have hdig := Nat.digits_def' (by decide : 1 < 10) hm
  rw [hdig, List.sum_cons] at hs
  have htail := penalty_of_odd (Nat.digits 10 (m/10))
    (fun _ hx => Nat.digits_lt_base (by decide) hx) (by omega)
  have hl : ∀ d : Fin 10, d.val % 2 = 1 → 3 ≤ penalty d.val := by decide +kernel
  have hb := hl ⟨m%10, by omega⟩ (by dsimp; omega)
  change 3 ≤ penalty (m%10) at hb
  have hp : 6 ≤ total penalty (Nat.digits 10 m) := by
    rw [hdig]
    change 6 ≤ penalty (m%10) + total penalty (Nat.digits 10 (m/10))
    omega
  unfold decimalSum
  omega

theorem base_sum_positive {b s : ℕ} (hs : 0 < s) : 0 < (Nat.digits b s).sum := by
  by_contra! hz
  have he : ∀ d ∈ Nat.digits b s, d = 0 := List.sum_eq_zero_iff.mp (by omega)
  have hrep := List.eq_replicate_iff.mpr ⟨rfl,he⟩
  have hv := Nat.ofDigits_digits b s
  rw [hrep] at hv
  simp at hv
  omega

theorem odd_sparse_binary {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 4 ∣ decimalSum m) (hpos : 0 < decimalSum m) :
    3 ≤ (Nat.digits 2 (decimalSum m)).sum := by
  have h := odd_even_sum_balance ho hn (by omega)
  have hm := Nat.modEq_digits_sum 4 5 (by decide) (decimalSum m)
  change (decimalSum m)%4 = _ at hm
  have hp := base_sum_positive (b := 5) hpos
  omega

theorem no_odd_nine_times_power {m t k : ℕ} (ho : m%2 = 1)
    (hs : decimalSum m = 2^(k+2)*9) : a (10^t*m) ≠ 10^t*m := by
  intro hn
  have hd : 4 ∣ decimalSum m := by rw [hs, pow_add]; exact ⟨2^k*9, by ring⟩
  have h := odd_sparse_binary ho hn hd (by rw [hs]; positivity)
  rw [hs, Nat.digits_base_pow_mul (by decide) (by decide)] at h
  simp at h

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem binary_sum_twenty_four (s : ℕ) (hs : 180 ≤ s) : 24*(Nat.digits 2 s).sum < s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hb : s < 360
    · have ht : ∀ j : Fin 180, 24*(Nat.digits 2 (180+j.val)).sum < 180+j.val := by decide +kernel
      simpa [Nat.add_sub_of_le hs] using ht ⟨s-180,by omega⟩
    · have hh := ih (s/2) (by omega) (by omega)
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < s), List.sum_cons]
      omega

theorem binary_valuation_without_four_eight {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hs : 180 ≤ decimalSum m) :
    decimalSum m < 24*m.factorization 2 := by
  have h := stripped_valuation_bound m t hm hn
  dsimp only at h
  rw [sum_otherMass h₄ h₈] at h
  have hb := binary_sum_twenty_four _ hs
  unfold decimalSum at *
  omega

theorem forced_suffix {m j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m) (hj : 0 < j)
    (he : j ≤ m.factorization 2) : 2^j ≤ m % 10^j := by
  have htwo : 2^j ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr he
  have hdiv : 2^j ∣ 10^j := pow_dvd_pow_of_dvd (by decide) j
  have hh : 2^j ∣ m%10^j := (Nat.dvd_mod_iff hdiv).mpr htwo
  have hne : m%10^j ≠ 0 := by
    intro hz
    exact hu ((dvd_pow_self 10 hj.ne').trans (Nat.dvd_of_mod_eq_zero hz))
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hh

theorem forced_suffix_without_four_eight {m t j : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hn : a (10^t*m) = 10^t*m) (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m)
    (hs : 180 ≤ decimalSum m) (hj : 0 < j) (hj' : 24*j ≤ decimalSum m) : 2^j ≤ m%10^j := by
  have hv := binary_valuation_without_four_eight hm hn h₄ h₈ hs
  exact forced_suffix hm hu hj (by omega)

theorem even_alphabet {m t : ℕ} (hm : 0 < m) (hu : ¬10 ∣ m)
    (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 2 ∨ d = 6)
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  by_cases h : decimalSum m ≤ 180
  · apply fixed_through_180 hn
    simpa [decimalSum,trailing_digits m t hm] using h
  have ha : 4 ∉ Nat.digits 10 m := fun hh => by have := hd 4 hh; omega
  have hb : 8 ∉ Nat.digits 10 m := fun hh => by have := hd 8 hh; omega
  have hv := binary_valuation_without_four_eight hm hn ha hb (by omega)
  have hh : 4 ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hm.ne').mpr (by omega)
  have htail := Nat.digits_def' (by decide : 1 < 10) hm
  rw [htail] at hd
  have h₁ := hd (m%10) List.mem_cons_self
  have h₂ : (m/10)%10 = 0 ∨ (m/10)%10 = 2 ∨ (m/10)%10 = 6 := by
    by_cases ht : m/10 = 0
    · simp [ht]
    · apply hd _ (List.mem_cons_of_mem _ ?_)
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ht)]
      exact List.mem_cons_self
  omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def factorialProduct (ds : List ℕ) := (ds.map Nat.factorial).prod
def complementDigits (ds : List ℕ) := ds.flatMap fun d => (List.range 10).erase d

theorem complement_stats (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ds.sum + (complementDigits ds).sum = 45*ds.length ∧
    factorialProduct ds * factorialProduct (complementDigits ds) =
      (factorialProduct (List.range 10))^ds.length := by
  induction ds with
  | nil => simp [complementDigits,factorialProduct]
  | cons d ds ih =>
    have hp := List.perm_cons_erase (List.mem_range.mpr (hd d List.mem_cons_self))
    have hsum : 45 = d+((List.range 10).erase d).sum := hp.sum_eq
    have hprod : factorialProduct (List.range 10) =
        d.factorial*factorialProduct ((List.range 10).erase d) := (hp.map Nat.factorial).prod_eq
    obtain ⟨hs,hq⟩ := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    change (d+ds.sum) + (((List.range 10).erase d)++complementDigits ds).sum = _ ∧ _
    constructor
    · rw [List.sum_append,List.length_cons]
      omega
    · simp only [factorialProduct,List.map_cons,List.prod_cons,complementDigits,List.flatMap_cons,
        List.map_append,List.prod_append,List.length_cons,pow_succ] at hq hprod ⊢
      rw [← hq, hprod]
      ring

def commonValue (k : ℕ) :=
  (45*k+9).factorial/((factorialProduct (List.range 10))^k * (9 : ℕ).factorial)

theorem all_suffixes (k r bound : ℕ) (hr : r < 10^k) :
    ∃ m, bound < m ∧ m%10^k = r ∧ decimalSum m = 45*k+9 ∧ a m = commonValue k := by
  let ds := Nat.digitsAppend 10 k r
  let fill := complementDigits ds
  let body := (ds++fill)++List.replicate bound 0
  let full := body++[9]
  let m := Nat.ofDigits 10 full
  have hl : ds.length = k := Nat.length_digitsAppend (by decide) _ hr
  have hd : ∀ d ∈ ds, d < 10 := fun d hh => Nat.lt_of_mem_digitsAppend (by decide) k d hh
  have hf : ∀ d ∈ fill, d < 10 := by
    intro d hh
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hh
    exact List.mem_range.mp (List.mem_of_mem_erase he)
  have hall : ∀ d ∈ full, d < 10 := by
    intro d hh
    simp only [full,body,List.mem_append,List.mem_replicate,List.mem_singleton] at hh
    rcases hh with ((hds|hfill)|⟨_,rfl⟩)|rfl
    · exact hd _ hds
    · exact hf _ hfill
    · decide
    · decide
  have hm : Nat.digits 10 m = full := Nat.digits_ofDigits _ (by decide) full hall (by simp [full])
  have hlen : bound ≤ body.length := by simp [body]; omega
  have hbig : bound < m := by
    have hpow : 10^bound ≤ 10^body.length := Nat.pow_le_pow_right (by decide) hlen
    have hb : bound < 10^bound := Nat.lt_pow_self (by decide)
    change bound < Nat.ofDigits 10 (body++[9])
    rw [Nat.ofDigits_append]
    simp only [Nat.ofDigits_singleton]
    omega
  have hr' : m % 10^k = r := by
    change Nat.ofDigits 10 (((ds++fill)++List.replicate bound 0)++[9]) % 10^k = r
    rw [List.append_assoc,List.append_assoc,Nat.ofDigits_append,hl,Nat.add_mul_mod_self_left]
    simp [ds,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits,Nat.mod_eq_of_lt hr]
  obtain ⟨hs,hq⟩ := complement_stats ds hd
  change ds.sum + fill.sum = _ at hs
  change factorialProduct ds*factorialProduct fill = _ at hq
  rw [hl] at hs hq
  have hs' : full.sum = 45*k+9 := by simp [full,body]; omega
  have hq' : factorialProduct full = (factorialProduct (List.range 10))^k * (9 : ℕ).factorial := by
    simp only [full,body,factorialProduct,List.map_append,List.prod_append,List.map_replicate,
      Nat.factorial_zero,List.prod_replicate,one_pow,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    change (factorialProduct ds*factorialProduct fill)*_ = _
    rw [hq]
    rfl
  refine ⟨m,hbig,hr',?_,?_⟩
  · simpa [decimalSum,hm] using hs'
  · change (Nat.digits 10 m).sum.factorial/factorialProduct (Nat.digits 10 m) = _
    rw [hm,hs',hq']
    rfl

theorem commonValue_positive (k : ℕ) : 0 < commonValue k := by
  obtain ⟨m,_,_,_,he⟩ := all_suffixes k 0 0 (by positivity)
  rw [← he]
  let ds := Nat.digits 10 m
  exact Nat.div_pos (Nat.le_of_dvd ds.sum.factorial_pos (denominator_dvd ds)) (denominator_pos ds)

theorem arbitrarily_close_suffix (k bound : ℕ) (hk : 0 < k) :
    ∃ n t m u, n = 10^t*m ∧ a n = 10^t*u ∧ ¬10 ∣ m ∧ ¬10 ∣ u ∧
      u%10^k = m%10^k ∧ decimalSum n = 45*k+9 ∧ bound < n ∧ a n < n := by
  let N := commonValue k
  let t := padicValNat 10 N
  let u := stripped N
  have hp : 0 < N := commonValue_positive k
  have hu : ¬10 ∣ u := Nat.not_dvd_divMaxPow (by decide) hp.ne'
  have he : 10^t*u = N := Nat.pow_padicValNat_mul_divMaxPow _ _
  obtain ⟨m,hm,hs,hd,ha⟩ := all_suffixes k (u%10^k) (max bound N) (Nat.mod_lt _ (by positivity))
  have hm0 : 0 < m := by omega
  have hmod : m%10 = u%10 := by
    have h := congrArg (fun z => z%10) hs
    simpa only [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 hk.ne')] using h
  have hm' : ¬10 ∣ m := by omega
  have hn : a (10^t*m) = N := (shifted_a m t).trans ha
  refine ⟨10^t*m,t,m,u,rfl,hn.trans he.symm,hm',hu,hs.symm,?_,?_,?_⟩
  · simpa [decimalSum,trailing_digits m t hm0] using hd
  · have hmn : m ≤ 10^t*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · rw [hn]
    have hmn : m ≤ 10^t*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem commonValue_dvd (k : ℕ) : commonValue k ∣ (45*k+9).factorial := by
  obtain ⟨m,_,_,hs,hm⟩ := all_suffixes k 0 0 (by positivity)
  have hf := Nat.div_mul_cancel (denominator_dvd (Nat.digits 10 m))
  change a m * factorialProduct (Nat.digits 10 m) = (decimalSum m).factorial at hf
  rw [hs,hm] at hf
  exact ⟨_,hf.symm⟩

theorem large_balanced (k : ℕ) (hk : 100 ≤ k) :
    20*k+2 < (Nat.digits 10 (stripped (commonValue (2*k)))).length := by
  let N := commonValue (2*k)
  let s := 45*(2*k)+9
  let t := padicValNat 10 N
  let u := stripped N
  have he : 10^t*u = N := Nat.pow_padicValNat_mul_divMaxPow _ _
  have ht : t ≤ s/4 := by
    have hd : 5^t ∣ s.factorial :=
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) t).trans ((pow_padicValNat_dvd).trans (commonValue_dvd _))
    exact ((Nat.prime_five.pow_dvd_iff_le_factorization s.factorial_ne_zero).mp hd).trans
      (Nat.factorization_factorial_le_div_pred Nat.prime_five s)
  have hl : 10^(135*k) ≤ s.factorial := by
    calc
      10^(135*k) = (10^3)^(45*k) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (45*k+1)^(45*k) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (45*k+1).ascFactorial (45*k) := Nat.pow_succ_le_ascFactorial _ _
      _ ≤ (45*k).factorial*(45*k+1).ascFactorial (45*k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = (45*k+45*k).factorial := Nat.factorial_mul_ascFactorial _ _
      _ ≤ _ := Nat.factorial_le (by dsimp [s]; omega)
  have hD : (factorialProduct (List.range 10))^(2*k)*(9 : ℕ).factorial ≤ 10^(44*k+6) := by
    calc
      _ ≤ (10^22)^(2*k)*10^6 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _) (by decide)
      _ = _ := by rw [← pow_mul,←pow_add]; congr 1; omega
  have hN : 10^(80*k) ≤ N := by
    apply (Nat.le_div_iff_mul_le (by positivity [denominator_pos (List.range 10)])).mpr
    calc
      _ ≤ 10^(80*k)*10^(44*k+6) := Nat.mul_le_mul_left _ hD
      _ ≤ _ := by rw [←pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl
  have hmul : 10^t*10^(20*k+2) ≤ 10^t*u := by
    rw [←pow_add,he]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [s] at ht; omega)).trans hN
  exact (Nat.lt_digits_length_iff (by decide) _).mpr
    (Nat.le_of_mul_le_mul_left hmul (by positivity))

theorem complement_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (complementDigits ds).length = 9*ds.length := by
  induction ds with
  | nil => simp [complementDigits]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hh := List.length_erase_of_mem (List.mem_range.mpr (hd d List.mem_cons_self))
    change (((List.range 10).erase d)++complementDigits ds).length = _
    simp only [List.length_append,List.length_cons,List.length_range] at hh ⊢
    omega

def sameEnds (k u m : ℕ) : Prop := ∃ low high mid₁ mid₂ : List ℕ,
  low.length = k ∧ high.length = k ∧ mid₁.length = mid₂.length ∧
  Nat.digits 10 u = low++mid₁++high ∧ Nat.digits 10 m = low++mid₂++high

theorem balanced_middle (k u : ℕ) (hk : 0 < k)
    (hl : 20*k+2 ≤ (Nat.digits 10 u).length) :
    ∃ m, m ≠ u ∧ sameEnds k u m ∧ decimalSum m = 45*(2*k)+9 ∧ a m = commonValue (2*k) := by
  let D := Nat.digits 10 u
  let low := D.take k
  let rest := D.drop k
  let cut := rest.length-k
  let gap := rest.take cut
  let high := rest.drop cut
  have hlD : 20*k+2 ≤ D.length := hl
  have hrest : rest.length = D.length-k := List.length_drop
  have hlo : low.length = k := by simp [low]; omega
  have hhi : high.length = k := by simp only [high,List.length_drop,cut]; omega
  have hgap : gap.length = D.length-2*k := by simp only [gap,List.length_take,cut]; omega
  have splitD : low++gap++high = D := by
    rw [List.append_assoc, List.take_append_drop cut rest, List.take_append_drop k D]
  have hv : ∀ d ∈ low++high, d < 10 := by
    intro d hh
    rcases List.mem_append.mp hh with hh|hh
    · exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hh)
    · exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_of_mem_drop hh))
  let F := complementDigits (low++high)
  have hf : F.length = 18*k := by
    rw [show F.length = 9*(low++high).length from complement_length _ hv,
      List.length_append,hlo,hhi]
    omega
  have hF : ∀ d ∈ F, d < 10 := by
    intro d hh
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hh
    exact List.mem_range.mp (List.mem_of_mem_erase he)
  have hu : u ≠ 0 := by intro hz; simp [D,hz] at hlD
  have hne : high ≠ [] := List.length_pos_iff.mp (hhi ▸ hk)
  have hlast : high.getLast hne ≠ 0 := by
    have he := List.getLast_congr (l₁ := low++gap++high) (l₂ := D) (by simp [hne])
      (Nat.digits_ne_nil_iff_ne_zero.mpr hu) splitD
    rw [List.getLast_append_of_ne_nil _ hne] at he
    exact he ▸ Nat.getLast_digit_ne_zero 10 hu
  let z := gap.length-(18*k+2)
  let tag (b : Bool) : List ℕ := if b then [0,9] else [9,0]
  let middle (b : Bool) := tag b ++ F ++ List.replicate z 0
  let full (b : Bool) := low++middle b++high
  have hg (b : Bool) : (middle b).length = gap.length := by
    cases b <;> simp [middle,tag,hf,z] <;> omega
  have hfull (b : Bool) : ∀ d ∈ full b, d < 10 := by
    intro d hh
    simp only [full,middle,List.mem_append,List.mem_replicate] at hh
    rcases hh with (hlo'|((ht|hf')|⟨_,rfl⟩))|hhi'
    · exact hv _ (List.mem_append_left _ hlo')
    · cases b <;> simp [tag] at ht <;> omega
    · exact hF _ hf'
    · decide
    · exact hv _ (List.mem_append_right _ hhi')
  let val (b : Bool) := Nat.ofDigits 10 (full b)
  have he (b : Bool) : Nat.digits 10 (val b) = full b := by
    apply Nat.digits_ofDigits _ (by decide) _ (hfull b)
    intro hh
    rw [List.getLast_append_of_ne_nil _ hne]
    exact hlast
  have distinct : val true ≠ val false := by
    intro hvv
    have hh := congrArg (Nat.digits 10) hvv
    rw [he,he] at hh
    change (low++middle true)++high = (low++middle false)++high at hh
    have hh' := List.append_cancel_left (List.append_cancel_right hh)
    simp [middle,tag] at hh'
  obtain ⟨b,hb⟩ : ∃ b, val b ≠ u := by
    by_cases h : val true = u
    · exact ⟨false,fun h' => distinct (h.trans h'.symm)⟩
    · exact ⟨true,h⟩
  obtain ⟨hs,hq⟩ := complement_stats _ hv
  change (low++high).sum+F.sum = _ at hs
  change factorialProduct (low++high)*factorialProduct F = _ at hq
  rw [List.length_append,hlo,hhi,← Nat.two_mul] at hs hq
  have hs' : (full b).sum = 45*(2*k)+9 := by
    rw [List.sum_append] at hs
    cases b <;> simp [full,middle,tag] <;> omega
  have hq' : factorialProduct (full b) = (factorialProduct (List.range 10))^(2*k)*(9 : ℕ).factorial := by
    have hap (a b : List ℕ) : factorialProduct (a++b) = factorialProduct a*factorialProduct b := by
      simp [factorialProduct]
    rw [hap] at hq
    have htag : factorialProduct (tag b) = (9 : ℕ).factorial := by cases b <;> decide
    have hz : factorialProduct (List.replicate z 0) = 1 := by simp [factorialProduct]
    simp only [full,middle,hap,htag,hz,mul_one,←hq]
    ring
  refine ⟨val b,hb,⟨low,high,gap,middle b,hlo,hhi,(hg b).symm,splitD.symm,he b⟩,?_,?_⟩
  · simpa [decimalSum,he] using hs'
  · change (Nat.digits 10 (val b)).sum.factorial/factorialProduct (Nat.digits 10 (val b)) = _
    rw [he,hs',hq']
    rfl

theorem nonfixed_matching_ends (k : ℕ) (hk : 100 ≤ k) :
    ∃ m, let u := stripped (a m)
         m ≠ u ∧ sameEnds k u m ∧ decimalSum m = 90*k+9 := by
  let u := stripped (commonValue (2*k))
  have hh := large_balanced k hk
  obtain ⟨m,hne,hm,hs,ha⟩ := balanced_middle k u (by omega) (Nat.le_of_lt hh)
  refine ⟨m,?_⟩
  dsimp only
  rw [ha]
  exact ⟨hne,hm,by omega⟩

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem doubled_sum (n c : ℕ) (hc : c ≤ 1) :
    decimalSum (2*n+c) + 9*decimalTotal fives n = 2*decimalSum n+c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      interval_cases c <;> decide +kernel
    · let d := n%10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hq : (2*n+c)/10 = 2*(n/10)+d/5 := by dsimp [d]; omega
      have hh := ih (n/10) (by omega) (d/5) (by omega)
      rw [decimalSum_step (2*n+c), hq, decimalSum_step n, decimalTotal_step fives rfl n]
      change _ + 9*(d/5+decimalTotal fives (n/10)) = 2*(d+decimalSum (n/10))+c
      have hr : (2*n+c)%10 + 10*(d/5) = 2*d+c := by dsimp [d]; omega
      omega

def oddDigit (d : ℕ) := d%2

theorem quintuple_sum (n c : ℕ) (hc : c ≤ 4) :
    2*decimalSum (5*n+c) = decimalSum n+9*decimalTotal oddDigit n+2*c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      interval_cases c <;> decide +kernel
    · let d := n%10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hq : (5*n+c)/10 = 5*(n/10)+d/2 := by dsimp [d]; omega
      have hh := ih (n/10) (by omega) (d/2) (by omega)
      rw [decimalSum_step (5*n+c), hq, decimalSum_step n, decimalTotal_step oddDigit rfl n]
      change 2*_ = d+decimalSum (n/10)+9*(d%2+decimalTotal oddDigit (n/10))+2*c
      have hr : (5*n+c)%10 + 10*(d/2) = 5*d+c := by dsimp [d]; omega
      omega

theorem valuation_fives (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (factorialProduct ds).factorization 5 = total fives ds := by
  induction ds with
  | nil => simp [factorialProduct,total]
  | cons d ds ih =>
    have hb := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have he : d.factorial.factorization 5 = fives d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [factorialProduct,List.map_cons,List.prod_cons,Nat.factorization_mul
      d.factorial_ne_zero (denominator_pos ds).ne',Finsupp.add_apply,total,List.sum_cons] at hb ⊢
    rw [hb,he]

theorem fixed_doubled_sum {n : ℕ} (hn : a n = n) :
    4*decimalSum (2*n) + decimalSum n =
      9*(Nat.digits 5 (decimalSum n)).sum + 36*n.factorization 5 := by
  let s := decimalSum n
  have he : n*factorialProduct (Nat.digits 10 n) = s.factorial := fixed_product hn
  have h0 : n ≠ 0 := by rintro rfl; simp [a] at hn
  have hv := congrArg (fun z : ℕ => z.factorization 5) he
  have hD : factorialProduct (Nat.digits 10 n) ≠ 0 := (denominator_pos _).ne'
  rw [Nat.factorization_mul h0 hD,Finsupp.add_apply,
    valuation_fives _ (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hv
  have hb := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have hl := Nat.digit_sum_le 5 s
  have hd := doubled_sum n 0 (by decide)
  simp only [Nat.add_zero] at hd
  change decimalSum (2*n)+9*total fives (Nat.digits 10 n) = 2*s at hd
  change 4*decimalSum (2*n)+s = 9*(Nat.digits 5 s).sum+36*n.factorization 5
  omega

set_option maxRecDepth 4096 in
theorem nine_ones_drop : decimalSum (144 : ℕ).factorial = 1017 ∧
    decimalSum (153 : ℕ).factorial = 999 := by decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem twenty_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    let W := total (weight 20) ds
    16*total delta ds ≤ W ∧ 30*total threes ds ≤ W ∧ 98*total sevens ds ≤ W ∧
    12*total delta ds+12*total threes ds+3*total sevens ds ≤ W ∧ total charge ds ≤ W := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have hb := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : 16*delta d ≤ weight 20 d ∧ 30*threes d ≤ weight 20 d ∧ 98*sevens d ≤ weight 20 d ∧
        12*delta d+12*threes d+3*sevens d ≤ weight 20 d ∧ charge d ≤ weight 20 d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.sum_cons, List.map_cons] at hb ⊢
    omega

def chargeSweep (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => exceedsCharge 64 n B && chargeSweep B k (2*n)

theorem chargeSweep_sound {B k n j : ℕ} (hj : j < k) (hc : chargeSweep B k n = true) :
    B < decimalTotal charge (n*2^j) := by
  induction k generalizing j n with
  | zero => omega
  | succ k ih =>
    simp only [chargeSweep,Bool.and_eq_true] at hc
    cases j with
    | zero => simpa using exceedsCharge_sound _ _ _ hc.1
    | succ j =>
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        ih (n := 2*n) (j := j) (by omega) hc.2

def twentyRow (B u x v : ℕ) : Bool :=
  let lo := max (v+x) (3*x)
  let hi := min (B/16) ((B-12*v-3*x)/12)
  if v < 2*x || hi < lo then true else
    chargeSweep B (hi-lo+1) (u*2^(B/16-hi)*3^(B/30-v)*7^(B/98-x))

def twentyTable (B u : ℕ) : Prop :=
  ∀ x : Fin (B/98+1), ∀ v : Fin (B/30+1), twentyRow B u x.val v.val = true

theorem twentyTable_sound {B u h v x : ℕ} (hc : twentyTable B u)
    (hh : 16*h ≤ B) (hv : 30*v ≤ B) (hx : 98*x ≤ B)
    (hc' : 12*h+12*v+3*x ≤ B) (hvx : v+x ≤ h) (h3x : 3*x ≤ h) (h2x : 2*x ≤ v) :
    B < decimalTotal charge (u*2^(B/16-h)*3^(B/30-v)*7^(B/98-x)) := by
  let lo := max (v+x) (3*x)
  let hi := min (B/16) ((B-12*v-3*x)/12)
  have hlo : lo ≤ h := max_le hvx h3x
  have hhi : h ≤ hi := le_min (by omega) (by omega)
  have hhB : hi ≤ B/16 := min_le_left _ _
  have cell := hc ⟨x,by omega⟩ ⟨v,by omega⟩
  change (if v < 2*x || hi < lo then true else chargeSweep B (hi-lo+1)
    (u*2^(B/16-hi)*3^(B/30-v)*7^(B/98-x))) = true at cell
  simp only [decide_eq_false (by omega : ¬v < 2*x), decide_eq_false (by omega : ¬hi < lo),
    Bool.or_self,Bool.false_eq_true,if_false] at cell
  have q := chargeSweep_sound (j := hi-h) (by omega) cell
  convert q using 2
  rw [show B/16-h = (B/16-hi)+(hi-h) by omega, pow_add]
  ring

def tooDense (s : ℕ) := ∀ m t, 0 < m → decimalSum m = s →
    2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m) →
    a (10^t*m) ≠ 10^t*m

theorem twentyElim (s c B u : ℕ) (hcap : 20*s+8*(s/4) ≤ 8*Nat.log 10 s.factorial+B+1)
    (he : u*(10^c*2^(B/16)*3^(B/30)*7^(B/98))=s.factorial) (hc : twentyTable B u) :
    tooDense s := by
  intro m t hm hs hr hn
  let n := 10^t*m
  let ds := Nat.digits 10 n
  have hsum : ds.sum = s := by simpa [ds,n,trailing_digits m t hm,decimalSum] using hs
  have hw := fixed_budget 20 m t (by unfold digitEstimate; decide +kernel) hm
    (by change 8*_ ≤ 20*total nonzeroPlace (Nat.digits 10 m); omega) hn
  change total (weight 20) (Nat.digits 10 m)+8*Nat.log 10 (decimalSum m).factorial <
    20*decimalSum m+8*(decimalSum m/4) at hw
  rw [hs] at hw
  have hb : total (weight 20) ds ≤ B := by
    change total (weight 20) (Nat.digits 10 (10^t*m)) ≤ B
    rw [total_shift (weight 20) (by decide +kernel)]
    omega
  let g := 10^c*2^(B/16)*3^(B/30)*7^(B/98)
  have hg : g ∣ s.factorial := ⟨u, by rw [← he]; exact Nat.mul_comm _ _⟩
  have hu : s.factorial/g = u := by rw [← he]; exact Nat.mul_div_cancel _ (by positivity)
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hH,hV,hX,hL,hQ⟩ := twenty_bounds ds hd
  have hf := fits_digits ds hd
  obtain ⟨_,_,_,_,h2x,h3x⟩ := signature_bounds ds hd
  have hfit := hf.2.1
  have hbad := twentyTable_sound hc (hH.trans hb) (hV.trans hb) (hX.trans hb) (hL.trans hb)
    hfit h3x h2x
  have eq := scaled_candidate n c (B/16) (B/30) (B/98) hn
    (by change total delta ds ≤ _; omega) (by change total threes ds ≤ _; omega)
    (by change total sevens ds ≤ _; omega) (by change g ∣ ds.sum.factorial; rwa [hsum])
  change 10^c*(ds.sum.factorial/g * 2^(B/16-total delta ds)*3^(B/30-total threes ds)*
    7^(B/98-total sevens ds)) = 10^(total fives ds)*n at eq
  rw [hsum,hu] at eq
  have h := congrArg (fun q => total charge (Nat.digits 10 q)) eq
  rw [total_shift charge rfl,total_shift charge rfl] at h
  exact hbad.not_ge (h.trans_le (hQ.trans hb))

set_option maxRecDepth 16000 in
theorem twentyTail {s : ℕ} (hs : 1530 ≤ s) : (5*s+1)/2+s/4 ≤ Nat.log 10 s.factorial := by
  apply (Nat.le_log_iff_pow_le (by decide) s.factorial_ne_zero).mpr
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 1534
    · interval_cases s <;> decide +kernel
    · obtain ⟨u,rfl⟩ : ∃ u, s = u+4 := ⟨s-4, by omega⟩
      have hu : 1530 ≤ u := by omega
      have prev := ih u (by omega) hu
      rw [show (5*(u+4)+1)/2+(u+4)/4 = ((5*u+1)/2+u/4)+11 by
        rw [show 5*(u+4)+1 = 5*u+1+10*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2),
          Nat.add_div_right _ (by decide : 0 < 4)]; omega, pow_add]
      calc
        _ ≤ u.factorial*10^11 := Nat.mul_le_mul_right _ prev
        _ ≤ u.factorial*((u+1)*(u+2)*(u+3)*(u+4)) := by
          apply Nat.mul_le_mul_left
          calc
            10^11 ≤ (1530+1)*(1530+2)*(1530+3)*(1530+4) := by decide
            _ ≤ _ := by gcongr
        _ = _ := by simp [Nat.factorial_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem two_fifths_from
    (hsmall : ∀ {n : ℕ}, a n = n → decimalSum n ≤ 270 → n = 1 ∨ n = 1512)
    (hcert : ∀ i, 31 ≤ i → i ≤ 169 → tooDense (9*i))
    (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  let s := decimalSum m
  have hsum : decimalSum (10^t*m) = s := by simp [s,decimalSum,trailing_digits m t hm]
  by_cases hs : s ≤ 270
  · exact hsmall hn (hsum.trans_le hs)
  exfalso
  have h9 := nine_dvd_sum hn (show 54 ≤ decimalSum (10^t*m) by omega)
  change 9 ∣ decimalSum (10^t*m) at h9
  rw [hsum] at h9
  have hu : s < 1530 := by
    by_contra! hh
    have ht := twentyTail hh
    have hw := fixed_budget 20 m t (by unfold digitEstimate; decide +kernel) hm
      (by change 8*_ ≤ 20*total nonzeroPlace (Nat.digits 10 m); omega) hn
    change _ + 8*Nat.log 10 s.factorial < 20*s+8*(s/4) at hw
    omega
  obtain ⟨i,hi⟩ := h9
  exact hcert i (by omega) (by omega) m t hm hi hr hn

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_333 : tooDense 333 := by
  apply twentyElim 333 81 1747 14531787405249273431406745541134437054068755115981286122641513495385316787779166104725667112207693519222050816069573109413061004653224514568683811801554907566941644405816428197518285961475396452387964210614861144094672009675421888971238372604301284833723131553343983633611352844425808644218278276585253339814103584218708114323204460858516950969229703160265232910230187882185253833829141553376627314162276803598833399033310788431752664373721986360217794301960042642927483122253007176763487829141790761659788928622556268025081419480871766851584
  · have hl : 697 ≤ Nat.log 10 (333 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_342 : tooDense 342 := by
  apply twentyElim 342 83 1767 597485338405769061127154963038151196874299723263804050669632847026211574665459331608897449624652212322699661099891821857267909617841661289257318488098773044080550386126912002614187032571962495729422620196624463503039923985715092718354157456790007321892501164477464602854656405817558576173855701777081200524536792947779528230129511279098292200040349903002547053937541777864987587787005627602884541158654509250365079456911547726894093984586013426692556190271374023205225816432286565306393692568997186491065248977050367042220475250935907560656484178893493101395968
  · have hl : 719 ≤ Nat.log 10 (342 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_387 : tooDense 387 := by
  apply twentyElim 387 95 1827 81051002449272448913414577838964052220268309983119464193246536566428273476665660417712638716992050089350987795339929079503580327499007942321309537538489510834435183494376428865722658226068232947288775810177371734804430162600661573834197670887304843892598789784808466634067722873265445554864120578046941531789995123269378186683894153302840012880535411507176122597627261987395810498109514820289581191370467108101598552620257972654259149991025420427354472207273011123344839832254477280718887271853419611232835968020874944411226804254364700937327484107426510086044575425565978276941727782733123759405827693200666104784585918821215859811955629247548032633346543583232
  · have hl : 835 ≤ Nat.log 10 (387 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_441 : tooDense 441 := by
  apply twentyElim 441 108 1891 5726660474134540224292432783505429876504067543645246870891133452528155801235047266896735705188286659778772953227739180250036378706644540874960780283406662219079017893402947335754610733904190329435641566281511073212299062870129025804077056603963991331335647661005656597988018331309880068416790402260031100545001637942304076359089769694238696531414093324731110304991806939244274348625790458740933592719548974537298237992154464249203224016932786773036826567428337035323991242450598048136676717319148047531627563868060020075936464490911534126135496747741242961271271481410765631084166312760693802062418261942331016691715301966631087415551419352586350725603927752090473517849297287297288941810153477972691195832957672208892758631555155085502109838598058822475844676437469261547735616006914048
  · have hl : 976 ≤ Nat.log 10 (441 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_513 : tooDense 513 := by
  apply twentyElim 513 126 1931 3428749117825438902897858685077255384618914499188251495863768210274309354291844256981272313871280248167196062009101773015407665901743545271014029996300640899182190109899587390158637517711697342332072084408846516241102247180129619766139846378324153134296866451402389947343317358465432938862081334853151153412048265356000089115872724977771976435660319640926529782085470049727950259891426001901616047667704525050911439136491330702547349518861566321401445004037150404697073735693540106121442666967434017461649862686686889360404620079681173268967012499982006161815518364137319561575627406603465546713239060568602969957095016353101076277908473278506697299769286685554869693786098589428584636299484118400122909526655695294539019360828038873440330801516247240853649570096585684245257434447892740168779284864886206959361294687043510970084359936069193670101480193039189140735468321469619877352345563941324703833747493247999601729862870983576922290126808865596241937956864
  · have hl : 1169 ≤ Nat.log 10 (513 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_540 : tooDense 540 := by
  apply twentyElim 540 133 1943 5268795880560913985942935564107566036022056667158555162055552067094004662810573974750852779545243952125301232675167721287913087144870188410207002184779826901833623238661815141912347831634661093900161478737307745438923550260854085646618112236741235339512434578444735349090468509858415570492157626994787889796784278523405183095060281465400491388924033128050072021654857391067169254689521299886849058232946059830434198280766245632772177119234232765582360923738963570118462773553912048276573130601036205526507674060458101277836062329477743066360439091753080023608949418002222901607974412470451128690955994428376196151672907586975675585995809759117594620349638412262696911990331075205730415389869015695477396852435517315096193468664477537540430080843854770397207054952468474174024531622239814857197419040219437151239704264494095810564887053880934574493292218306817815443945918248402136564350461161481950515364190330709906725839894633361317110632167707701321942069032753571241177689795388909873525660741544278710036153880328533966848
  · have hl : 1242 ≤ Nat.log 10 (540 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_621 : tooDense 621 := by
  apply twentyElim 621 152 1931 78069593655026533275117024759267514038872235564873706622799924845557989606830535764965093066303002890317532206588456750304189445200123730031184702008843887807751029526379686156962356149401464039023455938798246802380208392137890554368469551385328193715603785746139393046079816250384991913708227889141362726613032682344841163905820978724190909144395523618016406740972015360887180716670772984152151198052786118548623606974576480633907156923604129477966341485826245045665628899604284636823895530757896365760042168981141644265091144552800644594343805833713234994129179471800088812935157406973944912556459222218901468447422614141605425218395586552235430003824287408274577056213836129265594000236626165035364967022633614035347971056377897205308854210108658482247870213184594401936643737452752804874056680203123597683944360773460272640402388675117621196894008989518276202197270173563053748319578139510794610783977414436105599339338122989430386005990821685375150100555849887554332767519549709001417356086167623932349615366862951714768640469863320199419042305856764147421373467394863310194786678213455232886351699132567905853428958832664581468444980478342934353513485039701616347578070328420938397659810841473773835784387724751213866336124928
  · have hl : 1466 ≤ Nat.log 10 (621 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_684 : tooDense 684 := by
  apply twentyElim 684 169 1903 19979175183671115135551803882222250044110252590459452455448357448103262761292411093343411808157549499556322640225060642805858416680116546437375948975209696663802917529949356296678955669551712507117962646484078392612052051575334873461034234705070364927559602736620944039722735497768005160032474572573608616242165760163151387871020437063692996207904292727746885028109632652493184688728019269075885516022873594533361252513487549310541880454078243249828199165133122822219050632739745097754580385134984205585673786915670993980599279542831134590955000992457302251605579848246268605662301904658500618121465030724401912460428483909419320504316495514967848526296372481128462201780167696248252473086317129718262992276451668704627193457391058827360315026929015395094130201032545494925029848244446935614957158725674951214884138332935090203057299956248330445726691783003334067255859262582951859508807850100712409585623755707911044942450742246449300182459332360336143328033834783330124159914420444814267421183210506566634066871035857945213031237984227707782811183717490677421342609011321037850123818056775254007745967050825724451872222866654290372906327776327106279394516383994601151738492815463785734085952430203407091877602345294842718917817470928261380506331765064778575887283541253938830917357704848262146200198538500522035374365118214025420857615703332124925419997279986152924205007750065751453371203584
  · have hl : 1643 ≤ Nat.log 10 (684 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_711 : tooDense 711 := by
  apply twentyElim 711 176 1875 727939148717138873085950893983670256350893495429401655009235940900184312109471492545846626814814856123700068183241006152991799562080097411287284120048044195932823732933225071182530327785127108378590020543828337493506366223188876261888238893680532895136636597898209660338560103661529908884836182593875090014326911192753860451713162587308049681583359842709264652371414477947650231390921958978091132275619959572225553404560078184161585813081001494695494887935626164613343347987905910566774608926675531639158408831417054465019235332016085064804454447059785974445366834293945066309327135108499338798311449220282615008359298175520494859041754009522760360752923349520627992857002365448816788404178199117485088683384646785689128253163103026129262236427498058489893501517061779698072991280418154948734477036711695045770887948395025957924208838794655074646342572746413935257859745017674161712376369239256704114295859751151367192626113256504239181453475511106065426390491477191355000816029795123499089973381816793189142647112331709006699159808684262573291168990622918271570583763183536794751258357886970654054441759347786186822061837733948245165448189976861013886169587013465609954937834882139776365940458283817460187444008048786254796234655953703205346389670521874825285797068171604842404922452816929751610748096563935907545950246770415974680081094568269492027182118993657768476466183916470062684463709975525619688089322561951513911549771586646503262707892780668643744677888
  · have hl : 1720 ≤ Nat.log 10 (711 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_765 : tooDense 765 := by
  apply twentyElim 765 190 1827 281986091456496691144270859944956002092413921149462506828612474546368813723157141986071725142755184511834871316417941510150518101252214902203591076874966972223776982069301126730617751194602678619707345642953365538087825057370337164742725459677045378489346800231735560723212802962918590103341028613089162101225374425856701039481629064380616116863561778173683511999185569512671874791337554995066471090663030335982988430654123199867414910356506733501795178002017817596726376682363445624971038945243006777893553390235401518082975490777762231062164442263693502494043691223968870848723380525159161334302387079662858339488023973665123618151115995655485433726672364645420706231264231654143539718124204413371486178001193409073644153239319370636692999315026214654196308006363398466600333468442177978815501016251230767348992964683298732148713982745733346937761613184328804397574564177516766409816535728159960007523895917473682199205982817376864719478818552780109423217410863551957468309842915641043788266963151641654458596118314769447668072618985366667938956233163675464754391750963122081022915332647889505927193805223797226414748224334408605446907125641281996943867739261477737678203987943262389811721450512464960887249980256927543465801877182945253991307460400042710041749471273305734958094593434264952408989549183360168266439665690896790159680798036498384793217727777135621648435251433700739263840627461081480980655733530166153288759363297846184855332217998110037083055196689993023796567336035380979240900970594877172826789096578874387987849993409645387364186155119802133126141631932222209908575092975219486966677504
  · have hl : 1875 ≤ Nat.log 10 (765 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_882 : tooDense 882 := by
  apply twentyElim 882 219 1671 648588237999605316364259868872236400307821938373908999899740743085782909629883824047807285774456033367889798214564263599500559006195962184528496548595102031106497864438266156394757841424501040718847281966638068153927828722019268938749270337350289644517976352792401495373296416746129941857017762204133186791238997707332734130866001482135003349846968461628059149339173874578912702444214113596138810791686828764564631809961232279542417011095187869261597539307619711226768840868636094214111377542334995610392761892245574258456154162816408387142216766513148029992350367865239155347273615754541915257163906098294503107852179533816775962510893273426889059093828227779067655299772316560430889878402263550768366986464579129720699974963968065389205788979099109361112968126495614582625733136696621493602586176844386694393821001708791329724152112985362520620181936214449275301071275845056127182417215477391318853560697860831264450116132557199652654105549174014119512885713141615024302811168193372953497183776424634904720325377543739623196193203396945459252286687965825173647286058320372087898920798901214853741145375158334951427740196600294189740053869837210287055527773984197077014576331806225864991862646914460824364845285548503766574754009736472296203361136904194341076629038253172502157056542742535182475774401708090433259661915896453821621763837844950759262609095619371685668254028700082046333795166943050090164192365029647384788168722764119087860586326604269429185616150772002521405959419209473487609684157123392615753037337811618384681507905012170791591192958818008104589299988250441320081557808096296376548517694928567912374031142596849675948595502110428502781761978555210412732224296595506729034716469052768210542352572939408331786396887968151989698912867973573887414855222054400954627896604997902862539192886338672413677049492970354788820007274992967693531235710460556429053197072721921104152997229015603384676187131944011563008
  · have hl : 2216 ≤ Nat.log 10 (882 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_891 : tooDense 891 := by
  apply twentyElim 891 221 1651 30859801107476284975642861508725660716846056379139886687867861779996239169090828188085034902198158194573913885337009064563108144899253267731403408723891456045787122609270653694962080220377365194526200665885029321394878164213820560056598797748188332530650790962450803743216347030681992788126471858840459993256773665622247314959079385325134019993098742227525625897259913535829741985512157199544461702783070917067629661510246870972399138196969212252765754922658838495578719857700643475682301173418992821542995956894510778629778064944088457841255223330051437220208620256303812223872151907402583857767235659322259795415665744848047931884449071930361285809597960991561880770293996143124048260952229840246767505785330223331659678467291160502867901812052058832624347633113445745826918244655773152252009638920887110847355330716524516643301350300655836069491470347684634785608898773196353788407174789586069714243351986451609472983635648697083212275460273879436945418574094256723467358888735567204552835802703471577787913607945257106605746728209303712134085025116280839939599915294982148701707888755408904748622114019081623158761551163262161758787326041555562230343713728759487095857198463260266525744920709983864200735297437317900401404107340485303018943430445294797938724114484758453109681112221044559008510209162829945888262306285392839508147922943496836380692486921025735661794611032806535763289648497516801675606101599640058866232784152075568611338243999254315821102851918003456543241473973631943869439603465847956184396486089896482084015495892893673712039402983971311811423805853082958469855013526028066244490721222404491879386801215731267817543584584666637061004830254411262372860681121334676795058253482458206778161389932379340012503317006484671134661319788165206524599624724504108974843978179646805852603696636214101946004492315476040723049086394033192229299879318336639669765412404341541203999676200354023336014934287618944926264353503609602149778980864
  · have hl : 2243 ≤ Nat.log 10 (891 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_963 : tooDense 963 := by
  apply twentyElim 963 238 1531 194968705672787899872334901363318704858301700352730592730295711782661403355029708244942872872936379085793845856622975851355210337647210287454837844074016044547237835360066564475266675511744435934315497801839187122367623658360639866346182979438606533344507223171043892409234936341128535254467482421400703381030967998540768411730129757497392884087060093239982490245641396145727008436110473036794461520176821653361499791194157830882072878326815053115284307210834175284534368458171662253057654895364056792168280797666624198692042189374276982577610338566928356862779332244470551584026031407010813101294296470505912339700256913599470801339025573011738728108509133465074241155640249045821443919305766967416644699755167816769854169112853211187162788954314345458343311799645033955217151777752459651208997734046618466197377774116860133541895475295443677114246552770364820749548652101383532354469856398710520806797618493389530382401915930213223942240240942969160937826912394566216984271513124029455775494149487660707340237756562487153993180681426121803980031062413776896261191994545645508492186013284465013579463911327658200754798081631777379789492145145732683570238015842403200835044303401784052368512916694123362579833364790413452069194195960828648262854905800316866908382853395717994742073929001583463350792317483139826025507205827320131830296929745787378411804235315727414256586445835033741056380244633275292025395585117119070336388947034378798335667058848369369141102594966055270600579490460946981446301980309100879614713870879064693658569089082648323807735756388919212193858333122267736673150392279157424208540562686975902891358407225857323046427392877757420626467515760884882659936480221773078305647563538047414060536156668271862926380799138317969649707942890491901900327008880722188283156548660831605930377007143108192107714081687197029851475398666134740485267486893831685482694809280421689846495319756801629726316906690935792281161869744129453778997513096501469859187389240099572991844722167552108888190255642840034636474299645968744085764972858999867323768075178982735646215993803492403742997006536249670505524439439423513233874718831551361833252989960192
  · have hl : 2456 ≤ Nat.log 10 (963 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_990 : tooDense 990 := by
  apply twentyElim 990 245 1479 748303838597517623966445420157872245179960969886438021820191246282973505938200148493538182555439792753534348167722165481405371277372691028442257345557390937876523192866217863506964429350907840108652145686383667056773234002028538672361550901700583060083997432061307112676555146917274430080548903853417459406092477103956562183953718999946287339575159078363178214870284225969050067845434311896444332323419620066798516373458675684833727920488198196865164975715905430693416253310588672655499387130248895008800644120111538648578988220417768325413576439034857934414091809733396123435304845378263570330372753118554581937247454467625242951468001644694352742545944494883934054857598001102345666260607335978749283843061068460745730919628821297590608050687684808301615977042243243609423375103297031382431610007548516759828958482093672288251780647611392561001516335746648070895728721635459678907620242536605367999827978516439584355818425437425761065401542319193978304209434469506089189089249617122200731631282187626327972134750001088347890156796507696762289230448972603364753715769674264610039546894403464983530340281587900168960012938668447129967300204418851808581651823911429928143654106180965558870902430871600507774506738195357943799950117702516476511015765019350596675623260892284816395879844312005178872352296971834519839227486841389808073999989882063242389839221783694787773223555987206322525788599045785827870035270658600726292724132806077009520539792270259720027151514263273698635771067986523948502665835472133408453652556026365895340335278369537627655821533733959128149022970845656497364287503203900343409227128055284762517062874009613585305160196909803715699984640882316709397055471133903361410707245481828138547702655823098471581224492982404540310344565006454257034761996493189350751817430265419476170012064936835504442262021350767428740349238602484490370452927985031004616732576272863818181869963810412864983096477489038884056600303127008746900576901289625348991735610669097870334836506728951609418225459132339021596562703326776017002867260834563899946082610296107474220848702249858365070422609389997658032061375125942387622140032413882874765499795949973545282126570033473324001001774315123927967619399762115985121067226883948544
  · have hl : 2537 ≤ Nat.log 10 (990 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1071 : tooDense 1071 := by
  apply twentyElim 1071 265 1307 6356725856055363004131301344940843411304380795771112350263826055148229390812277528925496531454597010390020595323844025116833163521393572080520871298755340815024139243573482281884582229784100224116664342882663611131174469089011876409049072635965630234587669950105680824707294975401291553141382480082182384812980931231410440158863655409537708736456664991262496031702936965922862078410326430238470264675871361419124616781076111122107968347658471523008068701724606916043435089216209857726593921547144066322714306750248899125694833633155012435844277841398150366715559887727119262090896959660571534656681541482748493536349852485860374367629515452312550616324668402733143516733613675798056755579038067257687182809024485895706152024303872625591055104089197872715960395316027936430196111786892875364406737545703487031344619793141376616799388495719029317078343214564218634473789646558271872109230803660405198102998508831178136587084549196596192000363951342085379750043667705622997110521423558003208347483009366406614629457918464429495507531315310567097289375501703408678487717345416039753379097453191064014842586642842812749585456507774540212616838968145713378975697614605719309969967414870702886236833380191273487748540107661225497506670404966229505458428735445343374195429955496278256845206121377558514465861584374709263184737452029385830460800407904222866777509478333134553434439998930948049959438959856974269178817523227578964220650884216013984633911866454951828900726023028021941437629881677106387847038236152365346708359177176466812763142493778733915242564989701240423800455769626819249897291570795613541671329378508088057514027544691726594256702328770990976384477392260533018513153418327544908173864084045144031203008570712904765765238574078301153269536661755387382794534412743936708847813524962839012495798134253114226852438844187464754861119817938234879998830692998991453725117101854329054356898813606767291175265786156592289619553674958212686379668430892330602829540326968268176566880472882487895222787130282216417018220077629174957701098789090080086260629823022941704624155732396849838951594420950425761347149021002768098241478836452285220722784830840276617254123123525697780194998465933757581754725066030980927708840087864503299890114985924690205801892709306147665986691748131361692374273316400486507446578302500434453288261926122414767102266736366845964943083806713226659266897169901793916480357183358224284515061738572901164893942763999279262436756859912192
  · have hl : 2781 ≤ Nat.log 10 (1071 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1107 : tooDense 1107 := by
  apply twentyElim 1107 274 1219 840068971580480919684619346131395471974369618282985827813845088930318195383517337040103687872656978978887609979842998469837609264429724148272747887638911044037898283268411219716395109063041034157388337088381543727020573684202966079122596283805552047601665668446075291161001411174887632437925166743184234550713777203840172840300845624139911634135531877264950293565085751982878018618498090431556309168777095461354351782276750310880901034008052803048353171805294579326571763127180827046581878453505232002111933747021686145989022738073344547242045979819570049033246256120054338615648191661147416343976725265284384008212389301478378781369692327845587075103336915936225156130698152393361377696058460725598299038081687690830754432792819299844711507497601539264050778989893899138996907175020923045594873549530146885938404806529533241372747372824277039517319175621795578657037253859741841713573337971907591827876690511063228098507131369998472683535465630825120057051262628037199606333268276657942622854843960475998107269780511328160743301378917358890240383570643549311023736884265235391670703193742259373501014877637251374569508127003922156277557176440489604182435596817518011344773619153807673164859778858819074296877335671454113240437915702770913111602277362270631390447766441555742176817966655611290096044872094068427903950615261828420358088618267857950571129408361353181618070537107270053701030636393791139865737743593548532564190510890974559551180191996630319678568790986540634667955828340179459881553413238534173602566999199643701218024918062433097286726513933808769988179424431849914042890781160944720322311037884377643379701200320340556512039314648345649257485383776528895339518623352468811249767393801057249472906131208748569375361308904636534422219521727570325975389716277455823659577885883679926038053849633486375635440515234545639428716405633568368715225271944180238763056768289091396297100597492403189981237483610216914266337303603962124869854726739853001654131588469991923164553489412925616284115187848239963761473893991544327796769973904307453045649064200329425802012137924531804180677492773234526169863198186661180735265081753481806930826598250978589514607050899960333712730460067993118447069966154112697941833584906877257931674933420626859886015745809698682776580792841917106407599258319999977410983626085715657137102207159854935556465143068352773197567527588069651742988456999694137958269859707546572332628317030969663260555587538392896296258602165172395336022793568485372887068220445178442028020312388618906244459741775643602214095141969839679431929495552
  · have hl : 2891 ≤ Nat.log 10 (1107 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1152 : tooDense 1152 := by
  apply twentyElim 1152 286 1119 4957078312584173074933504755128086048324032615651887794546142385415728722580298743941384985910235330486177529322388991038359560933074968275785628490457453692308802064503960863461002545069607039213822182646799520834355332411174302867788169622889253408951054659088681526252075430544597636028976502917260029084217404097962139826910621224122266966286427947421599341301581264168612438869169595843945501538980545172735797923516922611997487456144326844072029391713393638915740324270077078914092620703412274244793955374134160555810412923555913688069284370081674407226853561107987981342138519655416249996023448103239349527372122025098967916792532176739570825417490496277881619664459545573143606199482648810980973800951522160133483813036009543858120622833722787836153954048254088753840503431724961513135317518466483399442182342264055198117017149027483301685976211820141785834654682118693064337909107768933693929455471739443848932040704297754371694944315383372624077930032467421946719674275494941838885481205067622846950543943072692195201925767716921315083130444412630362671007076137119203388671683297580362781220261922857360047477756068043374917780316539437509931264671819432587684888604864227127972915397133189578888002573204491019982823661584778382097992887890670201433186391801618876675743144294282824163532649625733106327986276039213004229641747039562842067577182746593203681558330882493455502180607081006892455606765438385476728661535918690888741633369366303103468611147004966633279494915668045888619064399607352935865407094892408244715925943186042439920210936415674605784586632863005009748706144849998353616759753822750300689422012812607138363202421435059297870833918385963242755165416330269730746023535488366469995717658097529066194371273932899921380839364035244121328373616888568345506494775280898449422488293734768243810397753345842118886516094653349867673545780409813035969492348231890633879412913111267887281863503370830684187223664782409122933041297445722932305326525105952241129141578226234758226834008530051351227741825712116826940667714734328372718092503782723308072694806969063685713054105353490245755066056377825712385928527480310018505801775957411041676613402258532280152255406226157600917408063042249748197108420571819782837794894315292516508572174464782413803574704677516678487945315758238331237187335440293220099384591808378171331653772247047686977904258487629378193873940950526164478033938231973733111350136741465932990021550651898727650763944152461258047033552320163111292490828021311025149670542639323487185430852668164539957674262618987299365271787600121535022894612406449836267982204719099592621440140332603495861634439207644428161316226668405317237918799010695601688948594704384
  · have hl : 3028 ≤ Nat.log 10 (1152 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1233 : tooDense 1233 := by
  apply twentyElim 1233 305 907 691477927341194923386208375791385964283045444959689367501480031901319470001797333643258114939900489909296820966238157965871948563678845998875156201908445212275478693359326142268505752603377727635159315125392080222072260830159447473343639224193411407366976658902054463719174832431577599909399987571621221493463057483893499430907950313247404825253937308284067479442243202390302927137302466088773092645760282351654657197915963187042964915568850052484370634144702436771430513063151557299915581313109363073669978014357628492665710173652290372955838395722174817585457471200679441113858770754082600414509593122619548746539533019274224288107989210007611970885777413128827806646513907093296965046631634741148425742566972112701756527738121414706194315049058771568873133388844952128983281841083087768683405843882385163713111116483343530967394836484105970457973495659110388614808671474679905477773131050591723171949870706205915197502987706307670592469038304675557814619868558853555066215622103581976991932175701831730237836384829145857793370060982914692847992654348488690308114021651886181852718479949438283238078470389739672157006635270793339917332456732833705994973077550318164003185994388039456104342154322447093859369612973302840842561507276706839712868831507806169229575137390678488398937604534159104653838546114011832426865065730468705752025089319945035965391519527355806294686863152355165005003240508710142634720488295002261730885097235056672788236908376302763170055640222862509366626696113187527367503598092899700320463834562759015852428545202514084237217702382595473527419938472306359585792944358142250652258516740136830271702634704779465606616498656023861478201956215031047301490295145428710056930972664643296624153194893233462949902308132727142750950358435041510974315130369837295711791562457421139171946462732142941610228863388939228709849462252177316531409253433226690468765289678994771852236735963019245785974998882391346000270628386890644805049889031640399342315041346463089334178427673819613649057167664023170425935110150993437605356999422543647373860108756631632068236313758251776451336133751826331940524825580846388553108384723052466783163562865056002378444534363892240759868272267376003416297993739257846214640549680649058509677979737248524811481392907647799593590988334997932875721147618382150177953910742399706368841880737761163390230567930495695031989112574164884745631819546686269013506771361153691152236991389048869330039689528774741255003171661858369413100034444531779311524231066916486962875922947416947984708912634304042144434316678550044428440713241719410046713885305576947057705251566776889336886835835625550680885240298810218647884307822798872414596021352144044421190758904642085948456731121707410124023298213833836080035900149460318001028281849873104799002825771582845569080103639263298316162982454817110867151351793960914479244963545238002183828366991006707031295002814677325084270323561151137590175957675990319104
  · have hl : 3277 ≤ Nat.log 10 (1233 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1278 : tooDense 1278 := by
  apply twentyElim 1278 318 775 5988382773861239810847761781723742280682220027461325396993873645954472531703382771806435008985137183914445331907701151695620398770611726150232399006707617979856074288641589679428250615169131024079122210017164674378605039455888839137734971111824558665302090469458626906390127175598420198831086449844871459969266845084889601452804378618486844480515623028489818891430255425545416556507671200441433466081693695753892782517855124197030924860128426238290873543696932390532006663400807664310526237067687702896104453136532571285797552571125966280522954844990577649405067919657544729791218991310916479190506287090290307983689654464414950374961431199025284267115676944822002625403911936530994096773812961841729397945695725313040419505272607500281949699613725754289824197129250995384786887585297012316341894651129873608895109261073402790830815486597417558552096153279492736093498697842604823892083009718594996536266259887369835667349793511297813814968156181661851580840592588387175665801269894243420881831597401359783776774777548965367795473534396913529475109328427232935546834243920532636549448837975104859836314317174423205801480716376592165015682878483726424498664718405877716794303254187205184593576892834664473255068182107411769805500871859497668071322404659292353712755581080888599631696050299915640123774628509945003547391635642733134689458064127055029748631649052551880782030071868498963409467857038254492347890368915509391276025630621860099793886697396750280506261010065395246387137423834663579162857207257070084174220328233082179316000360831585049978911571998076051169762118497300344972677219184467132392630340448851594855186466318663921031420591851243207018135372995151013930035066762695789107072561917919778288576112261598043258648614776352756430576553548103857791498759160041772070989314343475444584949761739057605902647683739505254451100534103292550417225936692631449546247127324744260599512040543398428386042031880487299630087774525982678563005622136718614177098990812818793442647176792982575377283841650202214679159012751928721910269212408300271750113914762475998326253534404581054018487035657806350529137055496532453929661963214406631847866416317077426911467443026467324042835056696453829197441719845506946938691490114061400382465822832016771311048355647445640042411991475870061300216358229432907610897829216033244560707285073852516619975936920263611210660140689778814195385754302639236965691037366197217431410624575378254493295882475318801194811169023990364672270059738710360448012636236533039439730474925203721872809113975685706531346298111064697482227304477502688118596807349400444386442731183497833993873825849664559519225584805769119228097247042949134805415327227693491741433604474992841400841929518333241485625503803616172052810239798886545900297368641165611633186266781657016444871628464747345221628614369123867543749541590543919145484786797302901203153599891762803754173907658948302195529449809940275459515165221338982893518221436705341970580928437898354624154007629074708822116248789980777574045173981036051453849104071697416980229345692887693647675392
  · have hl : 3417 ≤ Nat.log 10 (1278 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1314 : tooDense 1314 := by
  apply twentyElim 1314 326 671 16606961413406016684160209508945658548880809663497322919596663604952437659458275315911240436055085385129329326510800960085483007810155684566111747419111249186282539052858665934183609303735226003634962032269799506683628628934858562659116421873616573128266096290798205925529763196088507786023094101184815363969549035879516404803715898046129673502232328461431372668121924733151594026887957999798499595295822801028943497105727029760157897916477973766160431099766569743869010738984361965077502141249450424586238608203862289234579681719016363015802900907524403123609029053082577787325252293320351842272359638901665281697696004756023370373411216147588487122070047300921411890072022393491717486864787124370285583180311029764897358016906206985398746911370430985357690240503467579488241301661122526677428406348537511503390051924340535635935263100200243663349401386187500191930330250856572436547434250114253787281811262977650319227785224410339012672366367171586176078312470446311553018796151427055289954231627792081064940321573223819227816831096396942009651167031694640849202313230753526063098773234926646838864101230915990134533852545128041003302916380896457582677200812500835031804073659551307455773119353709708579316797329601851036380437178819516519823114612036653895770846683534151586832779502337204560648489856116144444354862152608796384366383836963642540721747260387605978593850820613010471155670320958386758224999502110588147658297435028268818606708542747593262223630281176044724718212412185039620537959370168499131848965047028353070956339847797201073495218336367902504831603037591602510045335842169007430695914635035629275517401471799289702320475199010520747835957432912477531753193781245099323029797012251028732518962237058828040893479770001826615580881949470259637820872990565892527920240340648878493970433247159120305544789405590903405625130374721419302161671968551227027442972162499641113224255841425165246252357414335466075750248588682715057580186516332740192897736466392051037955332952516724134687694823044356474341573204668484721746501577152894074609215687193617191336620962606317874812008885242441654158396876910316659123189345979498312558189407207623075363086218307817097015315352680077866610252623654272689698152269297110733429358732850697784977056078411603475591876910409618829678596635215895774959488778234006432078058766826997418353834417568350059305051565663572396564319871153333754105540171218609477816265438868842368906585723059748467056883858836271940769913825754362159640110304976528673857889765647607068786927968664182244746550439093921861853566659703586093150835686676697177430417697231330186004619005050031745248053221242360171027525687423333240144729098616316194930896951802384436510055991434600433486857504744552500889387579113889519332659994355054904101829631655670081023502900637972762593238007275589930736488640304261427480855207601494230511825787136059077437941406452948565452931929223726494662258934502673885555077720744485363130919040958007710571041897362863918184470115648459823647595747593936268543629078993181406129944936992927134451533476933278478621721373803244317438399121722221281115193876105149552122002251863047615181756326392189370094321664
  · have hl : 3529 ≤ Nat.log 10 (1314 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1386 : tooDense 1386 := by
  apply twentyElim 1386 345 455 3594446684273126784962980380955807847174531804517904258511254444431579740877630236629637064460746526346389011183536425201201993056332904843252385189650735044438686971861056960799601138832475562544118016429547717220699914109763201884800214197883606090740117442266208192428069111402313775487930759166617386152757963839652282265895075218326178828388802465254009091431770264374466750580523679680369847423773874561033987155638724914153368314202731314680151262823033449489317597855932280779826887736256846505970840035673179797122190573844726633805147970509028539834326995846220682408620322922663767534278480066375362609073263610725114555678405637330031282263082639530714324280903745149838656740461277001222446900670442951559995291580146272545922240400936854318466479227497882913595682675506375083783371147870283102310757478919738116563388357483601212589180145973656267891623232318364586437877391843212329414866179615570862293825430551413885644290149201753089214065263711292399181230330753892350440595323941325385336146006203488975850779420881105693113645395459320153787110649591585788709467408230017825806522668457739503803001426271532298745627667061344413761058406614904963893378266613549265551588362218738294127021783519259973090571955469715819920224963695656564940726548173611179433277898904645298048196709998027773229275140455551603755531856647625999957860080761824105336792504106395574941723929790462949829176602590874484743520402713866142929923087805787362574229181993523335697603480655576937385080507738266046671277280222396224011631401112485275003683867411924186599877381917507024119631886433239458977502216033655722011827186630974347902048574283794748988374272207787617341003151383484731572195909299850392689995547156106827635643546873227013099537809523852628800836056948571013736711771656929944356348176903492031961571679759982615971069564378407117289067066888070203547268677941985630273227746879284356047618732075883227717216557283865739683782469826974740194957259003601883808219988833366604384389319314337065439373674769346911842530130813238778924790945769110096720898217409368621684696306332476082690709352194059064653702598739348899458715997749550288187945461670824758505682259849227021814771473049645769731532704013388996286423416664451857471404980226897974122340279754637638238056491768392264209084872279096382444870364907783544627597910739771941606047862726424446031214602491467818599501232023831395723216445859228023054643034448570450545606056250593922915384898433037264796023950682500315194170876775513292125145938152805045158829752164543261945212804185565533310264178463737345504039130717771681204469432351714882065363281574969413844684344262559922953692110285504109541514929963292119761180117504853742753375410924161390068001447432672634586658374094851011799916627526912027952920694067621132991546542201708147225103129574327761999018048773167159825346087698778386988289858396019974819340506168133627165650321242666942443717756642964714625988657189836145280382537439716573239521518506916365861667654058555911510672654110306840324877300494557831776185271785302290043223400847979429008715926200753756721501515136611216422588385341383820698492527730875424084904395015172620823481563928723208730910053410591326296091834877317105781031821144320629921060472165662433708364442894642498984542730046825813067065848615601300403588070077760905803615855181675845360891727557419705684721664
  · have hl : 3754 ≤ Nat.log 10 (1386 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1422 : tooDense 1422 := by
  apply twentyElim 1422 353 343 533064986912680062338369410302235091351802072822483327308947015727794359247803501502075523907365677599674750988000117002994492482982710025367285155624480520724167637241333030309954200148114120186928844971670694210461290911309064039988085039056719660885198223353060911854845552990894012731668088228968495939612148875286637534871266415664981281054185008975547452652378156269927997712667677261782626928687395581973988721821023354287715038046807947924580642292254201574444671885049367861090162227071344895253056725834281677492059313110003669246178640188025166675115507992479345627746462978771688906178156625494091619660675709349740336470695969443743338838363689341072272532793391130480786627357456567116795607982983309252685530149704787004001286022003879258440381583304601017764605864583134550464560418514322909575518754357877191659178995297405606076928365950793853547256354903084249906171754338253119519969610013882481662675835096663011979830797175758685987737104669223312326003135845575151946059673558589159126513768127746765447559151841981446073751638403147208415898913425779469976774586472857002606083230535982691826496339858804397878532214514701544666570592875678766267852703704161827360173576919719704202526840607932772248968680772616274338017816145308872022824292419542620917728879062265971479888037423096787873004817843268557306678178401965991707658884220404636847396286873812871034969973602339383232315680922055126753079981812918479236798015960490939311719334227200265797935358724705281432979735938585843784673014774660987417264970357717827352499087426128199803327442893919940009185170045389423983429412690414210696879306660625619286649376764721425760792984364357040947881489607310254813484327640080473731927509956779021137604990060243207157443800903253072520887204303166903846073621028976340282603413111955888174035956871290089953886277475092830424463959025863862247868240985919494657429953663303029555248960816989221053679680245967221649434314416540480386130282359567410268203268115134353895394668599216272240668009683999829310742030262072135444837393224069849036741600530320767098390698122999386739228997286616635941878153743061943833269216606626501855985963731469920324677215819596305562123099369689361914865175398996263677709451714204073313534196735909584287750354971603471449860565102056470406071322817389529727046026396836642521317012116502289269843155506052093737821992998648369902625297384592193386271933729750085811758104314282076719878347817659068011943281435605659697142043814088321522936956182554414612784084177974756792405137771746558678297628668932478976606931240214630285868400331264845938854569730971482209066892535469710511685920371186273996436143704870630178011907992349211552159787758429205515467724003077874103606530486047607274744128939102856634466694573192246358056864411110482512791895236176824648426948325404546442103484780929143136613893305446737332311163633567050906020386571804528803637332467021370892632633103110870124648079030299847986281617566573137273987657236793616799659641988987951757817873593995273016584308368745188615979746384722095125291891170431125438316489810818369608803516178137418125257339724598236655969525326445094722582958330349907359736050755300002237804323094061058448746849450744991602547313634928800123392188947595167981566606722544400257214734613837388407102012451964259779719777128086608767993132012689847200546463065208891891969737346139321710695693943948400408282685356205382782931320334783669339191058641257878881354813692198536920438931456
  · have hl : 3867 ≤ Nat.log 10 (1422 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1521 : tooDense 1521 := by
  apply twentyElim 1521 378 11 279773087300489888100549275888482483909707485023335394604731259606160371109793830340331032499931972631466841008212086778105602389257060025708616040708169881119073766754761092032334572037446333361741774330331109611899728348092476006430822147652503689520949159889877077051254307708069119271192127316636026245188127540881644091840456923826540451082681700963834983532457611919249222145126108468475233691844832824510632451860858815412448504841451034803038842384173111060792401688110257196548847502361041814792641962058923015004931050710421429577342886903919685156035493866162529551521507187462945449937099811867691057806947137559753840898477866671668431120150394408474132273340888047131909689253767259918177774202500547772673839444028146500887047979259477413749934278797846725147188187610569620676868939287397792610631352977771613007728005549708099884151662440429519896541034482267466501284442192245332023167098527545314476081434747780204380547147164177351432252035343757406342009786364975056003883033209462819795923686108937175335969190206882020696711527814791523665058448735437669006813061484454602805900764181003605359245430377428995482271160536067808106425750698831107924477756528775252355803781055140430610774669759830061096888043277421858086014801436202077498592835998045741300587799623978664437148588095858130752749429958639716100487915042616761046026701437381594768209675066636957924766503391621376475566673035597860869105061899044449499421640349335806234826788416741082100740378166389096575192238947217616118744216234599761694976775906672806985806370200650371951306580028642962104064683323963084787851060771656547651816601322032415566091577503530023002406923676090089162087550785457459907050852417347062013277622601909856997639817492576780065112751587534002697840209023887560594683112748526664377401589569710648440908608517606856204256580422872496913979804258803695967456180982025481401238178461230760744892711488683051900328324545202401448875667709045560957693824490011621098109584817174258832706627467295632219868275215438143621239595963456500638861998645062571466714731946534621609476726843701478718820973469385384165532585963416253049801652917503280251351816693861512135227499047748473167600413162516051568668086330732427920850278948928362983292779079047411825809831096928815270942650726553081095168471397877554024610324210481149955639922260888131925205219596323512403330201053895972083959836742248543500941042951978089320606904985243016604385126208369156103926016185122410252653896353608568307492098487763957587489412110831134625742635612158158167996961944617688393970838321714026448425775584375799241548771747897825385045794969027221537886053159444528291716624289558766206453207251512712970691456332101355713710727958794809546504062733430205147650989071220396057754953570310383761370090360174516363758550317520477896348445552525341508358215380169100657463899531070799486818230849154741213374590195854458190383016966450832854163355798089888093691049323168971584038267229427475479421005790641722139086271164451190629933945132542502156469468994034587693559243394188324252623083881714367568062430594286490506771065057662258042045354506990240671293883170072869310707703462723530016286010832584426231881526619566170707404165066446071793883270567987539158540455405000252039129042574043723143071882582287907974334859862525087256293178414150046514291360140756450004128746735040462658471911211143358475695272663345330099060910140326662681263376244019227389050161173327697460316606734999133879028063104605687321553113257996434361377245850025245350434099798517106148409108692099543966002901752472154960585936287750832706969471586922301113422733886878642292371785499985703051433048382146374355460186915906722895794543267151883596698541186797523209021496004879605953655537680590613671081305244356744497332224
  · have hl : 4181 ≤ Nat.log 10 (1521 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_423 : tooDense 423 := by
  apply twentyElim 423 103 1875 12270582656206679686972500861342709956730299541357197623665165549014748957749555240716412196320789828938719073831039541085296014752652620389635455179383692824769553092602245827157004174367398213075682882662514666605773684774462094889001744874602425702329021056695676819016906626175807088817677828329909506305564198417824009655435355042887894805130373273483065733759645730319329981159873809425071918658034164446443032877008352532311677562184223035834582333138818678076236935531641891495314475506339043009759827826557089704706609119440089678823832726760076665569932062927259361645260946276388403887560124528099299123478274490189452200088331120052253339575881900359145764876205573662681671699176658973604152744397825046429956011250999478568624324608
  · have hl : 928 ≤ Nat.log 10 (423 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_450 : tooDense 450 := by
  apply twentyElim 450 111 1895 3998063268364649074573975020533139885629865269824557509170541523689719830522130619062532920442785286658325197999536247971136739783031741209524448034676902221649684718238647008678304943868793880169239976413501670872071837319114086398274613884389882883002101430585407607669376686967266590843110498247419752470291399528406300604890948153317052436852845142152771253577896009738936139761008734850505266792782131141697582179115450880632573267810335868597492713088018705777652491498126468515138115861207611836358881274376332958475684424963869702439074538526264597796617364561015281587400155807551975388371983654207617005581293523932025008028985422942188735093783108099272459496809056290200265804260209236059385287476316898189367537930499291427554949231211519288723534984002428560962510811812810781206912604078866432
  · have hl : 1000 ≤ Nat.log 10 (450 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_531 : tooDense 531 := by
  apply twentyElim 531 131 1931 288604841962841416563936008518275678231883207702105950535931520464479654801993557344636239249811513332348528403516290303926781991699977439883208918046475674073260778868503199212752200198496953729574726590013067911498842266396837090355264323814461664875657668790380480398330266073345579076516380641615559930129403536460246617835477271524570471857721954537006627341359760849424348811881892208659481410898372449875365823657103595307855275880495566408251886473681964447963519812894642238051145261047976875527821821874381749964440139808391614390089532143288748516269279135686245295669349932924014833279308241729070563066916208515772444537054865743497282061944022405843656252122188051617701898408013173584807482242404610581368388558608294748572102460023929035719220918925698967722464150405646619794921523038212384530035512901124884531499233883728414595991601259749650636160006007226349338675308446118350567471188309369454867207700425790913910202665105387640141440539454752916871350379981022288858471825233936384
  · have hl : 1218 ≤ Nat.log 10 (531 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_576 : tooDense 576 := by
  apply twentyElim 576 142 1943 4091102359234855464682668512526393656597542017286680897414528862016722900140212055505670374760976916135721536600516834921798306545615652794152408402675187234535537041302442550022536625481425047953175760863810160308301558820785576993717768891764315396895852625597197816466086609089561616156236744770943387132732753604659481509496684472264948801295797554727046616598301703355937816664273290468640288614758631479777076036942374977130220373410727895259091879124277707190304024712603879218422389613643853298225091013759480279413782604887788945796681234434296677905871523036521674175178847932983394172738269425326319234616906919029065942717541960377721039328363727046310676612797983572442648347451987402921957049684736373504562254121293199694768767505911660585457342416816700479217321745598712873495993498969930947824920173959336876964006726394571510240852741752492827524725820944819549997486209257463514492873473929806554381892181000834874151902012334125259683556794058276995335557736091150110510021544503602132743306284216193660600471700348232959090417585433700072812750536701677096946887586937408257518665842477253001216
  · have hl : 1341 ≤ Nat.log 10 (576 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_630 : tooDense 630 := by
  apply twentyElim 630 157 1927 11524382650297276991922855849345677369900377496972055717042104195226363689811846446177798044963804204819805000783652574152584291994805646162148819765706229744566165712732829966003849641511162839277811497947839027220786619985239288795619933584896785185365733669285540073629755128885845204279598856936103545959603354238793615713290893630606910360638046589186700971414666271767012500108221742267264970086190749035519623450720435593493973767912798579809126753402357094618278580485601401679804139171768669500817005409654891730266111798165820281585394001041073732996177020013737231901873044364321792559473164175031193865684624409540297807241699172241618531576367860263811474178025425565012888386782962247220660803191940546585548165657933388421520799304922660698970066033130258276623086526901100315562653192362901558732259532652058989645279998535218574580888067300183948387150149051223595378534772400774573281205588952981772251642651662196360345395168214492624150234559353023325567228368709200365455451110388950733067877578690870534136618520833201180942114772601440587121447206499017971270345294768923972695396560672321540027077709743416266967098155380402864880325544192200197236734071137652492603536727151102386911148467766028434491224810376870696357749325824
  · have hl : 1491 ≤ Nat.log 10 (630 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_666 : tooDense 666 := by
  apply twentyElim 666 165 1903 233105099169017385589337374047060792580895829394032144318579737552970946193450651477671194141197053360794674593265814903183443723415417403031428000296476829476223530975961363439701327792459236955759661065978694172969325131055479893347890577991674716899890862977979529940890065609157422333956357739376700998681674815000660793697215051558189106824564788280847208017788500367873592151496084493675032243989216233074411277125692132809055907010197809872252655097728696548420479828913212116448330821467777268459983723933945027535571075255187854314126369529414098958735567256317605345945332882236890056434206507009765310511931251789445557452615804198438967903306068093454474045871482484732922926331296534004268617609463351291190966649432187125275613485414853863861554666388964554117834607162234919804952844855607434382640648482669862626257540270852840905125923904748090469029636073533614402255576768255485844676660393353545391932274192279787432273899293414770161634064838856240060010204758847981297798022466991878515586295711170166952365019618132948282344479098819597925306141167856742582738114692768459752992293884027729675987052029455097356670030875147512011139623176509313178000681226299947426175048966797192285572355610629827175167659948484276110442880674567417346314704857943599228940241319463817308528225932254071771323748051004024277996839735656448
  · have hl : 1593 ≤ Nat.log 10 (666 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_756 : tooDense 756 := by
  apply twentyElim 756 188 1839 109816353859742654040420233992602668228309024999186123628407213617085561487216418196520328194423691331135970447344623506115723642337783631987012063208426230527381208098786186120544719581921944961639618720352070048757390340491138261825443082851020843884220787644574001883764168370792258403684043833430015128137906818968461502395740202192960964882417440987426738959860030344973671060205635149872079866888498220500170160745777493415179889260375731644704562202676916348053705732478038093902138270116005760267765106294660300463995188528241546919012805765278346690131657084094051575678608065602550992815114858954593474941459002893059527355341679106684792946496603373312799444624698007906152727120797059515016470401297258309109984365388866767397942882788773640254347137530199005764699954822728727043065515969552154206179131841950712204968992953429686875145538602073291863837610855291215221651551959187439688051637452906395380990163447470913313480457199749323802545900750821888253889181094332421045184053229154936170246810826113087895114892592675605027204769080955879863246109449035319665523558311339857868780147029861447600600888388652376886685301970072739520221616802418818869203437614397425796482749630638787252478913929321675775427451648728852444285130220902692338692666621434353460659840417551361482902012632266585737879255223723706946123283962790816714424582932167822676680929106970833815057805524906081798610807934499536504263850549322759213182922930246741720983986572354874642142245288197200504759272066422982784465327863807673751534152682061236235742120925709857478405742313468854272
  · have hl : 1849 ≤ Nat.log 10 (756 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_774 : tooDense 774 := by
  apply twentyElim 774 191 1815 5366019359183419999356021192796685163659510281031040572346387626587681598283522831764366427455573079817344552253147971515224340244106770252527898248044884970325539993700569995386666691504354830120222834378940820952921584271544951419861831228290411047484409616392528316097599556186981498824761836267344587338703783516841547558170406727550401420880412874677333039596962523048220294188176551937880011027255347986327378638078469538696002670749332033577087889498667374767831377559767224543857994953028857419148288508748374062342323930957051522589379712522838190807810763995941682604229715853179491367824512592839942283804736005855925496541631355250039899031315232807208411785215702389546152279799482643968936135910458877450853230017906620311053598803560578796412525664364909939292506991458983517932439499518477554080478604797233715135770897045326670412625354170980280134029927458693330714033113886178891687393067526509058584064348585325497897483776385389627227146743248556212785381062301225924956069388406024997116897324703083378352989022308590223396709990888439699670834045817611691116548145580731745807694172944005989272927286377422442672099041372176496950484083723955275846002127428479628901116209333910814212103221717190257793243634957152801276995636552145901645178897790226916742721745626867679989554537673724354206638556206093004626117237978170877547999431457137456426222837413801963188067290363845607227249726748661588533208532036589799614555450889677808843215757273201985285368774772065098700506594610004134198337705098947805676807769277491486159029223102262259899641924686810328352288105073262076797404401610094128007426464546816
  · have hl : 1901 ≤ Nat.log 10 (774 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_819 : tooDense 819 := by
  apply twentyElim 819 202 1755 1977615950473052664604670840208823976184083287168867867052081706187697622343088895702255424680081157721061797311058134542176558861638052785228210070822771246665043124330620818265968880692682464983078723256795707850240591578533416744842790789188183483924023607663987816640212398185221663392679142984728843340974768498067815888299699998214247119937377547017595756058644450642420238479099964629011527052706443390685210419126773704149058201227686866599309611021029450699097603834466151903776590644151854522979636556743440107198670103706041178777257787369010800447206624385125423964019452412971805128277401383852216459588058355456403642701043996848125076061431312497004284954436929057486977851144154390183183782425452468295445313858739163810624591476953133476613400726006246578649315669011062805194198851781609096299449947674179199378349199868810330285678128938275408170630628744177977976445843556997130936878079320546042224873201681145139211110985092226475040250279673349387412672307532198574440169519255563737867032537906136987642625556111357058941566835818308886645225437759900449360134820024185964945314135375220535834735850793912941184926656589633875633307442302710031857777758871389609753794146103013622469617275175533169390408509206619485204741546747383506575462412198405563198801612776950670891084471521798609333006197218158825541572040136638069584663706128064674160193799321562635103671931534310540287614194737335927848466568599237949740032861069743254337599652942894159173015996512041292886920313242139305178502372924718680620249998209830921881825752179029003938361908254969319736599277363334268535482663265108041534608583203668440268717913973146006639227965241898005084689090562179859399222763409288381875887697373948715155812009992790810744472993792
  · have hl : 2032 ≤ Nat.log 10 (819 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_828 : tooDense 828 := by
  apply twentyElim 828 205 1751 346312105187706106634045081222788910842247226607523536367742046632485308635234214122451252759752756284359904258530214367764877104313472182193605369764742383222695406380044634937339410429747323175126359445398083142189048752309820925150020069428308007818588009550516836405360471347875594205392448935922565374399450748921379901288944104932242179283831802521269003717678403236915952956725653082638085497467746583551401446705678383563818878302074088369013404397191044469939769981590867074011562184055407840972343667024076473782272462160359569346779473536416746644969326068401151713736943738924077470114881996725810166638483629252964996950960351214112214095347749387403075743792547545891642365714825923073770728816399018204250611750669310733258271213627252662394432383418918669307490374884198662247660658790124847394721103998244841539332834313683548898879996796371567955388433985997170587492872319711209692122026824748876871601125676057572966935207320760680724258095598367139819128963884605533699990579519296836590707590047444728140041645322071891466567571675047454993263504052726983494852423102363864308624749162464405010539350641104325636111695925199261451211828604300457401743560658271901311490050667313745768695006016473755666282577252953551347757021006946858046895925420813863731219142386736809170336579021298665676144040449915293630989376679018465863333022942627107547596210935676377550811666543615310513543051121539634668215197660948752754820139107186043895879953666090395274907640073094667301059615086806167356629355563108068471181746982439389635782910834062946624047000697455162532341520228830776941614249820720061506283256100222373366718271634187591399855124473273893496929322482432839077050889111182221218712045579805067547654125739480117470206832847993207799009473170767872
  · have hl : 2058 ≤ Nat.log 10 (828 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_855 : tooDense 855 := by
  apply twentyElim 855 212 1707 23973138852022448901101125388959428670834027292905214913124248341075303092692556864932565176056291243130278454516771705612757846709916917814527505608907585360224370543649316982350840536529514191404437277655507770114649855936835544825034141205402158103815143283698825201276059258924660857943835211397943262879548170563106635487393876083718766946122671645573432525894543194118635955735023301142217093819730742449482474443363473718968950834362504931114968963042881229946496891041694591479453491979893438594993434404889270217225366955630568983143064318485210563732829269755224700249405045679669136694179735447765751515129736808193758923778012859909504296150067183493675213381372392999510824618892661706091499945957341002851359123800546768050146557222996053022884860688462469477930674971927979830814600040873703613072632939956429077606423220380697160503086420322892595217744027555730721118430134444433139477730760635117559118320428903351782112269265566282809632725540258834212297627750805968111994836658028641952147560774193709213697363972262194735289452157199643112646704510896593275541582802668499913967253490527052104698671646765974263636752943482853000145615741219867221801001992420652883481292222444284579578443849285793403526980965502086273323608228039397399190019875810407663346417984307519711712705921754912178989195195745007547461865336282874165505825904466123725376343514174011975275315580781749302287733047194447959812368526266176694874409844411384344524625130028503203860068030792064553672754405885505935391505083355765738280060779414310513112869230855130901935919499861167002444993488839426637019325708077961954854356539220576111749499763764730772096784018511781725507303463575954692720619824367290751010170863456561245219787550267203321752282916163208099467028031823790416588045434151917307439955310967318732999796709482113553033592654966816768
  · have hl : 2137 ≤ Nat.log 10 (855 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_909 : tooDense 909 := by
  apply twentyElim 909 225 1627 5612437679823685180716446454988829570939897231689051675469595401360701285559713051258842889654701649120325869334054048783256363346321163875320370199544892827613064281220661444186367975845343244810716244416073247102444798523608547634988211804129262892307170838221867038788273766391002212516635146512870314255631259163741780642226540205377074500564049530228040555286220858669182733847352383276169738920569785764377194359688257877083996903886886883819908228487863291014387348131448722556575007381122796281448226646960555427888586277794008435468213020804343594332950837542329538068224023597030277469406852618516457278795280737159749658118369956098975581578804808722838191832376818909932946660295482651460002230365144796349138747817259084324077964547832930439181947532261598877953683242412486689465740867500736818083118738903705155672371482361647200363123943200267762724574762657781701019497424143556550532860037105203291649695033943944490897787053859090044038201487463644142673299911493000096891456306433663837756611072900250928526253762132848963664492831090895386481224801466047556039359149979529213566770779600074492465957656670698719596361984800396565582142709773074442239549578549741735926928422415953594380790643136646933551926193708195518482327241753439383444139696337517662546985948246732793981600663288148236828278940476079405556485858273180505859657181526845161935220053235215896258973831719363930207021584028891882942267306627599081224639277790352315639195685502566861124317261579615972740161232442395279983718974142820112999779852170465769140867967106946421313397294040860798941893320184285083306282601549998372332303497793414184200574556536730310480390896999425399373128000598715564826428947584514294429098061094811638252205695483180521580874272711840698036105797885109142844225755929579473608787774967918679798775560121869431293861406028209319206875118732887126702004637747815026443801134184714404457780799555125131102998917933294593482222911762233649385891173802040870566342177622393767329792
  · have hl : 2296 ≤ Nat.log 10 (909 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_936 : tooDense 936 := by
  apply twentyElim 936 232 1583 4639940602850731683086136064558007241533688123217519396917473120928393655709355734343912073158558743700133840429090262797156286856244546343605811691844027354808369455091189762199508485109350055951094403657631500921990767589816504122111229593091043920683015082726349182913762858599764528515020110890177463010651219657836977217946778631426585586680815578544318341583546717009199572079339668131224420541156908586683072195043563114395753465119649495597424778752297102288514619459972732666993139772078136368938614343896324531829865331761273869268176779022628944789262856827607860108938591436079381895392328176993515598222850625945476469028077403028859399677212000763722738564631958318696641281794056239747355998304208436534437113833304182041889209532419221373282687150482884791777103390503104899259538846405991168701418236661957750885794907673538389717072093949611084154900039045509733907208916451848788115397156137176226641173727028621449699635117677074035318212808670318994025293014924061437582180080539947835753828297847829135015684140661371189012670882116228013790345784728193158708155806119992920048856083929508226801082638983877013080144772057510422400114693502146745396559669223400805210638675423195115110271192732495217098689226850607755936275441170051692768614025209454652040472930622013971888775801927127955090207114301373108440654146834034722276047240715327450608180736045909229377913292428014635475987396349968730126130865174549952914294013301041974590058251182229351707719064858028246444817548503323695076528768501239149159639705153694973339221086834907301544113347347674858035260695927932835713535744705431999167527130138380169368477254934020360728435674499130400570248979677638076668262591567898585186400246094511239839429727244712638741503039838611614566269436378469918425297791145248322350595521075211224313456214118422459696315188775507252178434068363215668999954617259770622124571284823454664722493987820501058838896751552087809890787655260117875924825455997954690651670795612726173932447365801311995731574631503644301887355196702096364031707233628516728524767232
  · have hl : 2376 ≤ Nat.log 10 (936 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1026 : tooDense 1026 := by
  apply twentyElim 1026 255 1407 612622173526887312203314930240848160794140989740653409141715384546858748996642729453965456745130109428742124782519152363240435715769850778080491488035782335649963220943619072851688551552150774875666816162435137975583552329732000851231157396371474337538730849983515838096861703983048097657127080413700085663716563086153776523913133251451057448228943378124317460059455518981090002503670211724244531810917592025858542349773284843076278062142526850175751007045899213093092618820053523662562761601701331144531822553123385071803133730643412984219274126049490387591405368313515521858420367480877670479513641910226305943871028881036910214579011319362722773893998182862849698151232388998463928469782027704994736339466173102213787671153504594492951288932180096793342730322790790361158229456675434009792974054257570889780551695782739198605023982675722087239525053012919152476726877022673300815755418746607671459533522834264257627029720661126557959575535568828180709887551719212617150250032430259471117579368935692799874225274853589800203020639197275002304287852207270038014007320085050001087642549975780846858537405724288825486584660862536308829817673086463262901715873666961828112451567757346635336948989691755627133957961554237484336828191536263600048700370175579924335269747157095456657494211220122076605254841943529535886347440236276582577070103613350819802684671351530264296133053111031058667660434202511786780837401739524338248292213834740934960263452091020790520871184527495162630044548032707326607569183731610348338027229897739257394476365621031252486002719068565268039172980472608162052502569182620665611632709700260792168356804743587462177927186523634401118116162380087407427821743267416380928212638998504526396044987477401011588431308662792345677694944193366141923243112148859245589046905077278108771376693847099204949329048439005670722953341601976444886211065776311604405841797952007662040516464970846350266383702182385509180776460335501272765288482899060076787304184664945337218213355768510473534182785860833644257908343279742099258254545415539677444434061222805155747472896019598211919619783968748657665591208059511662587595052268671337966672620306927980786390388077046428463040054640107204212567059227503467771339858170307270141812238499882499460585690998455682706196276376160756216276137113429761778325442849003956175043035136
  · have hl : 2645 ≤ Nat.log 10 (1026 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1035 : tooDense 1035 := by
  apply twentyElim 1035 257 1387 16126437503150421419267585360202652303440330757987864790981839152078456203145337030410764863086203694168350311301533432888425149685659217328430355215754112225007031865240614492766285696718342576432911435206178144493372985081164106597495833415049642273786235444677767830334875498792861347455482179046965402810570304163305796199198395780576948994921211290002964326705904865028124389308888597365537151464284657311010710834775167122966005454255442966629655469592844014271373131147201780551110429112729845016543354885392581392288308711477183135878107295956317417687519222748364146663662047319309737028383661033154849929258567333912095711128529749143201667995874626613939438545155523179413346861694954776900664131005715728213529465608587396158592352150681783120562971464880228555796591970259934708941896384981090163070074157634169169221717210215983900513981842858333464250552727868280594621059437099327199540184445761059849861663620700027893789654684381976647832396655623607135348702473857905933964194795892766041862022415774878424203387216111291767033935118878879128513763766912588156556964681401485188922730294927818077060804324218416373248014815099522470996401354706788930191265665431907875601407362892326248879993376303379123759149573143596140617285081472366785763073403879208371289254010368459502899090334947603337544053461072132699447020404177778736633003992895756298298289350922915206599604433485630256575197343193514051844229397981746147949948403245710068256976862079802539966207642516090359861802841290772231071726064616415934323360799568067050303653014147326805249366043951162720324435450211878533457630912210746320531543079534650509669225303530399164311752737942935949769445244470822425377294249290334076539485266762603855046681116358039179739033118242460392268935800701839927007391363704955276396074845584656780731882271839179256385328079518243238327526103963453771218006716534828105170460134972209900971414720253115297643994520534283209129371529539083135735229324007236762450027609020235771234754180348766122715474528822347400424400572943684673012770660305176774743061490698779585534885938947818114881041680307604321012877248543638651327376983989804622359770507099146063882173255289824269163568143310369747197574089103730606099746991905418229427083742206764215745644129276245165560495409984141475911934663825509483827487864911944622874068921882771456
  · have hl : 2672 ≤ Nat.log 10 (1035 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1134 : tooDense 1134 := by
  apply twentyElim 1134 281 1159 1848604296205455970868109281101304939495834924142543614891948970464467564928356720567400126836204776491336452900973245562565885960646448067765862089720279852399512851745022098089787755066870723027033735532142784592394717869979551472744692101620990225390411140697403533956794747480935692651918262285809896494092546867157572458357566951838597650696252693994845364372590363582677238517482917167465860718425589929582570792394309613185299467875354523877972599996585931627122544609800213185644870185537248409720391677916969480806688179508736974077279967027999193427174411669302570133913055889744831040628969324927419329069993467716815674672511350331299987737023218891339667268877807043660039149304216342033136851923212496524642015967973747415391416417967744226312056607344695599402568410493653699323127863347973362624006929618761541864286663244447459255981442613287886750422162430532666935302653388148819865904183892158579876418197631113666935761101105808798798509307058695221278708359534076548071037657950408854423288006251415234927039638072623795472150173152792113830473427532488646777494284273286770896213778806554646777069905375176897442476115177646700671481724030229665647722211572901508295360227793491515864471128257564013397276548309568276966117824281291847949933266199187659196525503680988225233500961958885242375832505675188288606090213592583309389710822612631182314574039180876651490673279461401526040989849677273827157435747877907174865593838996732363553788174345402698842314688392905612736383194613256771988081051349918297761001962950980833844309890864387233206080156123236962320128457365734494811813831759674277755030603614334104949534278909191147105056267790883901699127140683112536757006638482458139023799436638280572848129133900612535167740564451456080743975619195571123308493268947126681102065837753005744868790942961507496742601514430790737303889959589748071086701971959099460512682739498059558342796758534985979842324910197331766897057196833928180026921219223697937024249653376989730475905538128164081584777871505488789346568112248234825091239688894575774499099930774898896806842052552482488856949232005436036132747111781266250673140226278885374989559518816427084671842156515702310548187546976427319722758679107996892928929726329401866331206181103063024048946362763124291604727920934677729125769340135790531656582351287691064774372310670212432287508318367489994457538603175777192584921312342033348885797282365865220135777779826625923835811350557112044579351136344760318869892145366989899975699670491124142710308986654524814879341147612090176524850092790979931705738382595209854032398913037617980424362719060243501783660726096756736
  · have hl : 2973 ≤ Nat.log 10 (1134 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1143 : tooDense 1143 := by
  apply twentyElim 1143 283 1139 357848072416831344684656957356259367759469197152842516135402496833903388867546199639353430263845750089718155767897611737623326750794386065000108586133570317874990776726467642594942499711194004381723055034893152586652694739401430243848102733814083670313962274204414027006675343303835930139075568038310906341612042302141105813765583208571196980413379424679719174227339365489972369662599778840022943840769598867318049942367802674223552596668260366813352946082212233702273607975367796580611532268784571676667498210082622381871853758411748315794625944221758991110988135424283568769276242189744899580991746558554671316206423336377126862915113536357599835360740988213993928189648096180656582151986685188760109559069736562119922428466976553443529128816060062805253677818180667676274141715546792439578010139250597100343529758600770672403289820650725857773062047582385921697835473926616272520544013325936586854597464943555366458067998376471515556425720779814086109745984837367630901315242700717494784271838040617047348880641436720983793408555586742183777526073665060502292226054496782744193921721828086051418266071509485521354186643194716933958805442145009509285061578979112424163413557697218464205636731491443701790008930164614013717269954016239600904229508289185581584244703050073527785963158493625359625354648529142792676988582332072060381034710472271849853600401175000544343661938565685572010037820503686544320080739076918369752365448429025673841204501390657254892008430026312101817161330743223396254047267861052997440553729138474038638082054126405511481284434687423891959056209720813860045432735836312286988343567280555088193663244175164944896069134967642067420759436245601956254544241771224761615842841618255684137727228145810684239485651555698688175842610644062929908274774926727446434685127419173123843320107027369739778484211964128263882867455440381372405702770206049451250044761788703902010239314054282352918887293962084885025484651935058731345995816479545338934806344307896699830692762644096362528713863867679978576100158198895345205707093878862278627293530691989448643877604111941852980265941194513553308676362689513809259145896686360571827869152623928791118486699436105766560237125524964418275640090281996570799332054395822388207730171452229481625633617106343035404512558287972016152526365710762951764548747200547257161708361515507670731584833843763078366799709373211151033977460515190493821432810609136667774831506888775252252170078671234542056445643187343214485003944997238973395674486272669743175125178867102956525670816795971618830153509260978281247530752245502260043795095972823108663803165983623224305350896804343543752720429422907357779557667770820461902954496
  · have hl : 3000 ≤ Nat.log 10 (1143 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1242 : tooDense 1242 := by
  apply twentyElim 1242 307 879 3967664199772911606845535812644518544531192656672347906526475874788236461634261660663999697008854407806063158015396022128170230093064744617104286811806620497549470630643880390472160213792004610767814006730777164460427970131578531540066773568162728668360038086331715141916097250242914756911966737714896203756563746869431839575175121905796945645798868212859307466781524558745475749627451246852546102529291561733947022059101245518982323749558952264743984137875681537981472127487910225420814744557695059161044699632090704081290364503544540572749001715575958667620441082575963622288171316064719732019080553257596794635862126045633953514890805798878001047794114279885706850853805095774685285563384299843588279269030572340318901118128655332265528287343354445947784330823932450836466986879390150767759327275684715607588592050655931803346566283532353992464464686025298888455019986837023988145011404387802031152461393240682144876527034657146089106874153830969005728043161814905771837899993585122442325319457350906642169570404683265421771933609426934084680841849181493442163788046815424132308533828644564096658476294889038966658011029039257305800145367324417541641670712482748181118317388240096228085821177605746596765687608941942642522540805178781352179262056375853259286266043570719554994673455738570598545743237965866166075016247896136916015047733505075548248458601090501655195022170700350996802004828509593560175347640874529913705664106408131716948069437679430093710950600235291954070782384407207047331217935994481585611098063332259416993448214581283517290436012300015929603178461065802389824151519973343161138277534073376619377853252684795476882741573681866558426017772175223003388766812260023356204283103351051093513525277733788086395262741362862304798556730754603142794670469847282069840131892365026030992281517540123108173260090816397370719484242843622856134252316379575968937142851206289076032392040397540513471543081257191475434808257315768591937478453358712574000325503301134025391737697646903364651593409918788295548565684497874285514330855058742712877639813378447475117480802366254202221370893090178125688416864121926466070940696986931413382327793482473510038252697077899863725756918393564858711876390148044901029632449814715319390643924745687164086798005123358764507317720448379772850374708194065608431783769372890822684563934255847701504792013711597622963226148688020841829310922493062176731043449644855053885255488609443459006317343267700893098577387501735057066393323968045295703995344568543493572420113710296430390543537273786744133085137021018490679384816703549650210893402230834648919598173210113467507624270332880909705270104130795283220371896843107747029801199384452692725990285298632428053032745962311209125949092337265563458764036237784842121917952655600767872038723552663702086122307282847100101637173016148697330121917428393318400322818317160283797427008679264469411574927109260676278850817757513026591736191242882032226711924980893639039262916608
  · have hl : 3305 ≤ Nat.log 10 (1242 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1251 : tooDense 1251 := by
  apply twentyElim 1251 312 851 1735704789633463802676268248756084630887400926722481068917007986201053285186385987068204021235294620076368866114602620470278945113006831397368444530018325623913906127885344521655695062670278310347213872879602985264259373064215009464597423095486841803955347649725451629894457389412211396120620081337867559263052447647039760288227291564425322678765136466211864777938051914957976386061004297739728904880538888356864351444349946552502584711484606009555157347041380986914684209638813183113934028335845092556725895590696828956204265246487966713777734240498987168933618332399184035860910147924134458216108959338367089334104544625440009224578529431613589162885401680333467733067578746330044379991767448746192867474293925871385373370653831885688453287569386413811005574204458708541669842737574988639073423286609238532457024177590995293465544864876151578022476540550188608243071682744337911035217974875966368234400927542045639496298975497294505256576933359663922179566469252280816698301048647120629857827843873219882495966477552150730671351423978033358518763842721008120984577663327296882742848569114003038079932977027828073484461567906563628436238808751024635941788238847715929647409628146259770636204529072471721744968224334157823727973379423403051396992266446089959812178969708609557528144853815817281990999175940615794475062841695097928025293872214156400244825228120688889037505131251214377798558802442183258056638128357295688380928298327061823732748371150839208076990101116333285185838274644864014010695037370363726284310003569507868151506176337403405057062019407537901676132861873659815669092898813999843566761404255221826997808169441947882045053807573254054974118794672971616080423416893666126044706437884654852335016957856866977044966108450865986306648718099222656287300809159125591662037898336679030444272390140011007564375624807251776149365868233155801128995660355355651728381685490942151548178371101312866432312937992470089942230001204140942774328234789981327506061378655170027382342046367100534486500434458939533937924965584431249401604214833563733882585148853780106001052795234127273570868132791977045298734665067568612724092410598726643566021352427598135123212600014312052754810589417321963938852233669390541242538576708329294287699110239107790548494417600922649453085844516126850566969462762791477899355905693106800878435366688062688327364796453557818926672411624788980527758737907767682080231459797219405682396092913246566749099361232968588134967107622359452477081660386225268698797485385503543363179087050770131343188138712843593606477857305138835777896626347858492472949829633089707093377028653145335886199219800570852605963600882347881928808438886435344778844798293581664641874856464335713511757826321055497978603423659360207066490822367647612094179849368913696869480270227193749816875768367864711416956984344233749919788911908522226840639451202033196721928109313293155094664432404452502505788015264075486337392779648578547107068318141397402731812001677270783386642136669618176
  · have hl : 3333 ≤ Nat.log 10 (1251 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1350 : tooDense 1350 := by
  apply twentyElim 1350 336 567 1851816256591255581748849660954721338147239902639022775065606119237410068542027102423042342081206515117040795261321530302713903748194163002171298727823727390448002218230106423117677716174419541970262331023068771003762310814186217518029149030142127774379853893086461680049673358076389289137449304254870212882341483049041834911796546743181847264657955003384490744987176521992580634040332083784718172781567398019454531408383363598223372135096717353691443405956881028270557020682552617552796137337051064353806164515875442449119524158107376330137271698321359640156994341221138947647589761581916143517903695484375863717545501542115415932923350763555656386648323433005579103953140820559930545532492366506145671826885475995882085156458006444413086677748751842947157222890013360934661780632676575069682003231611684544179548549743025296692123300026048048246402271287274654791181964449323768679751224385432968997682005201671972590823430196812391148419351862357443503457245628024666717976443947167602044976948796435509517977590999208581577056418472742130214091430348625587882694715923288262517892520466504904075209636122377893090193156968490289518363564119356111158088062232861261850266887488773861643402185084138456958290780156317809905263781816944591445792703025654756279596527560094772185223114837789071340488695326330659759252746879553198745781644472417320129525769598861690997368035752972949688425488580741729528495811656610946876698323820742712106019534456419931023084599555520852519546007398529542015025743522215397118922367812059458784274428323400704429435552787058466363662518800497066481207595372457480068540408814444036184909470259790060019467099061724564774480964825963216607689678297517590546476573748961431944632376919817188197703739740248835940937494323793910018161627746877599952025140526736358762577992978718839509726561456339733759112198229939888368298377481741001381980862950908541061879024370018137731189600757884520251103074832055651748947516113429580804929960146234488454897427707487089016204366809465607159405824540652482664164737928630405440523492076380920765361726178699426472259085523293738010899900567381475438965727343102787332160025839084250057395777944115714118580988402667633277226691430031330772303014969682817800154470853729825607815990827738997342214315744244350783070107825749826267854711351335902982027590284273591867168340309654579736782178680867300749862133399199371427521594295746757153488304451345285897876317993683674832127267033829379844847106309085374855753442001060140902006805954376075960235060328461460518456670032279194026035648479727032119750663514118713000527110535967373928224415703914141044668609602074072859473161857334454855089090082686217344568669379157026831979275758800355516608300821190209530011663229110975201116492332378382366434196102167864245298138015284344328888979118454428521461395539890116626590028680041950418735549762391932497008256332521169525299407854299267936821474643212247056700473414892291170776003023585375647777350176178857494883110321649667177963568514002523973958680490998758852146678399790574158228576717983954336995989691142397193238414909176303670008306361825254418831315248764182915911112661890621876890854176588145670269905376355553862996604368759866279684470237714030372089489388913602591749468749700006844301312
  · have hl : 3641 ≤ Nat.log 10 (1350 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1359 : tooDense 1359 := by
  apply twentyElim 1359 337 539 34215721241788634110120424920692041588347270961715579661042394283175354861292252382214569809963285892182293081512292238153021333117291963385371916012082067101146440815713446610521250846811222739221972912927660851465164006254827942592298888781108393460384713317676483006902112441208177155965658622610170952360110591045929974560363115045368384707501890347049533469830376221548981019867680721845492046407357355099932056057842677508098688316318308205643382057202093121578272967140229013437671848422054871027046054069739051307044502378203572865329053262910755122480753717018656657741428984740881351834467454235137279380522671086551752863576462606730156615924021813795557213352829856197581921456817094761593828082498219115865243962485579523675091016225791350501732778038552385960113636713180697526762969532824285222185487379498117600030838916219614993664061650225249193702888397224459659323562688103396589790773837622235534137503300987460062989955563270368169086691874714433657661231943563049268779414067057662636884655713946749923073600892004552510155227201936522772165103754398564873202520961898120772406345535595184266717074775170758907443948522957186652477764519770740821186293001750672568295309110873183971359650528987972398056875999945567329298076764065618173736424924730914402940646079142234026341146002652922080391813808029782818313183010700305514030220442850769541693961985193297693808429660327213887264639714778012894444726632482107337973659139882415930583630441098208567804735191123765677613797798503399811258680245430653297862015802640753647412435054873923987510959384084872352793970897699942896900755887872184371697789138330655182016525441212304376744860047725046676300646315843261841299782682147214625824264287941242334518831987990146704510755450342028954696474872335066757587320788316306469319900235525686939759274998305411339882455161741512972287386498023550265178164184528229420684690038635317172872076537516809086736065656358398219937781528389697711271530366389629099580830908628012869307416220793936097556605601205411962028652557581308464925185632605004999454117762836890697731030004100421957494704179626753951005554037675075365402272848803437755634169094432947990975474456091428432523286685136924479242810196264223550432900065301785488162804546227925292809360229511953564847016676107220177500244781265349477064611644303380061762272800047449915074267583390373108359435896997678539041760428452650066684740057847912258244596581825023292276493256242849933141417947359365368080851053176235746422963086933239778608254903496063770475916004566510846187931936319332596019344626454799663788439109124849685376374021709839772642515359200193608402266177374617564045040390446597719230855298123598100067292895421170125706512147929761874260643769483902567473966208257748683654014452298949262139689400817205878204745136478397296243361277617402332189222454247207266875761773177981643058139158736865813914833587376786513026124684942559955229570659174772688525509045495086945269245119799683161779590472596558335337114713774562641829460835074105516121176606114955809174252671135046258810367558462898312554801671303489664900299451508407766116746128579481536248878800937613048678841244315766283837315648229950757187519527053363147737912409487190334931336069695616199663664705009874854604299359190361138027383101914611712
  · have hl : 3669 ≤ Nat.log 10 (1359 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1476 : tooDense 1476 := by
  apply twentyElim 1476 367 167 197452085029014196899491884579182906284212465697091214132913645261639428655606834060921707219350442659000646376236443798569616144835904736407157779341866655084268641915674322510639050822952487118925223921380653511250269149644033033956997072166213131584277029937743345077749599726898619431597704690753756951318427784994770087724959556766328415061831189725155322618943151299291294635517673527990109092123533290075271250574615004908108001710930061567698128380709892649046666096916633343874696429316690792734814736287729945423337607900264268568474748146129160421227894252668859096567966521914815154050360553200704063461262714942175915068957465633502082176972412510610594810114985018780320383211935630192564045406734032929484982864623457455388667179728361784785820708717175984543899172610034613532320352603472863938231882084526666880860501479392889358829972730823418790146170546758578438449847225102736160329791853510181250904306988719594367433182148403103043061277578081583624592004056122333838938980966585752457922805661768403555965253345832592409747629288043417126407222779653283370936398933252177223795904618866817478652586463922107331240826047999154951738240539200334193175395307545852758987961732500044477675512808745965764023802089698553556599254732046948337855044720379546094684344423283866407809145575406782366604555218288275944721313482902950507843871728576045594416316130575141226612772911898264453887919706210744199155100207848261236162219638043434859939069526326871445790605187916644979356722348499470645259901350378664859330051039111655612252810272355992881678671089968709474893511935625185199030719751200224948265550772311974156515615189096325942250046568473104640671863437501051579163164312626568063368307098610955406523595616339323004538246182630173579180447178605510680311111774138916392759311829241328682657197504848971059123343071114995035728797408507228702578125812372314985193508553765291845383310787349890663612748379227693282129301418230710271909233061846287104471053004722638962171851326785637550457161874209183697132752505875740818165814202457996149089460806924471392390548583899352267213782667711167793901611999906856374442412266367521295106538068691494382379096904245463425540591106632831572268754053867181535275690878931423012739146215981506612578034139604049678732138189664336379496212222004077887254973116757917807151972977652373645688498927452767709607755531928098317164708948137832924099094717642939092072194954251928229535613604335409839055743703383679441535115279349708272498104314774370784704588381266438078098375194004212916645792263438431733591035746942665323420040030344388319390426796460425854514379237709132737806501839869987003862123111586014168286133807195709632342638951765317550584853714672662405062900897505448551606420774164349515298455000720051634604730228444006125547594429168041413471948117914316264281751028485682050071552838852051131831559975933844736088371211075178471871827506916548487230483298155760585543438871100670469430716585436948105715349427243830110536449868690983246920480724347126788314116692926011577176497328815550815946630600366736938382113299704187848518132485534233871448433204078020693664408882079217134252137641576541866384442521860702626364528316343902956593552348656929565253825419765020328452572330540992101865142677870518109829654758706146339039643535882626330880958616721520598430270812852377282654919204624124797461915727376036869760548614314509630770098079181724075815465189681207986554802805687726924149435443092861036210259453489413683605677135302436004053452716332571953350208450311009914407431962408357479549242741599467555675528463905412677869817216561627867532836661854488097740686360576
  · have hl : 4038 ≤ Nat.log 10 (1476 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1494 : tooDense 1494 := by
  apply twentyElim 1494 370 103 35276407426596562010780361357064753992835764004146205217497009367724966903402315964938047314347140587777660129888097441994371145630834684872540361677045454945055152216074582924012257541265593578615588526221249115859763765155972292129028670658932642999695915962707792840020587772909888020237374418676777090400266165159737271463735399312739422437973592444539288057948024981316571164511909630368735453061087306233005325311457674511008652921932727942409993390858920197810581744446684877270613017504542135862752052598910046846728231379874749376848274187615342706231418361921080991563706069765037375533531786664322677196231969856335638432251980591884862541749117325013710808437565152661399906002562800676756684238524355905907761075733648834726512959534878924791677132931552746815048005554886586573691940625267845076863008166281195636440746336306837652852536354597954181772611293331715995322243798995125672499707159305939443118205019778956509471495667418251008296708858602951782155303811852434347483933387466957255918985555572006193941203166370680439825411117433407609789641787037885421184957039691556893223777051275622614554671408089046382206378091981520625459626949518589823186333193203082104424031009902836941653985349633417440522681861550726755775766635306564365823483140977074005846726002720580764530850295818923856148217099401366101249034164739934365804644198273577620128540520640459549583922676757757243304875263457811655013063041652729915182759828942558158373195507973547582304288256164300945093422679312970299554097503533970527528274320732591125127891926143741620321877407010980620712059211661059946853995889040686658885572436766801734838657069507710362883399886375611194866307696513396738208047530933405877501067537352462617788947465515290852543515132284285209914049989361967139575814540037575413075160041452563428504777240271194587683424697780904265635338667546818628382203046333802811128714258254701655495669622023220028747143291896910292096198253079940494779153844201601035719762863359195669014783517261359569631416530593487089868844007151859367958196931089235719021762306031750807088827336720186449100336697919056193146414282269729205634342163651259735876035043400749136803971659063106704894876906434206979010247474575854654445987838552056345770730113669358523827842738494719468645120794925995477451246901673359500333488608306560163518358576546513928503148390551415560671306523897349352567875156823146819165735649637862038849229613232852915420261350588474761629436953479559795332323806784054262788606474604792476939005906319890318611944665215219205471070376493610476795840251534047897410669982948743418230920018955466767924116841743315388548830134496137896777078833944242414625117388106287581966758627339498927008756837929841227340555798403760771315390205938997659949416405525467525437410160299128541504932119560886759337396105649366548822201199214035369931894785284030200027745181931216025918744118405536838878697191195706359238278178135518452334441571908397375031316965848998808379524507273073616308769934674557618997767187755163326331016971073072059126217391456699059336384101078183372749879499852365324500295494237688258157108107026261440645567923549548865482675593485630001985336406761233437662371703631273879316563070844615455010675017455542546634182656857722280228926442866245100350973197412861466681159907381811715783195899591455380371628771924702022127751820147668774547816606212559690637670526286118619124143020907231491892935971660467131651405385333838760721317670743235174125407506945396036488596203248961143200839924291154502251979807096159239974917813858551179294377525605047189651889447821983421429395463091025986609511955552266228499909015592691520087421178872930030053965605428370724698630513491968
  · have hl : 4095 ≤ Nat.log 10 (1494 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_315 : tooDense 315 := by
  apply twentyElim 315 77 1715 1098082607058330872909105167741191876334982912919927418506369521535238679971516154534275328625539815624436335414697045791259861094242417614613892925902175996147092168012875684469326728642662393690402624410540716803389898145888022019408385663648838418936496017017038881068310664728933996209163788066744007608653460764431815443911853003047536163689987299727870517386069811796781827063680844020763138846709522409622646819559056337358394566219120601981825841605778201687553806473370328498976518557501751296
  · have hl : 651 ≤ Nat.log 10 (315 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_360 : tooDense 360 := by
  apply twentyElim 360 88 1799 3333882148676080526282167924174567955502776611939810149226538853063756965116852800834297283131624501731030389842906711231760508617485257890820108473887600691511543117107298326670295438939962545744859704225843479655114638331263509793477902755499167834861927116739342329936020314039946365987370560974945401156667828473353739930140512389814990473561693589519799970314487438812763767133633115848060848712534635595058949925360735930536068670221348721221601750779649471788088596004160810933164776915357093778581087651907216647499513635870713299335528581154477391155541057750998040231107618072483207390953472
  · have hl : 765 ≤ Nat.log 10 (360 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_432 : tooDense 432 := by
  apply twentyElim 432 106 1887 5912729074573036671591619639870110130237919091165272141176504911288888528958387863998602599856590352764723014336371205130360336591500374478400661364047038277284210748629552001555395535760288027888141811110539505512449967790687625568367685500430701171542950863275068921526862027133755772107264390846655755267388660819537000449172854040756499189879905336688963842418893888145991723565238914733195894256083825546471695106426494797136628483748918994159471243732063414011494803940519000153617944383754931135950506901129149445216374482976459998786415955265442049638287028219177527297210200981249823579301183182554280470812032969710825369296088631032509532368725403733249102547478684596277975154571353408335207228858834518623680995761516359307860595321024716911761323720704
  · have hl : 952 ≤ Nat.log 10 (432 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_468 : tooDense 468 := by
  apply twentyElim 468 114 1911 1665177786231903378072888681002283284934291249040757602019021940649767892387117996571721953503953914549658817638465194463371346063208219616890600700703118460033499240037028375504924116864125717140300828085005779908695987644330181929969131531241618040527278691657619682465334591703471698021814174921474920434912839492855185965974756427738914753248701828634085859543626045055706068662241379677466535536877525035670132660355311043008953233342855921112873707962770296155123926705914256450551336228838585133317372063797821898748174606684060728718779801072884848757654860807821425103306983544413341590353854007056292060522189957200209279160193208336270279975853366512304659187243815040810265911720985129543851718720838138506614597738970796091076551839957940410367126690962614088271212928042435969005131977904970795827381277430870710923936384335896054299885568
  · have hl : 1048 ≤ Nat.log 10 (468 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_495 : tooDense 495 := by
  apply twentyElim 495 121 1923 76568129048414765054520834018526406353417313681739832901165605352059705699872553914919939101311218482786008943345763420263851503302132842225214462076997878823821168399249452966894006193186844566999957090596926577055111095129459913272078256784485213344257723127193369008354432624660533257287277459529385184447124269260095316721599838424520040985528118926115052883823627745953341089918492713002616681499543230177360627980661434807367745019014119642931682606354134271670412679566183788107557082653101550363053832888180505167864034965888357922248206606497444491628213334496111998028651792370621104493314072824015231937908398933757029702439146132592386174518389755889699754797349922184359537806418172387929336111428576697481568966805756886639358507595392274756599847394761542277821741447214073399273302267964540202296527013976615923597143524955023195401529922346291113685398814105869153104172227390798526059735960397021184
  · have hl : 1120 ≤ Nat.log 10 (495 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_549 : tooDense 549 := by
  apply twentyElim 549 134 1939 2234786447530185594714630127730801781750611331763882248481754373225112470258183744978511838893400476808435800703836792209239950969112086984736978643208672897670930286574759392399497848633235677350988261825364637624014678121458701482619552210515132160791694274076911408717941862771361010983805230312231277627973272643282181907245238253556454020733643874820445935722720958395715735522966290058909097405895700757785218263678104203625272738581516339716118024443219090659757628844134545679700274267454018714555863844555301477169761317142446436549384257442916944284118702801040338298495494525219723873862265898641208402564619979915176603296461540470910130373680814821507938355159486838245018650963568786967865996888200975280857716483927984175553814814250156623082139765425217816864395596902977902727678416930283273827847837727945072557367531119978244914696745489374444648355129713272014733053595158392144900538548011942423160503081874067085089098540233547834076693325687986370124059275664564945497850513649027613159096203988819846891609332088055778211004416
  · have hl : 1267 ≤ Nat.log 10 (549 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_558 : tooDense 558 := by
  apply twentyElim 558 137 1935 21969059019456888439935965311713626900222855931753786056035119688375028717871067653866643955445541746160367494661205809510922735196279634838444239037010893245292917129952007222838527025619702879161823316945598512136127978051106773246129472105349238889320681844153528613452710500550790639635808897389797451884288820160243718331332186166315535617953352263989383466094342399219614908865711924878221541698478914708654692098812395913488061614854630774466762697036354289411988246676902134645037588564918546612203016471730855342496797861519310213784720570877861657446227578168476152338501657347596574868230509862356141085504468449587745769353898695968617833363905348301755410156216790450791079459196145069052969701088652014301836883721427244062226137773020222902944468750524603089456389771816229337450616311706181967375129159910912809172411215567721445291936896124864158148190924650844078851472710532968677226474640003235103278480544133823634912541829886793852575826542246078406362596402326722885866231395149586566136305072318470455464381652636169279553489253532593330540670615552
  · have hl : 1292 ≤ Nat.log 10 (558 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_702 : tooDense 702 := by
  apply twentyElim 702 174 1879 1649477584630670392408191174067819623102125401803091337849240488241654256466018634732534935945821319413075285518296972122162344138890013787184497508190927229432222015955322437137614163593192467623825553545213845149846367279148795233403668913931937754296210660853514008402651711852385880550022368024952812449642542808028297817851018029325241038777604210784347818567662429034428065018121981375578919881249630499237713484739788984920582901492676266387484503087345599655318014058647855495005238042503911755758334984448227366968283412819168311637499325808508163782967180508155219328175746472707329093846798083656707778870642345660684917807146591538415535808083784166354567094311286882610778547166614356135192962749386435199960767494200956616650411311374463607328580253060092301454547478237148063192059713159616622974675533644548546486543343183905738652284394398548168686068329221086278191911119161602810719837531980079307474702150063903891796006283930986627158650423206944063545758728404656155440876837287329817340175555457058628920279631270021470278416263818349647598731894418981105015779069979556240682672808860690926417004229266319998335272794703388791285550345978251089280572473778512196454269888015604381178345821617903561740618427137443911694665950134647875914374030358232046243596586263817098706982661466838728323111516629378282777437493946107513515658784411171279028967373269997213649861880499239825751893235353048877722211409222709542912
  · have hl : 1695 ≤ Nat.log 10 (702 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_747 : tooDense 747 := by
  apply twentyElim 747 184 1843 7140021157337973150553895294773622679994722494195697515847274306830258806385370617282852446878037223584557168222175122126902905673521068071597560582381375942330989369933504624580747439770232873677861552802553955535077892842742738378209950382857068322784413344501396799345424291648074118468536770973049605704429065306204266545880884780914149797726266784387129883245959721511684550779366302081425224124808158817693153345559987070710033443415995761793284868066311708639937936061205814945297016330985699714222261474244035746110693224187096989560421656411492471586320058334262462546909934149053713325789585406950831580356229485292473206709472868676987798777921863457989643296923367120186722984088107730065825460983887751307020761747964657845116126100516265705648439532018785961989859565283794933101500849491197369821970412024731881335190055261123113959935642719776516196537723045848152441599511230660111817192288221401297481790658206380220816129080963056163756157260108762609168381921480447774556074672304652194759491220427764146443242625231948959283970736017839874702335168218148430661880500078259103748727298431919838587158457153896066228139295987518080470729310483366162822345540643427964089631514918771066110558640114415890771420720490714028490260484513697845069588923150523823840580886082014345313838244561857895416335282821754328709090419571475090442142583531730912683170604020044679742445303360880672453198397819211178010571656392828759795762648211129671769404369891267365652552639731751511342962788666863878785400649547289371605857103349213230452816260104192
  · have hl : 1823 ≤ Nat.log 10 (747 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_792 : tooDense 792 := by
  apply twentyElim 792 196 1799 3984135583033110397195115714626628878733800233991230416705921911984591790640031063073877664132706459140810583985266732002224573491249023651961110738710826327117190967693359117290607942986709052024359966933487388444098880916610689883376518360896938314053031084623543107524394211542072604041289536368698243187386799246099354806070723119585776970670561821519169909919812613585524300578717150144867926699492714549696522414614816557156134236205330905465873195426301998274495152917395035554890097615179802152579599586557809479508095574531247859793735637423666716070408520696994422900456485554596174560903496489597506974863120774460042900408003069322565088423219484753076011156661973508282376423100914119868834804993730315835364243711756547434445259850875644476769093691825777357965542737467664825960856012967478409898402377049433162282332211150138496945831027337854829855269737136323540144961672165646683709495207766880664110452046186230409324327479910803812011881717171579958935856901007239723744505427968333375012976518090268299504743127977518314007882143436076451710174374121762408273063227719968905968880412476778498947380143472248697790789396456289797853155774042966082775910736698316834591506466279614488040246965498019178724492463776929748234639660913130568966739053989001001932004323794846300231177505539032771344438437399251266430120657820396868154806599694113522897827596076158680907355062410209800140512248689447121216078007813337465904430531369854036958951799933730186058230454916903341961513391456597321296370356412693792505535668716152874244800373420397475962441328029337310549913194635293333316256680932895734938432961334193582638947883428899844256886679324538697829842944
  · have hl : 1953 ≤ Nat.log 10 (792 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_864 : tooDense 864 := by
  apply twentyElim 864 213 1703 616869568106383810482976012869021006678908048424347234246384936292933566805515718527052657162403719920317631365079366207990446935492840230711634997733267085711605788294858148946268505630565518757696622607598135665479390228263306788059198239815811827314451868406145901476698099260123900511488246201142987870219567103411276835982966809232202099249111791687114230736041176317852598746547934762530199309004859627685288749505152821472245917661992291086296367219299458417836493394330965981625228773768664416947875974516388601777845545636963222428695486450062322733556331849950599141880209140916071965139349031129075283236237950544674334406623932064609024370609584362925299365006537300505445115914771339818861462430080114071153165857661079455097173196227531328885584416144407157350353685994527192936117017596076432819062564510392931850567467264182169352900375691604200993798139306663570601247810075728391182536885021413342848678552150454129680487168671622252694883229815847315654339664072055117065170116462786479713790101460334484606097106436067003415247700345587546680239128615240066876471546795955517687327816504418993443915636530872846663762693304156857295413284904587234140170675000586003613466992687710955762497500487294680600403073630948464253039671373955643817787252904006227600889244177644575211716259020189034736095096103665170711080460063108146792258496448374874615545283324007096640251759966529720727037765258271382867067847268805741941809310124806599988808420399022420134485746956880322245840435478576578758259706707876589126352536348155845027974648176706438071039977995018806341633745317449436668691624618797591580713593075080693229132600177802032467881521213978086622973441065812794996233867981133516687010007109562057060216880552036476144377149004756471686111973984840351408619637725562546101705708932087754781684841506550766676014976688670849626971029465976455349403648
  · have hl : 2163 ≤ Nat.log 10 (864 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_918 : tooDense 918 := by
  apply twentyElim 918 227 1607 149900453775620092549948901180777215049679962012291713325918426926919528501872908543993136881359995222365501717649705216273738978376776846001143238234516269922117723800590551099645853081299105910048417187550138216213851149163449339954768512783429548165592592330491223461473947016031687652397621246561977236219470982508542518185336423468292556249912406769998926936597194277241504128713499573831686038007869784767358713913297156211697759818617381147692178407693900002751280234967204690867498642406970680374236609873452799024982298959047515316686628634945198523863537025361788439157458601025863134658286664493933339091698489502560871284485768810353387533604288537814138096569851730602579709158948666119482591263169213210081939354051109742409481286867436243396868258744228142315436067656945346885595088148506467741861664855747396267498540920311562105788647307388104332114263843711466748849216647426411864588735873205755029706333452311403074202277085197581284596104078907535528112414016687347616911181188113230522104561284647625845277088625975495420675935492658334143721856488325423335048620603355481151527498386449760292810956957133322135171083374967365278519357507942984657109950582869918825045087110329350207513681277256514932180755580172050832789332542492083657870954567814455696154592571098367093227020237814515378812037268405152091896700439513867840132301527158216714409574404977222407860767505984688492673768760405185393085822754706314640523680263149840125186764346822723323352579037176340775624177692477623697531197082941983687742011101682060440180096522570663629451776909748348897941375987908175215035206213594423770049355907482877342129380222863188404010408649061021176438607363407293000785702530838843102572303305555309641633244974050331818533838760312842920757733258009238089864589490272167508839723688445431462657788481930943978142373081046843388765684544002495213997951442239514031440649078632378440313184143963155426326476105417014879176267176157183866750539464041958930860896176034691753126259310218613308546101542912
  · have hl : 2323 ≤ Nat.log 10 (918 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_927 : tooDense 927 := by
  apply twentyElim 927 230 1595 145758187424688489198585793633185773728200176558703773835878624056977917913415310088103673862158025249836662947047845297401891765488626404252801340059218820439885619662608750063359617441024515903228922042353473801702668001127768906226693897671942645026073718975408537150736788071339825652455348355958966716957046306972757036908389084981003570999525230787395964448818458222992807853604737159941873756884127858135488686106799793320662689618878139019339140241906853472691127511505909569200753646435759313609001543659901633827345769003929766707037940694938513970684813395741368276695959511298956816998858315770087736345505169991348394849539165031335307847234083110439513487003362105428382201946054162347760680319356225581260889514170720393940994114508577837335923332777520933550008683562081525093221101359106355344165016448477978997183097167653637830109663187079653756776931320768165277721953015431156649067447399775627221537682927410117367393445185225050948418196726366445999429725107398591088079636274554578153779082234697657777515978240951903289283336262537115923735471475195586049332554816997645749474696211140905672726957663735614201002884065919140046917586583379341472563961795933418912930222320372107276128501327598191775577131636116862310846822963396334133124841167225463074017540756535964467144427915299274306972473204900758920022897196831888291948676931888552786169569255908157928112872813922903277931275587226415422526375254778769088260292417877022579230299633003586133337664921644185290034391944488104475383242880723547939214952109958279109082827676258463671324038330425936467042945104082358911515645705852025579471024394616996548183547179132038241981324141752160619735625005865154662041743213165503197760497462616073280498411968236198086118410019525996243980776660026989813035909087088418478600114748155138955267365648130313039857554578321948000356863027563681172533252620129691400677020704483641840168060806168484889111063401989419593934247906924402004899288274591173016640375552767454885395609298405796484220412530734031915974496776972402688
  · have hl : 2349 ≤ Nat.log 10 (927 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1017 : tooDense 1017 := by
  apply twentyElim 1017 252 1427 41972600492331451468030816783647675501667296143506270503816462347190032900654046378267742069406837307099491363483600003134273071881244292015173584919737589104191990447195711160697764291801677074916882937761730333962109913478888471252074848681641846539513507514758703786426267226184282105426579024322225163228756219267576024486050950175100577362632930869860908246220901477885416271334037353577439753698233111330951217887735692794502866844581614998744570140608505417476438692046381156281149695838018142734127790497644527007784980139318562026394669658193158185822738354820849609841710971395941053486956846883206965516246191579403727942518594102716454804230365615243183520231969186708501055485540164560035366418335327866947764149951039888406463411666642751445932849892909464814351119348476991185136387138025663241718611412618199018577139134385093916805307892307622657831861053487697000546217395921957470995815729915096454045402463834354832689045824741776357130153824370534014702981689081497860624966528119494095750563233897410306645220384900570301739303756454450378173235429385988456852846530254111391568334601987137440712708291640446067893277351853363952830451178353158669746530019091094115834555492879814435727931292633819975768409854189719990084078526634092791831201260044600219858080181101432263677897033586656678067989620691045782152215889235781258779931146697472047296165341782413795802128990844981480561407007364376884978491291380233210074059000321559294209725387206764899671137491283220524499855290371483205975214973277961641774721473787808878846315270144672488877263393439763537061706766663996612556097918523509577848660222958109060857481384056179432660665918962316348240588007409045096891085597090436782162973904556245804848957492440856234942409428806540220041519541263716643636336845834973068397443200558013457948078744692316806464902252480612229022549486765393823541769668594594770922897267401929976136387715868097975738074761015143769127900373252454356082507950902292355669057570693016819646883203330228849349223447679614377676779226813194757943778743997152708785540078204671681366047057037522917271212776887062895071929185405161662455155033913588487067586230445411162685444210377825409641408234237476838652622254583794535473546375693426525097160316218568931256304799142128856663683070508455165952
  · have hl : 2618 ≤ Nat.log 10 (1017 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1053 : tooDense 1053 := by
  apply twentyElim 1053 261 1347 889599520101895422252137818105825669220669941741746932410894692506499844058226997785222199499746766791896610809350297173722618103314543256876951656876923456163622972263044379417114140934506297801739984674615041630718522840312549336665173742281765867924746844535690856543023562782768939865011495234785639602882949158140736384359280932630178854201505553189198619722793265953909936858314150662087926096924653280303649157197383679859734614324475018148745958258287047474190612965238272119272686132021396397717621630783377957825372796108898632608606819095390679502322343916566497152551177574159465743702352880395951570442102900189069921723864001019413138894357159178059261770800317068902425626152265228392716760916417323155887212203394959102240180203402414118313874390782162964317753427943723574505027709234129901758666881524033972070454521827529618099011431964922549372363534956994567705209593739677061096307916433738030182768317595753808450114839737722261929141164369792213706351090669283844487494817066872869255854893120183660090989922850871042680611899634923569036288784648800462196193254557651973756743211060681752203059402830846453922811371456441899919154451028897149088811309038786579140338084914918652946345318551224429121781494056001932753054661399047530376179666140164798770082584598013871287750450239251213589109024560483153566998177226649162519439439534335638342562707127634436732594449731349079178059797533425828806990626730119364353107531338073206993469445941961703566107458621584570404912037944588628664815606402170057660728970372645078001569604084242247965312082203270926330048583606322710820910732153419748999239314481382066753459372934827986529001579875006764159336894017456730835678342585618192138062754565592942530678297112077592726802495636079998192379312759706705991289367914735740408811910957340853099708705545537948723524037917377360419770357679771419474494285163007128882068077904858405525311236362389310904669359226914536952278513988901342788742093032393142911722927182379962293698600915989871400762751471432264532653225083327002290640717296377009444384167073145122380374363060986846482821996275860288458162852466526605527559423400953108525609572387546005921645201018242344452071062025239030388186963509590514905099384543410355125815241959909495437845965364824117599268129496092081968310806959917258420031509474494986723307346264274441689442534295582921640462924134765379417359451676475392
  · have hl : 2727 ≤ Nat.log 10 (1053 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1116 : tooDense 1116 := by
  apply twentyElim 1116 276 1207 43679482910455619327164604283021368098265884517680964458215005094228211015699205981164030179765270186366143399315577907526505330543677587300677505811845848531632015122769234192173640101322273557008575983679899191884598512171580787861368531703183173402453179042408527469349018566979669055865091929193020319055686909944001279695450656516596809985351558586149805401733482351887523580058128752111764002873125375139682556001461020298133643546865708332703528894998639112484895854265850440316789998113263815604596151150498269616402763804479219881625958408432584276865367908945981515924141806665490405480578537834668905388992702171434157872919370591628126822066373016339057275816281003641595757520160980638113321827411412376406061276443897708762525159420479393761170943122156104727914941546302176325585948131935412989599199222010222680747075653684928031674540256291892012293355722997172878156872923113660912814942409496411713095604300706767638742290670915816597423233999598590138155332330858084409015868221089069599078696462084245487328395484520498250484412721891334733930594994564737148929962308123887095932517535166025112173316751624743754604201032900046419983105105248944080731450420100415149336016762503181623357001149164660082617037178209047773245306579683583643625844437241181493449844611116076783703646144864162463264642193840426624458031954024005616086903603172780728410458704250673064984010569123524314009570253537160614678199917498901145845027120209810245279855983100791867643603417719261952266521287870340077092470977783432609693471156579378102203912363683643837999845778349681810897241858922307342074870806067519754272402789134365636990382276911902554530535680557158661429304416883836043491059098770780730808317733255510698617505925888876030658765942320179660130319563001920901919434479514113279035731730679328877172875251842555996789819057330903995081032146000515996580521905030845479178150603881362180978092908965186375282888469455455120558550791055574583005462674216493370414143991334767021755973823535181210371637187550520455000003773932914522254759545669495519158512146244324881342901417032435312342106598737693298891640815395136936905396058939819501275330261971823025765063801229459206225018656972487411801657954075462281208633354656865971947787984719127175109930735648593411934757659636701412227770746331899778770130184148227594952460378233563850139527691681904267231047775091752742157943174316522389878198760621908309701575397096575550540936014467141570750718680158131098707180889015431478520331941850440471476870009608809331131442092655299858647469771156686980362509252388978688
  · have hl : 2918 ≤ Nat.log 10 (1116 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1170 : tooDense 1170 := by
  apply twentyElim 1170 290 1071 3697636241227999510468758585165644348525791315625341017560297958553695495264568992770618825915257332346626948234436026761753089836913082632362718759346116520625379627451379574083867004660192626369342634565303230221813460628828814382944555400504951590933615579157976160295853787404143339014537488864639659300982447010775276248916991216646718975899171679958459332664122324420277062588313329417940558499077905034324012452317026523669583495506407676637323136082007107464673804906618825482075316247810294016326119425620028902744928402900051266656234516956914136374824175141984302181956078079151493970873320285650177799464012990599088950157726820865358235984813821026539961287926086053590852152380072787322782417003361737330132141923873953519979347085133559625812478217687514790551185744138867297175171690796497884822766615352099251460748915054479530831952819105716369445853289781808145402766006836446045637114780152729266571507661415890002096266792253100604636904587567963229892276659570296405116903561644787050140467916410927878281795799724232041290300275473379761666738552637816553317933233557642271159473507787934333092518571752545580864391891286618085433057174023644042306476356450607080866595640380666584823734256027651782186929538435710364206083532468530732453231715556095350746318533071481847219557466580057814226309485289400467942192905198242890156799967723299676314248191774196645835192664887743735166448515992424970881617920984226379008913706941358483435325802616700711087197028224208938722304989835106861403933608338462011511313287509229257409777040838938749623149448582318213542556090037008540434994349144632343092278893371554367430235738970479638832340755893738641548152443555223614894124625777824753602965399722506743506559129489501538124197726508767477580822383445643768778564002596606657148466547110339670312207077021134214366130107661757423634668896621562520209181771614140901740025387093897418712987473351924675828277417204204163879084534774437276677018368557224573281342496366028163152510202215070268407633462466164561391540755747893780920293777935006298880389130154162727941767310818392562128605753618368620298588322105762647946669041705528046281817118448746783249926794389347135560284752704209967988787801643362507782250434577664196860307262349222600038822073953136063784562333740941495215017611297707786567143387807771566806049433016432610615005338510741908254455330001475353966076415288271017916868927825386364915438282188264158623491199357476124861932842469248618966785648190689635982962480780143526972915445340475133850242873753253378950130857267745437239231253813750555120244806335224412451861721911546195032599542223599290318938188414526307825297833317798328227187814053383715141653258614204234865291762644319612265709281738752
  · have hl : 3083 ≤ Nat.log 10 (1170 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1206 : tooDense 1206 := by
  apply twentyElim 1206 299 975 22384086882475294385649902919572081305414254729682074929976749303664931787531873309479819560518672438542017133256078965805879846415085257091674091433392850132487917437044104743207866455398897379688936771856146935666482083178449980786984951716016303185004698258532822077062814239885103190623988009155662798779063277645783605520667167058008005925263582766387695615996635151613545346670956540872493803656237809525578644358859297350060426456511539248336376119554986208921955577014801441606290520124485161235139384847214791395138168698587846044693690265385514895710399220323345311547218504741462127219872906787944651119437283074135377146504849821592277480153481006317457124277171223259486651080129372364962003151993273801259907512667690363976780967303523808408212336408943075651121080678334799411793720925092719691698650845023790934536776552996040092419622799709601248414207193910240989432242894240466615521297008651730911183055510835788448107542347767398780291590056180468952167278247277788090403325422327565355100894822074878037147808606432985251032795061984140508981025952620516116048389905393804363275900579799181713847736259518492137616070881438050009735706861377205504772256009158487149760639645939167023363554900761387057626764607186950671691487667642730494861429238333223327882607359589451802523131277457316328583787642903371474426212977025125625707525225064036570485944598769524301133650056603295076965631690196495917358116717940503882600085126112733736375520279127880819127630641960456705517525494359452208565256640347738366604437529350512359314939384316850934214500287418655325106060647696862341199149362825907185365301613176571095142407623282548386085181727514646868528717047597120078714915131951978478789336674962876554485142519666479748824346235950592140876715613751474369932210171797712722607685129172088539446805749716074205593160526538557215105067389092100009416285383491123144678048127952014216670099422806094063872736654386651815883607351682084479106614680247454517884953869968275370502866232872896282123567284628605466289605310459326562542282543981620780217728254801285904224918119311537529055821398651155776396463876663019959568303176916667196280891101222800213522076694552935629250119716002372547534832633338693152969157967661554676772530537661871243038947377201402232755080948703627631478885255590955929378651645753555533125957243728724674812084855265632641615763694985641327760469131751787729720654873872811212623481707639872106415097025277297562212079317221968824105422600840417513853630103358704972671950948047248444596349480484769751214225901746049265114619088719381387129712701985800537948579851992353538055622796625726006828178800414112807137355812053861492307385816720477163861856088902300276936713558771026275771038779545259387949403613182769329381117603260268987378285469376222413071091414902801668155852406611200483589217058816
  · have hl : 3194 ≤ Nat.log 10 (1206 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1269 : tooDense 1269 := by
  apply twentyElim 1269 315 803 8063311573088215740601355995851124191518651161694410649256482213671326023824478721810308279883775935302419666356260737976297345636216640025714869970941605064967554728686138802409031045167241878433245875193160558930074658835404328971649873860101446337365943108117245340361961325657324214303501313366542449838867922723194654223467829110502314550157100305924318484005562044331449292724203816985004908596948925839983075645081425881559740503020148836823011095683221801846543846165921781339386547603990809750288268817763191831770419078746242123240957348681563292402345338936746757070800025283084227486084755242310549475060518822138413672665254213993826958287599610634973515661413978553595792752451474159069813920876475732676654844362392919083253092285160698427800379088132567649482490692104865057257460277247321574944583737857507637018027710422774159858843766154653957218161552492494815780257033454516553422670967454533951952392961810151405626565162127081236934867265806097160349505760940899951341024301280748312132067442233454774362468166050939560834520517027017053263877161527052884019719972331192076336240222870987591802697281486952140553294649457591260816804282764887636325785562052979813870401592104872051750214139624715968451361889390879127162695943059156166844991592033402407903716470804286519338745316632048934063836824755123480723345743479744096821439016141821993376667981897966558883935271742001815009675968858391282640823715942243646685366554924825970112623142440267055226759903989505098181436163190961354750610650660929701151951263207382744993021830653851571744659149316583063734086661644705617651304331801430856791169097207642381842033864115912500179990480730517450902306668112712953769831611858929079961399959476655515608155980669223715576923257647550597202975161954412597369179020476409833056953162082746904524379690845335848581209378853336719473652540988204014726193419117128857509269031565483792969293215423319743100743826838187961699534295990343821134215999554881759724994568288655259857905374789658178345264978347289734544604989820546699103253091879595581600896631495156606893001062695761173499784546084195392515103802672753539454683494486568343772915873450845102588556057683870121936904758336517532244987702944303375696436365418358898553740962448441484317464340113347330075708104159521586513077297021385917607867442486503501488126853910055646910618368968888439625844419847188253238455687253059417263461338792632420679696120037007847499566344722629230029661336921776951186126249665084475334377745542450822633477818303218260940168740391274066467640486501545923772469280242830295955296740569765256676896497184563471956511409422411753765266608338725537241464802302651582278870595392746224150437591816827621835740615494451437006098387001623560434253438900308541969019711848526352508311053980190393192412483910738202412122143069588771071147203375931236283154204974291584102264219409665082135941556933467227660034722959563277887904426909744675325102319018439498533317732737167800331638747092430171211251906565991511891947815230767104
  · have hl : 3389 ≤ Nat.log 10 (1269 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1341 : tooDense 1341 := by
  apply twentyElim 1341 333 595 1520268366033665223182757423804470786689049363623324585406939940470084370366507780604843482218050511533948687686071992467618183914542053040308273473541845322733230546941498579185509293430362139447469303475066643939971622020508189541722504668521788480140239684331652155686001404462994332820177284229234328903114069500702003425030992868745072023072657297600764263150300205886808657660307339607794376377063019287798608044580719195208238621758188368586574303864198101558642208188853448627701880881763328000269058251655692051439396187376474799855240825202095182307532014161753048764612256067161252357288186323056761925838759691853852081638936086404032820102223803777434862942157160588893773579199117385970497623407531825075389545055537836969781465064088006764913551424992784235173843589767064861538231387575285280507678373596424462715191956291924674230106866161288841818302277840528012785625786020864515746237512426614265190263462579408627404873055949550510073603232145472861937104241255028954274627615605184745697937437967873557286133467912719148766060249419778740632110313048748605352465015046089156020392082586777312362491340238259376810890010333573691477459033105029240791954846931770275663444838806280068703478674854036633938934100244484355265392660540036229339745979865200923904863930859811586033743094519340105989963823450958576364742769436135148531607558301078546981709859033935191501196305948520446498781993212482860070964586849118530310045932394059769297798226263161872985192116117206020511652825720688566536105383340420866355298882212850013954130069637466289988016317770455137938584370174409152352363604282253958001288110720177899052059218064389215398190409890680902727048671130852366724640058911968622919408851821169213544795173310365166404344082896558051977277241590198011237386435910848404727038854928154267100859170803399481399559765380537984985116370213304709719476256902447747138873500294687253924943273171614968719561380271756063235947784087300314266869873703830674238882625298765885953614267200128516497255055491638383688075428361344999098462623521311962392984610672948544816739893533603754951732077589371976653216478462398743730557766778182224424642077744314735676122905745988209494927774372333551273715495739581378240143522802318886777140373868611580185574764699713931343932770327164363850337981670551966656598292657430301808654811202362601629561158571138127940409923839226942889280333666347125733162965538976902804173760638864505117701997549897875723643842160544284379179067362662759118368788510599609203567806880093756002780971528730518807143064931300596501946085304360229526262771110621534068012176567910519577460601549499726586449408111869591071092687238203610809803594418396611891269677164810842778252416410462350316788711922646542002850938658815442698990908319163340449649731053737339800817610365954434454598563966086739853109702188556514742181434523023062640104231974585263074550737078377659006906587351084763704487698045665830952572624375373598012759835073563698544514023565804848078351505454243330790838055484172968963122365417918644223947282658768472525666300595711066670948471500345160948093947818555169950598098987224181734395246836917628296860697850552139538441244111973262617254763350367593585263658278562952896900066971746304
  · have hl : 3613 ≤ Nat.log 10 (1341 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1368 : tooDense 1368 := by
  apply twentyElim 1368 339 511 22367014553979686689852767566444645285095314743760581586512098483842310352296927109638280686526010714161775512628711234870146363215138738822333173199347985525569750705806225878899315757816340834408223800359554709589984127608183055926634711976366710596364709701158578382764214505640913331451346125535354603955569881685539446305479320052939422068057614785038609173093459605765346940611575708861985275879949586554015792057177549225529939260241675741983164184648953803948824994417923048525389621623327024662947567630143991873552541279049360665937170777121881618444538994165672903447927454242448261788995888405107156223945086681430457517948071051511656524114358557948834932406477965898837527763073422039641645376486723841928174361303800480756415318910962933043074736325134600801988121817116594921511322560458293182184224999430082621988497816946782386562576325472640902657465465008789072788041076516517864609162921907403066874827866781756667307537994806091087667583291238667550656365504671180200466900040729343296818482638875315837549011691891414158298792973751413511603000746393723314533437614388470096529091445038034282509493397319262767609171742295800853314869007484971039049507430049502578833980498339860507720780930272141724567390441750424192397051616335382472517351740630335302578105314773050985766411861926118462587297463065162905751804587208087928408704196213437292676168559401424942690209379202572609594849143041409578191901898419443659396705110312040279376992050981453259822363822072078591955205362350040868524595304562087744844309795626733585672307003070345754084160572727536947039431461749571214989014303537109868857462686353686523511748288244366093941364952600483960056197204752306308814995665005644362789454080472161229421681202188287201042987589475462485614241356261282415679167401099582825060875357157308249799584805481948067159776701104205140604779113122029495066583010848547462350642802459903515305120482898715129032554560757011709670340805428331590841199161481854617573993322006214210557114175996857031758744304054623296958086238488860139252639120841438430766688729782495919199805976533874635045637364996328938152928833362738602397846549837788312228814488843367488745211986589682686840358058568071791633787214753407059392986246104456267101412180940132611115189369737801432991043221968488576258096891049356153871137520111083225819659583505247764246226702502099885148657293765351636408481214639820440453518913396052440590118980879745709951571556604398051999263133038989874763542821244543181714420537189192836942154497048701142629302632549368280813055684833793994197200209695765140387741486817195548038639431241146460329643779554020757360326316386122993554150562624181237419722044548922643590753850063154113052044797748657525228440861548743317065569018136492595952114222522769256898909783003622007829907853528903863545751537318572294164364648667729678317302851785199397903137193825484734247071618599193657566012855029946429993253758875212434236062708527794601172634991105894980277363959984774350874345009845065145687353400408211778971563234266259299383315154700414645956934774278694234204190229892154007203009690696447833490377369869663409250016080921049727182161465578805267255002987986223185055227152203914962243547285942566397171165123977749261923641288153602247403919970257362508147511788055874971306536633008876125723557888
  · have hl : 3698 ≤ Nat.log 10 (1368 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1449 : tooDense 1449 := by
  apply twentyElim 1449 359 251 112828631540714898283748799619486820928891087449013475914659357002827836088728407721284372780489829553718832335652578477499834219922447651636216043327200928509293986318602089362253760666304032735923692186160320980594816832345433633448276114842730533062696896010047251043677231640390933483140077691132353540456713162637355140574330411465121785491598605522798586627276822682779777610307344963841398874835097971164814203668355115254725184147530186563681669257950765007517754164839941191583369229985025106434284100480106876306935697865993179489854458882907717813536308270814241753232977655174354628059676246619140969163468713080894399870537102876407057644555080698201750624586261838761643971378530046941680361276082686519752192906471012396242279555926595356123551502261460852128882623422339163208882295241205681695230215181768817143914663985631412045834114068206414646777704724133284703185554920312846536123701760298325168219838948882850614441435879680311653284603167509817439932823224592148334937107262990916472433986073826815970642510650666352091666627627578215471373160712911813187923415547366030164894123766619996863407061889317991573729041819580124615500095401993827347095618386349840641550398371882418882491134736986474132444162052255077214603989614189490715077253870268763739372060200970339600094375932197095782693734509527283058581824519986715856562307287371264173440454655399846763573312998244390770243746456290393147399126525407742154904513909526422382931262409496714064331869735922273338400918078670191531449316635969547369958072431095477209845370038589100793389426462710445841230712626037269169457404368245660267282245145333686144824285133365580653020046888919596498154101539951899025342428673187327332753457656409986541932363268622987361639287024107688122806156964245831652854494476728354672437290737757895724643617587506057436367817209309886725277888465240971115987610353970356874613451399236973203336808740819471970217792171013957902475874898268196514417197395023356616824362981791248903941509575713675459195724405099358940816415856156171366013163915750515559533572591305866072578012197290255997158518980210042238529070536378052370991310582059716137224924202708698209097610661681952893871910439763274257732860565956672403834175609136327896390888196780481297101933418855932209132057206540398404724216860097829816143420714453464821984439357701864303235531039561198630669923077540653857293742476729540867093247176234455400920423523685215209518728416646914136654151575628350479253989054991631339111693888111799201636202256385011111910717949964054120084628294110365648237684122872758396127595244708238843728162118886527693200563721451085115577242997473030075115748602794920654828563544271745660478446434374499283615161907647253632522085915799399166282601942457140172245131358499651065447708970269858775282543371945586993143382283452316920030480742658227447511302697722642236238883291705292919759027491750098491205738483241167094095503807947773440960268374018534251161006714782020123908080293522865324238498241954344749826709265161998194107538412468485430823322233732734693950802625514948914232634467231606311675322156437302049834676554800170583370435273082506100531956002277682656110161167901856848417641964548974132757338418860044197146463973990976036989188609840290302104453284275744607426668432518700435705932160830567549733692887414456048758705781468760851946580648982622129478318018555913295806248119813690436111701623345050817773392179089901742082791895834969111222790001332488931968052343539652999943240764021252377021390820693938075329569478327658397446210770771824869376
  · have hl : 3953 ≤ Nat.log 10 (1449 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1485 : tooDense 1485 := by
  apply twentyElim 1485 369 131 812143095933137495496283214106928706120114578085419889109774052076706414873519106605761665712410730945707691372615971551305165453162789253762104329044711875328182367537114665837143431715726381707328589906995840609123664708287635098459151872018765043249847942220090154869290224625080909351465713187003690180559084703013690611690617544815566684651485953439393146482260798187258069579901312561222743408900010312224658622542155361455987040587320440398191726432818502554910575058120104943026088478790677383341919364050104557306533745675579461192121935011910554165593143939352150476174199710877512644280056218587795603181494423222015105291423487144772060287740119464814728957689048723499702632118249299118052234294016010616267271758183325932082736900126200544989446860196081551601323756153023505322170823998350321218141909484951582586505954977558969920929360909378543773636112536126930886269671003021914595493520366591184131432235984689094856757865346893734184438870664074756746676311669212582336969241471367129269403411698486787266534278520023666276348027535507652075293388877780370745043069281604933088182677947235630551712790873088122063414600206207513209377349780032381283363276793328115932902710070672014892216946341581268357701421323140461135194187433425754332737951950630876401785115793566295270962344149436470309046875243394047635105193640279523051085964653537260203612963631279740739186020093469009656188037067982116218954107850269534104075179149677719356072992578617986008255524923272207311108191887865151886973366239930568683297640065657000056522681764323736582640750953873890016162532484932249604394861110958059993021374473951108274489333829579650050461736780222346753590082158379392443400449625365190256242048337431890774861496202760472904681867223405183106331210242331153978049672259456718792411285390235143623103946559018863530791413257890663358208945676646716250024129343073562400069867009314130670491764819606750873208221901532009008560063976250360922875164596677685944080744890249004829709649490010563904585826123085234623868587696737650494280306561223923010512406451827447371502536550245245822712010076181652125725152815009381580159597891194390118632809813463192027424043922521855280257830656021860900117109761110800921219619813421937240459276544475784338898745257941316658360389966532135947524066743271631573251440470386439583974182328708754250521549817372685954338134945532865094270275131819948430304405865537035944710639334015986593806590214315065864237005524454910420445805523977537816940772361920721142851720535770177067584633518275333516338840252395930052854628967433308019608185631396164314953208719329207532809734858246632414074788978785778299675313824732689378849303387893895545667232830382092756320052177875345930354517334864127493217811754507455020064556118184675910641153633009311242928127510308696071556648858570269217684649922530658638920902011347912269862516429704922729872205645228076340260486353218651705117341047818342427233909484070160541772388170558329356828452108793736210366544240133077776913869880433851821588752775895473867706200673938883787058229275166539056463262735918677729798086225623009952752793318266618392447914547490294030087689089285647502282768435882216014087453185995974603861683536804097201543320190406149595244399984114635937545255290644573687181905306749570537057637152771149769446799773691926274393296971170663757948395437810531505221751513771976895758871113788334803048725907927021351278935669322443535274024633574445868967622613756079467414960475978579550242731319476087291300644053449562898651647538572093857569782660842691058966262165128790015642345464260558304702274338030939602654234259801369905580094982542968017650202293903384641536
  · have hl : 4067 ≤ Nat.log 10 (1485 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_279 : tooDense 279 := by
  apply twentyElim 279 68 1635 61130516167797321308714123643593721046067864464963250237228711705127037793879899209233155783841415327468607977536382096960816562022149251904515675803705065475032223150425819231353921954707907026288479904680538976407422427620285004315174532797972825149359790892806491882624361524052515913869097153994090424037869034468670444430272603939041984137502459473705968537683430133060685929089114323873154333014567836702783248938303488
  · have hl : 562 ≤ Nat.log 10 (279 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_306 : tooDense 306 := by
  apply twentyElim 306 75 1695 48429219625021856465310161806185678792709162320666261961634954611130085658760542319444981035470416548519712642849394049959717772936826674317269325656873654476668673686703953667011800296684116220683221254778737273348271262937136747256157978976869584047824772933194078263004092671234277831873962594250918783441638468664296137525514675668282943266717876317437686909120905082986485004535191990974167150127555260535438185034699682775283348213051229242360023485587174023085833784087543808
  · have hl : 629 ≤ Nat.log 10 (306 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_351 : tooDense 351 := by
  apply twentyElim 351 86 1779 7261612420669909503026928932517302856142362391006863107027275745451125036303142595851763713648718553308165379055626204237831551407713336823953291862690228434181777894111456818992215870911334417824780180783670838886908527900653583035080183595089243912475141053231111173029864386326273022479889830143241055000103424768394847722016826147285365728562891874130541708610395333739139803464717292565080419651401921134365541653945927685850302823574005684766606735036368476994109481513192202285403116687451822047588107181568413278063765078099062208798074234044002566194064436238113149288448
  · have hl : 742 ≤ Nat.log 10 (351 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_369 : tooDense 369 := by
  apply twentyElim 369 89 1811 6387589132164615798255402012981824912035373819803302247795031209308199578969543076097746219021727740785756815236111957090701650359002903287115566441687902621922862598679799403854711476306907274467160804457395276843861448780492998300256159136341642197664541068711286627965363969835219440294900452382995103818291888912285242813161350518054315550994228840235078613329711713382796574356225120907319974040706850629052303686684931153666645595190825776039123397173349948881382490922449011026040847117263298025026552098733337526931553510361139926156580002796498642815691323947730633679736857289455808370778064207606001749498789888
  · have hl : 788 ≤ Nat.log 10 (369 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_396 : tooDense 396 := by
  apply twentyElim 396 97 1847 29518681312842739920011033495255612542842638769029560207527593187564764090001092119334174258402177173931795627931768698213174910128129781389849183332902704421682094280151830434715482446610339953204665057864062832147896740932039746431362917990707838984491197648809951928371580026227568723810932542715472464015035529965926689420484158511233315450495277416325610547392776394329811932484664958170807360814561503591515096635234471044582563749899640970166767809902080413569296239510039555608338404349088845853820945845541402484253917889587195286397560858349745059656282931644846793814822544793755097812088506012591932786029502659556393968617265923645950749875108972930180234366536854274048
  · have hl : 858 ≤ Nat.log 10 (396 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_459 : tooDense 459 := by
  apply twentyElim 459 112 1899 334109863485387403344863276186700711413920843667234176520077941330492126701544423212556213685207517044604608371379829084743227909181128712655677688444017524137932036484463515888965750700572067230622395873688427214498252352808405256672097985146589714695858021959030050752347262506911411854765174394531238137252457052158602002149995713515204652506890155455344985926269728178651750837907688224136863561011133944450775169205488368077307458030459716907757028304688222543206350681200017170771058077139107205530975429022824440793572523835851017501479634227069950727258992546992043819580180339907279167458763637260113660311290348370439367929994639324181795266108394191101346103624910863286326775664553305125192580504721168653541558729644289371625993488982778360363579887217890354292239743888607954482347013171860103321587312967262306041856
  · have hl : 1024 ≤ Nat.log 10 (459 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_477 : tooDense 477 := by
  apply twentyElim 477 117 1915 1973116093642052890195274692357276074783944216495697654243890257864508534653717172597286460892691702991814819858677096635900308651419140580452671529724205786929758194364345278672693014313078076985864742581401050252087749968925154883486617480320134542587661398506451665771461417336779696651732095443158674904870694684442788153199343310832400534633817179103911730927075504184833741221848450481678194129994083452168465196278378365590601335614261077845238973527164850527260073594396258285264832493529371618726465116171157747648746391865667304647598277363198122441029501270887598408296236260623168891749127458526833353474186382319689045771678842000565615644961612222115503357961291098650186895206909168725736134097448940904982775564410838631306230296248362164821808164869482105575783675597947800928884723707250016507467166052471453894082690681243534919046421953492627145959145472
  · have hl : 1072 ≤ Nat.log 10 (477 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_486 : tooDense 486 := by
  apply twentyElim 486 119 1919 27702559808730848243820819941998887438188908196037620082364669558910832763451148735726683959434829800355441676146495969006253954807445401181620914138994807981427927557324578599036513190158506395895587288313733983164572833502397530429677596497495197897093646556656409065002674353763035580222093098073572331165975566444371302663835972298996457113439767472667633282791044427814132141159385051226360015811216645415089470007963605989934658872064427349638330311544081943896846892861874532673164235672830433009300688949140100729658895216376714645433020328219661970665812260042886236931463883142954931761492337083117373861356954126131400633923302757060793686583672781107397725430976044131703985518876983267584839617626097518298235488323589877766832459771087191010985761919396293164401521165857862946581622477429906619618414509149314761410568371289282156720257643919147142810509129167120156592941656178688
  · have hl : 1096 ≤ Nat.log 10 (486 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_567 : tooDense 567 := by
  apply twentyElim 567 139 1939 624188708940617975891783853144741955070295783864824631754166239727121333331347714784522367091235128717522710461158241913461015591692869032275784150118692329294091377038793427353094254471809593053257204188812571468120200586383881572027968070338220594032427767588839319905123637602097874397467650726673337280583134479341118109352700802202975609851887957555131918096813046949052300388815060014178363887581101736833300426188374700404150114339517645176107500481966739583357301074141849430126769755372795240549346579253618999533349227053075563307277352387871346382394790998868683849606469535525027625987749100276330875924771129091601588493253661681616681277058471264133704326703061953495657170007315051827176963112236423088600355558530310368914773028565157158435544199792293039650992676540894911640700916356423191592542492970140314899449395012256752724484030218057677601075431730452841824313893015528410393481845271149645895005965126541634865911358415784217069811518021969835973942742272768372294159898225207485355195933628278402140760500268395348733512112064520897461922425181346250041680575204425728
  · have hl : 1316 ≤ Nat.log 10 (567 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_594 : tooDense 594 := by
  apply twentyElim 594 145 1935 534622965925028589312911179960964523788199458877933041049251263251988101721706009169384710119608695402117398884596180296183280256251496157995089057405205306283162331649087872850581991989403331742507263576834451637086440288353473770492217539071062761628534044301730352345120867765371764766533410766105273103515175328837193973070232216854041774575064722121085883113447948928342109475832307716888072651021079473632778394865869639599012886066949813327788922406040413342820540632366495434696468544106755111747632008785781954552249465582439758646882625511765489991412187053646526368591298479227469073646379573413021688007700468536686675832204604671357387433229663079816349650316779288257319377494450770906958157781232097818542016345815846330094484831556781595186348368849806505381014032513262279514427991256416102110595200795970025766687200916795738490861745426362706085076515001066945091101084993116452998486753497310861019224022023524182652450360396467959812226661139605937733214311782876089444230371460559486431333666978733202888171660804247273943031116461902014250271544814857556645721678832840437107229337024407163066221588717792945163200938704652351287331687235584
  · have hl : 1391 ≤ Nat.log 10 (594 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_720 : tooDense 720 := by
  apply twentyElim 720 178 1871 719974074476553797834056549062190296233463756960614141119564684847054107889024420535747733714434767093276368941575437003285898058941392316587364805240749602646138194446357566871098444530666593841992378716009835952905007944867692922084842020039182342888923305713990367145838958921252103243952065859008500984617358351277900424586359939451244535728664027715230024057718614513952347834131663738633442825830087608916312649185791338604338007279250949500113930984084446298568386573076103709422862793324366088828123469367258115384047932297313293502918140941324344257320390617015480966585916803637324789909994493790329545432271029662223110100139193615658829168860089876421091921930220921933159063110273012342116463068380799490696151332817452040362809577884915067667857434840473725689331025519937050192680916626725497332084477692766887839968758297578322109439172065620808922430033177014023720138574828035376495070497534701720599834324293858693043643202143515051380026414277717046008328700105732514691936332234055856184114651779140981629412050340101718135043174577124125284146521793880104873893518280311777980409305290883491614063081417276237217472643478633156991486372783266755226376022072038295704074936038742363175513111633098864530817355170820961160827269165799855271479168362698813382830638169668664067937776418494320789272725399101525045845327868605457519677258956105159497963894839304271897485931136390935052530541654770870517566904815344930304747296539605644538094018512297262742599440007168
  · have hl : 1746 ≤ Nat.log 10 (720 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_846 : tooDense 846 := by
  apply twentyElim 846 209 1719 17069688680282708387345892912074028314511545797006577120243676843939595784558182486196017320452515633042139388848965946868988842936434299522374908517308346918956877358750059438514075854336847076065789966618294106164588082619686185363801923634382691022572431026565558390135291162422907112909582907674045177270376454022402555191158254584367845837508528606704200519815798751325048281423364133870731389547355557953049893054484127898197717816818145616923516939771851402025474505376263746049308487061667355127979041194768160499795074211435213583017964676475280076225267893087462444406644447655930819252617977945741057822986609408559916792718795661833414976155487045514995566613302900492719580779424928403079295857005681927192629279131056387678248494731153847999409654969972344081450764478026053563273318973723840296772962253865387248625939350614615475193632089439239890574651987060322973706600591389389401306823799369923794460532642686402928662966558102264087318097700162133666990777563475737873075248588427010297685794468049359754498332528144373255693703263431733603150253823909428741001131810506205715394105319920503706163308024568281519127831705335455111844397131955194249169238046629268520617419353520744640766542688594223733409897418965931132688592489405501090174219386522881131052919318309998002166767508627631504791769434696466681358321173296594802765390961434873679327674764895805686557186175669410510563707052826402817791222464425982615298444314399256239135658877078125816232568487821732627907078656621150173793121162949431319945398604555188057118970553067370598464966992826491402430380068307945815959406933312589020123639917814893621786124346039013479452462078010175669611359839542338040895094225053180703077565900653737805335021127381836300209543784202346495908359554589375854656844032313524825751006305510346199015763214336
  · have hl : 2111 ≤ Nat.log 10 (846 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_945 : tooDense 945 := by
  apply twentyElim 945 234 1563 375778867852687300444795498443094428382078935286573063844085746641212822162574943549206394789553118299673970774683217329253758765103694362084951263004274395172786517705063535102304266749516780029080935181826190328719786112135291721054157965997692822488287349761658854987080001645242831270719663618033142844944818268425151697439649039953097809265626777632905204427808803728295166539468884359550482624900918776514409504822024831412952041391477076690337338770442000384170180888246323335548847996776020516830265055261655710055252631441111008035114597885566421449394915279591868906764564038937658760257143680883505594438863266872945266713705323450254038959554471859423698108871796732766511307021917703659343140358693236049108885578793039981405115559039684624919263068202022686345064438656916468318970528442096065066531793745920254604243405636068398591702474677538885910490635429519938026334901974173883664122757294454773749636138060982398042770613711063938605483611894694576874691260383035000552210461664291076748782521357112049639801690387896269800705010691619495041266013608279759382322615196321696999476696789405268158076522892320057829838398864333824494978920560234387760093939670640242939351623853545825852670117752018661478855860411083039451075589502336928314389263157970640237721349198971519842793685703694255666201846938245831191543871252206969241340349599774761876551264832513527983983360099364937694718846339158386091659341604007391845282487387398043496068041706504129308687386252835059417055500272875648232346253172035665751370043965146067020877581837213367913000983610099183183096755554297011905959604133850963175055904261324642124926329800947025210054512573780095055590367363314387168244977147742104483960769340778351713313104506034249117582888092687691145585797909857163116631543884498825818240148097375701054139206140166617663137932825236139764406402334576399319140412103305114704088975329682221250866638898381899232214682696340946726511747386449605379301960245152530784619442025963807590133294025513068702660522338008502736958500835173327477333853175579602278757804616202182720880943399174144
  · have hl : 2403 ≤ Nat.log 10 (945 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1008 : tooDense 1008 := by
  apply twentyElim 1008 250 1447 622790982349590873246611335698749276931850768143418279138353034132755845304958492876430691927939241375819103906109452852299106414636623008296806596359669439055454811506094006936602803258503927513103064464816530970810375922087402471488358938104544139944770836957693800116677400784723496066725518607435302190644728709461142550879196258067507707870504043332339932246235484830494456930672541932322313753090680230053730460336391659577335002438761663943171765443473828815307487576921234355154146655946516609702422333158464855020946923618940459559183803679359223787540483616103172447996479920356707374902161459163870258937756646242203457008507915995512497427752921340991884408488367426589013106397314208699120314549578749101429613601289578922655715615074491688544672783176121360496708764599184009402085806364177869459991324160426595525094387883133198703199431471447952519232302370150553471965492149077456628618001838162837355731570538168511934947633690156427312687942049974329923076117685092603811617125847000875216657044276379540433274278776379059321837724414474275887527076198880834752593088007056256388695519262164805327841995145348764069293691778860100027360315747689338626908469206823836903476614112632277754489263144987329291499074793563345073087402250430950268422665476761377087924603660231974488482530910524415510639900749945829023102893286889504706996728442082775516109051123485606039855992622768472496006589949605473087793858247628764945367141619112076141315770739530463232740570603018323920371256826126024137568339892076568855902590707966418397307211284654689035341424629684909811972045155447725575765635768917847882709172089775337850025177672734080080528248695810633971036494562721049217747195063892317381747854423085270740564097096631741953280086937662573568233286726351755477196782852584018796447755682021058359497422001518031021470121707908273076570425319589353953341206862157750423739194273707765151015245551227106446843515375091377440877377757192678304749496096873771766095288413682556950355614642488907284958024342418360493022673311992457915671035505857365033425608229939080792815569665354095456081553717302809576351993679582829033700019511130210474934514683647962132496167707978377004125767625617375385444273923432307292268867116148671001414434901046547016470876913664
  · have hl : 2591 ≤ Nat.log 10 (1008 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1062 : tooDense 1062 := by
  apply twentyElim 1062 263 1327 59103595434957024919295473312495909674969006914673328917124429491399776343747685722390653456924506870424981483351725160878126540685499952603912984947260112642604069779342685443639387041858852192912941065307297347532304039569371688389052466322780131381017541011513036660653308948658228303066317611267987048804301962704208268618685266004208197067863685122108126244915231004066699307309930878478395730362786606551449714436902544019579311786598905735390026673259686204765555712527685267021771230146421783942907391646399835523127689332279899471149348262702251769460605127777179611785127036909964783650960025312941469550893322771156499949486112407508466903014971384730956418904950376261507719848957238757438819577872265428798468357628087047847172982280058037583123987166104111888202342647915914537098247528962624548986873144027590427399375105494081644446303943646289846286038881310852081754153654335829257118871420158136178639704554062422384903948089366733669026716122804671741705656007485482668685725524174123670000731686197252290248768532759691863144229251969335110283552666837017404785073077269885956506836441550659692758589102900876619740209948361122422644021112267568338892681566499587924927563527070445878973315016595450547915007040193033860137658784209277836191915609633618759323704168473130240470793908205977531482480901411990245472820351233951315086360366159567819703193391202149101733551628063751651868243648554166986318042423862648375840850324715170211939001094457257825091837023001154877840928234933781886314279971939318235206677359324635741475598440252358666957570051554468608733661191966902737419221674731371144102954587918441629815884457160548058177431374520930955399612376121626248818919255307789173805651108021566956021143429597043388421678860586828100548589071622669759349231202939220201325374755856719387592508982843408920427599256348863246459730475097934396185004825573829038116494663712614200901465305960546507456067915463898481193923492015784346982442953086206296092289377367107317998961754660159280794344036387773832591013248953232579634777484131025902018499636248390979784279704524611918753986738565277030538228981380850466347438770450204375341698303969752266877806399416866024362833293208791834041000143097672910572946150757626035700515323283126245784765527598173575522656195415674905070366316794328887035811165440855815117388453850261988975850244124412954983025334487671187246368577492091543491714184859795553517568
  · have hl : 2754 ≤ Nat.log 10 (1062 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1098 : tooDense 1098 := by
  apply twentyElim 1098 271 1247 57942174662388695415458507450567695621639977872231586500707149554552709189525382609787423934832309213642402345992279875171293959658329521946602399333262356232503249322134318915046680105720899629886372536182555611813797814409246244942675472810805387589622402862602499539452640768815091204069742440620320150204979975298095454014874999003429417466933452051549091428950717014155630437422405146708576938408747202426406412365125236249014425768291814168287329239672271839579078309652125357854000705621475929404178548283382240734939817941304452395414290969898858398932489254266746629261403025614527165421093389624528444794258007606961269115166327731928836963662151813455194565829119774433593405477553780817678340630979747950762202954790463410075298168506371033582161040369978013321382586044899671433034975060962877268721266197401950019261533920612676032778178286487863525142561799647019672111010852892698855324938374037480580768937122617432501639673131374962277828326557840359898620094519309724857306380053806989982605449979530743947550557885322399672522796176242722312975848611875049155580645849539175896097402531899642495621325040769671093746367821205219040521186171248967446701457171744999167250150663260731142990789929965365589656616701974755848556970281184970682140445229750424091570576794811478823190770501891796816354793385013891667494961826063010354386216302522170955872679498067869090138672661119097761471555934326566564692739066009446972295682936778200509334664207942436017481463114543279246794529603939322947291415770145193163845609118258384819251452406502081604512640009755714523695704926077397276365834294050682541666858099845665810519192686573927487249712015871500868318625800639747022093939550597172287181375736552142067074600864207475796746437969827655555560243477734454183122064795128066510716367065682095395978912603227384089906240268242911402335281937333053225722828902898432007333959454638638911365637546049492933379225100399223189160102751258814934035431841704874209896670781034540341127689877166340828596484061570709924382151093777362107151219321558491928445048112668426231261515487902201278685780488344648681765819352549291702675918964625962873243105688739095411031295882158872751655962996951889747705724974105996046087853348246961995560093464143723595160613832224766295647656549430942952832141711121128857677084787873914295554280966457300773943251991071772593148015772900931918265539931664212000855720680214515442593748956990357796772238679654927410998137646022352454527697638159415413806756550644965018836793966978706440192
  · have hl : 2863 ≤ Nat.log 10 (1098 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1179 : tooDense 1179 := by
  apply twentyElim 1179 292 1043 947123903918971140526263214779494439832478395585195932390923104783745329830581803538829136332805493004534065070352466691602010842769034554360107000523612395403842370455501799771303726623420822173253955824793498293667538881479349616541419981135717913297370051476945205198878067862097332593570574282856462017211982329689600054996996454039660853319944764884599916526335377678158964025032664688430997430511622792251297268788919597458372595424178936286949573236416063866151823475722739637553582861992961923353816546565448697628789528438006233141881437664384680650464331332089291557841932337314481874254514117281670710521722285567586302403863093562220269402954524343922392824908229209589716227829203897625001620018108463890081164981485558991376114134374251662271687178354315571908898233726047055303097285338110726824247320735973198155278051592944115971875795413815408379109807116404257982286875816898287349388482572515505224056322711974789652912612520611243693580474429581627418173628883871776277315047720429736029667095643003369327790962227448643123662620453317945148339350638081782620699671646387846310801871514035136807325639893949637312399919194881960552316846880782344544009985225929639903641715996019760235142043566171234546022352138869658707610697216287168922864520423844671524857547026470246801588892351969829190516879107887212379413898051154942777434194386319586208785525419472508933746995324328450580060678679520235171712577536126777566795144276517107880750515922880914855480209920309820366281069996833627130104840666295477393225064207569086037729510522936870989717851891578965202632107156824974040008621913809431641094171607418215467593368093572793171343604276489900820204942750686371228210658295768536798707043636520620936125470419016233551071051847240322941048110256154267613558934277592448059601963809917949100561663836786185408305247319346586376340472038460416678898133711305137928856598207771693313743256738904636119671892159857228251964968838915183740334843627746110237642567574770312483655607928133702711294130006877055650018985258584320665877120852757396569911188840129857603348373050892587527575304080337838363934786395928867000848371591511559554667180047680756177190235152256512517762521373724592674437126085931035461719080207743400642176232541896020118661819312457604167357228223834098511257198239283369367878478534437810599811688306516537290612863030681499385619345467839437636182778315587535446681259462490222989921962499718485842570339684241709024230472710135092404838945115699367455339279282086156180025716449138921848390992792735293618047358012384807535983536347599884737002625753022020024831478150951845265527261752479452733154830013530088249143748435856348810815431694755299071608656497558442221747012685083646692637425205571574435263314412557058441216
  · have hl : 3111 ≤ Nat.log 10 (1179 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1197 : tooDense 1197 := by
  apply twentyElim 1197 296 1003 50877868152652571558222956909883860381844062725855438897057310280908485800871303951970797700810659533356012769484654237544979947007983024036763833127373323639903465879866227649650074542104855882167540743095321291767364226753887572986782032609853584424461459237130986673182443956979735942978705459882374745697860836509395402378399285988249213308738278005001994741633391917493575227483804901847304493355177871424702736285487113103393486372298823898927626849788503251717845888343895624861876477420214840435049149113569312805112418224389832191306958178709704552233366368523100170723879176791486380412857533429521674156908646917815693732445539686925232061235405459273966972802903279266957066658170616915789883325412528154624295067060096041522859910196937649123961641291488064219231515674885262560484350406701402465491491558969677286615118344729059098128326783889623638537293471277255214972926090424209962945641810268749060531615617008878212274074652224568425711383476933810603779304030563546408720835722748974896369476581766880828247768700553936528111138869492742161300415005132079706731524820842683294932164083341099411089754577539974600387012519079004131547479869689736753478879015931664939566053681146400330352781679100376845066115916980070234185006410768577503707824615195078816297595689568200164618893997232720727340521468776961562045894900250848875222961385439401812456679472269394705901247091439344175160944674367759887139477087441426297761070565141095971549408793975420327387739369975953858536697794443019894224328958234078593182373941713909034805304257564567200691324555717037821976700700156882982773571246793767558405108659630182302712939244652846097249578639365269056969165642568659068947129321854720816582151499321854579012292334680511507801179022087981551868062582879269240856200984192368327675633199723223393544508362428338354165076678821396356967556337681447793573855934070105507530610360556858950784430681089078757348052336246371097026882412990254530093619905361869514492241963476890833999758345787022901442115653479275536394195558530797899274802389343828075673784838534362646499413446315253827495710582300043285368127332348306876224364174347184431648640684321175772223749506044636627602891373887774453787078570448113254910554305855870453524955836891032289772459341603040182768980378446459274688774556841566087981773099750545458324902235991739739714252840970621420113813987592150653332128633173149605918499498572706180820460045823094551643054383687785525611733951195762986237644177715315511998618637292866472976059146656725576229035795674518789734214484357144480802739661638496150210642111751341632191910182791099325408023980813174554528458771875832148265037314920539401970198499612648618558886773704378408331974847856980103066434930469842439199237834824540077461038780728727356977047500206940729993183408108221759488
  · have hl : 3166 ≤ Nat.log 10 (1197 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1296 : tooDense 1296 := by
  apply twentyElim 1296 322 727 1358024497246833242366375383755927508555650860438728536695840071347264954090945502227642543918713314845891402726860987294167755050212002327262852655016181866746961316509602323067569303033169887791735528840205960181756780930723427763956330406032301474141228411476722264327016313088041699779077006111993762519121590489236563742834952083256180655947642633952653437726557693537169199338024868520808809643733997596546038357497048931532644345587677255098709744490257975684874760654233992840520902297715656180929956930120678084035529597491962174138213616646508547424068708483523165468187312567578231383325897539261131729273130790865786057594883698071164675552567240200582987885036176415461478338371305022496013483674446380597655363050950456144298076408123007604148275035766463155694087404069553569277071905827146761231450277283855060912892713979050108451606614486855200994204337374300734130907316211481619282496337066494365918727768335857432650548933445360108202172983466878074449695537011930992816504743731013790598642544060603422941545209197690739340268316790516049749676532479618572946434046073169041135433966436125110342292311812214215391776250964953709744091869824010534534438187414356059101435693998466599924692340569390946364138749394547168288836399920330238969080372896738863916666805321717065718258230230042523349535647090737377137434802286877808548385029559495560081360122529499551218686082254789626190757492864259654040997250001873573704101572317031684821186488409575503638346521406398307404050599261503167075515303502357532129075151974485581892900628386161760548920069489097942012728069841042035876862659884477327737939874094629349693133667647373237396874797510803521210138035328155760914487748302281705364101115594244102375031168971984633454872223700277992109261954973825485006295408453040920294451478973835256547357588897878070840748338164481993805444990113513261003441830399959748876356809700108669226188961213489578630359492139703399220135740371959723037724198340077263120859158190068507960850152976331205640411370443059564957803288655448419336435190298203446648140497124384815018087328149111025760471057368860852922061812392023560977566821617391520819748440934921497467367202412837298190879791377812642464739191116446817054481730256302536523360154337019809279984386481832833810505736686134137668287817524231890334945408874367336179029555099014354797418323243037343779704184180370746499461502919219609698535261690258559965123902944187903073646750443741266339446115866770622606394063103524587549849451765235542387604965542956289409213284069918309406167261473942336374576013809107300073786364506584252910073051499312818700669411312160345574157650853537094439678784357227047784746418489505722001593957950485666398798706422655670487808529403001913446169220117813395213802950915713857583350814353454218939681566205203376237754539035581411059236951112752557406694627877831630669737648580795517556119937820061978938218771437866503885287479221320156350065484035502550516956687239092546629916105009036600658144967128950922267245899052161497596589564939940902957054064201463209980273799324322652035299994263014162082824192
  · have hl : 3473 ≤ Nat.log 10 (1296 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1323 : tooDense 1323 := by
  apply twentyElim 1323 328 643 12040294175440765644891604927639189186965400393906617040618094976715510859063590661973393207987709447329708169578307296657682507179062871745781902235250507196937660473440867952228843625170590576376964961552826955128446368054382124949826149710950158993926622813509538070159869902911739696180733441107818872613293288972529639518991711035094337503709716422893994525701606311341498635424212448717222777814788551953145481394028681833689034358837438605352518764669182810666106752016212570601973146023385662158501467231716780759321252826351049368448881428753555588420986874031206178022695320384350179198927733978415532130813871671166347773299750442129890563950467998473509484630211758208015891915795595717980319340117401344178848234356584879661245334265659898560368760179448161040545409679868666987999557023404194406426714870127022589140697506675142034714510699820321662025446124036244125946085030069615083440076426330395008682105455070116205906383183521725412768945260655746569664079106413104229008449272325279875534884498162260954342741389038626146594550018389419156191732296556414960280047843461791126127847465034076728591453101914433254764644946820122234566527740433661488181664270797197986278340368986637149652486923223795534400039356584974455519810681895311364133268241609964227356834409453994003153500334925297667623075761394898951879612207767253210967658095442032053173505930729223047353565182183748044292037386680226611409289721306619144961522478532143334040570516362072001694534511252408864044012245946311435012173425331093709274565856122253369964105801844544898794110363637365597105057448469795260891210101543292199291587303376191587954888062434970936555072726767130585352757654947805506630199407786327755002154408930211719201810499824308991508726782980760051944721893426682642117774459120871365842826494761288568820071355978675302594181310782404314306818862133719933858763481770284556825392565844163414470255165653225727892113712932217564163386335015630593500056474942469148065037600750609296879652753635836179174216210903616492181165576733831045338063213651598851861184242337808812104519262663152462497733327016655237433387130970179704264209503780105124531448716579763463852496391796208244360434789179032963057415646343531293676486186878278449610009827664049720941401333462545811871236507590122121407190186423886436345056620028317828372363771728501189146443116273435952783980388161943224778186007844595806610585174094082003482675393485436097668405749004083584747178382077022209450883493362878592083727447054188234813455973414866582159513521481815956523250681836554610525782267078163439924015564016217334238268133708756828655048982120131777791573187043175439814812340770507964307366769647951479828303756086017304784846554618837450503649738342308603916370408523735941138911636167724136434004163916628589882976367077807537430477710843425475348537063642307341771138188684161904264508932075221083823096389905514463028418300887161258894186431386626947868616358747694804122371910264007352075370536507119476884350403416206550155599791879062601250502609769095475720020237573464810799088364816467653065854365950091216778383054125999706179208672232901108911037934281137685310499559519970120059821426556796928
  · have hl : 3557 ≤ Nat.log 10 (1323 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1377 : tooDense 1377 := by
  apply twentyElim 1377 343 483 1628865535994047155898812563454510790434979760049364456339373604900157684994954478281781915929327774456599578557781286816975226355073996177315917874580427488543729631561787414288973676132277978863776947075810762310547267463826190235864841753235993130897312049599877428434309572888682797462649651401299977498704647380058960543605001879728946475747184122105615566081775110035311976423980762661443792120283684635651873194815234683237046940180297729523649464120247577093841160521612639511116003182157556134214306878747950114094282918812213106982937069295985996715330865934793867631285904921559931668993520752212321174390062580931065512936917148325482644405185829937366157540958240312212441081276531880630468840471866386116833717920597087091988476608381913323213045183115229730954598755900902271884426019385870902723984427247593307543260618781987447948314415840488093352123945017141118966607969549579338301240051794787390987819151144715876848336803014388161093431632047517113075772003492581808080654137783310803028422297827494869070216702484834448673724267294208915439823436995625525857394693567732713665250710313992969400777221967155322522209478834663910033342001549945977501547117879319137457731584460760913421828154433979880528530209774557712585439524139425742115606499895554603535630199751070523001814644459431357374753031068309180752631308645000514008860256550091163899444764965960458492721265066471034216562485717476958720672324488515726358698286392323763880818868221656465256469372835924517442036857337370182344899985699160626726638388783415754543900633452397733936232502660301027057834877461118398721439170707512619737054299295078557613752696772392782329404161086629060179104278371257378319241941529359904127294343686735576026114250217932359825734715761502683768429807798611912712193636734020218065774658246369857436715753613000321618476669351526906943486787057136947170073266204015541425027424965572834348438280279028698539831813522349543332108318197890150926399744147366331937619993276486777814607028753190096217188709528517544014241923478751234538075997096463874689440372738217290221737618324866806251221121332102117220737926166466313909563233220451432057304032704074872008639146942288662999885240724860999867670642894087337484203013492732658671600929863557876354380614061822882728099677675691949516007916950810048891913415580107697295927079326161272601890523753531413525783044816221103542835796853068340727711792098207811590985089368271875629275550684697072515045466009757045708016354516457147427098814535124358236634153423462668847559816751421636066251014328673192390770741639546709860140756490656502806534774494777093581561785225511536395295090258817622458931580578250347304610427541889066931017830569672919383236800202051733899869462768147332945262883207272425625378007025228446236645492031545941735452293000670440901399656827242531057698858501781433885657616700347776765031153541376432109478688882162960000917279660487917023013304521393437840382591306756775325207661268502329927541026440336780784342873565250161940239056463929197237393200582989371792189752685115255801436072612083000030581849205298561147761534892999881344490171142480275942940089549888248275326941094700234668210615265346973875417728430858609408184893902959803879906616588863291650272667472101370121743061601525205095425272688422746473281439970979689639672218035062328958045287935377408
  · have hl : 3726 ≤ Nat.log 10 (1377 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1440 : tooDense 1440 := by
  apply twentyElim 1440 358 287 3423211170816358459544373881896094289309324395488984555995443296269280882182369458741873944832096242887960672395232960670162722900090834243188520248733806961954939767028866987340955781515867018732731593679780887865560888328233189717438318943863018266531964627232154682900584270931813197613397640421437427691454321637590990047319516201820629684796421343217158416514269711221529325629109178380212164892218506158076975217559646511687950432023394663328367735663861220263877274948549372091153216694446996025531238792454772339225146901733251716756379733854453130960596308723209560337259020045602621819478999517431478431314248021208515223361449832697569617814527289203313697290476538719369574034404455401474696576300925652942709495424288311201438217013007348846635746917476179138832731084010415337299412594391243197332038728396541281548173269068861241768330417521491428863710970442783254879951001150235907339012966372906080642692440214185706923831256080820296944871278736140555268864640918653230849652132214212310008785079004898659898044853507149877212232549577003691075862045138455034778221858410549840333895393009523228476937616142236349338025344258947647978505024300160385289149752585931717181826967307025756298890024927258092934677322655513647555694879266282332703830237883564653811008354634773274166954131083261656300001446377049218516705299572989030901555031294979339546541721657876842850053538335161280638678513343582903656588164420187480963316761364314412134959429728603239040427976688925898156981621194782383441450551360555475005452230708051421017390495200267840573186036431874442928108883714125268670066187643707741730585838665092261140508357351690930826593841108834190060926330532105025548057079659108537694600444766701140002724307732811962677334662786414810380006745543941318467840004945357092404905399154934386319686740367433939274737813356178467698248238632161637586993950586113002382512248920157644121451367037297114436716243296802552924294668839536174609184388786842456125069777001624203975727557267621353104113900962836958808742101856543678836219667187150566223707220360298625458243371901429473843973850599550243011540145857238546139052238318831292612011084354057514451740269426262558045872462242537905657514132309309719781344856228367319611590380083588008052915673686243849329131176693039057587177920273808747980311447467940977886577583962366799802681094015669639603597788667535346444859504656896587701907391084004526261416091254462068295414952993621905484255457520069859017645487097082994582292320166576854008274987237484799400484636372687820161774350131779520354986219524330786124705080259993437943845300066442486676724548447385193710544661462458027656544104691808253033070148686136696306630566705673700666290826498637914510470050121729061861906042486612488825474050009616355965216160778585802282085827403666452754167612617741406739338054772830558088315159430149157993018916587111014231013551313355634078534465796086675855780292864824560742525785959379416487786546808750299575229873592621688128602308209459442445614674450498854430715944563421665423943405559853138027324971660465909097318257916233068473597074383113436137155796642666858888181864480969284588674606882679517112506727529583252352274817186036618853252457004236969553361632315101785460915387101509298116428266879327940650056373140827654631435459023394775962055693287236898689431623644253679260450868793821650727438991003946410009994643767199340718212343991028135240756540727907450979220020299570127769368982052708595978220519722424338605979182829974175287323079039841488657778212864
  · have hl : 3924 ≤ Nat.log 10 (1440 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1458 : tooDense 1458 := by
  apply twentyElim 1458 362 223 39325482759291548029611881056121505751950087637209395340629338913735433344596571699903945646756418707056515902409556050008861304935356720651863004993102749220091106946166077872817799203441532989272497337687592366244976917835023387075093456597995333302303362073025277161770713812314559172027907304690096090635844373688043071401498798675353986864233190621011205762952534464335030393341935176917744762902556067915695674334835575269264194893523665024915227284040251481271737351902273368801096678717491845341850982052354946318889787748519879640316949281712188313423791072193712301358971340559119622986340403608403580064598791265255665521217214290255052717772241788545892930408124135291974608225712647441081519688379480501550440706637239940625796313431448729600385663267057199209335691934064264459277118807655946289346322712064489288425366354253754877806892910669234723054288599479230439492144982547047357672540790935577843755748764971004572850384971930668322076695559289495537950521851559682942851715564074401164715317243190660031012784828154786499551212650944815012705742660765754990284013143084557907744612216594192535806044631064263100308727100191032996465178374234859672783080988621724143472069103161967572898421279136824748086103238207649282929816514337326536367686104888856636007933171412537297355348425148623268980316825139994215658692598967450670489286946088727577334047191688977808002746919635285813741403413240632385959511892995755128542853446470276644466283252662467173227963032515611561771250681014242182025171429526668788647264370896560173012942415925061981944051908374841078280297903810126758350569608590090114987872365506800028641214726286907490407694442594778010688208518103782921896858854422282246309222906843975698054103244702399403783106492156154133003843855403742104420823284830681587577468790361091752822423070694073858903440363783877165488529949461195085006901337511862145222494857945341941132164659587684717383619942188597894452997321031605609432833781177470190822198007895172144899834956964853508863464995510409833263574600010176702667084463650577369388759010448997447931252153481582980503758043332383510190518597022824709915300005674098590460408541483814617123586395530992967064776137057594441082026621435203061835512849321923511682297579056219723580921567454387710417868959049509411943389667586857359427836867896834755733182356320610768009597625774084540302313395633578512656660671690883838051899130400614971946298879317802017283954276807691038904855847612798323974165927643614074795120462645280045775097055846948746776421084657351453543630185994145907876869586227342928221091481632373946685573010292586427056140217176500523983907156504477866767967762936121104906567377742145787937139108234583364895363202053237987886061396572788381726383744235165352925402526040657147560827772141797216084011352651136390502822309507006289029767438615765616987433330941622442852122916488264486771052125436899387312878727386479279118175921426584275882642534533340494815923654485177735378065531856680080427914111668647389923807658769607730597961822856818201794224255104003474150026637617324507176800807019830737331206224193539580447279147968373150230994133422510811230390555576474131278715540364308866337450177396007728892763543384464844902229777455117022626039200292645788027444008622696684983185304493433276021688504284412139060639244077636577167128303943082115967244205278225987584226522224913284680783622456117815420786994483020780306536837637554624285252348388967635862200498630657399668535903693327611413581552143535138896837024624840190456741848139563136155361738965313938004080889999510355627514789888
  · have hl : 3981 ≤ Nat.log 10 (1458 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_288 : tooDense 288 := by
  apply twentyElim 288 70 1663 1224081474386062219866959024583628631246375598632790160623939240829609738245200258360046828856392111370867181330238650052786711563596105119534385413958553202654887593189459233774619963595799875931494801338406728211013709926247799387023018137158809510370197150441483970625699724056827326826286899586358672102077708331362063573303641722538591239481430720939958885863803765816500807754330217098796917844457628413142390702776443107119293657551732736
  · have hl : 584 ≤ Nat.log 10 (288 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_297 : tooDense 297 := by
  apply twentyElim 297 72 1675 13910383320915894865183464841278553375167941548975003669862946505969545089088374465211131230701991470703382914547070380705557660114204723796370281653244854601598757402395827267064173539853383962276992123219855160376787644466762356342045578918060606881052609933212160520880937161249633827066555274367315627738792307349278995364560558459209738306649792398695420708655948955745555486995828158202802226308164387772849843826865795331859099456399224880898658469438029824
  · have hl : 607 ≤ Nat.log 10 (297 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_324 : tooDense 324 := by
  apply twentyElim 324 78 1735 1931201454377160379994759756834545644242152605515662295376926735914939538948612242335319518445770848141983648461113804098479376487606158684983336641341379824561706218548756562199172124720602877268021619078538890808502574304832043433682531979574595212862983416186585258995289109539766924986776484781821337198923659693844509007015408358308854481647195655019391631409509698804768334517772874449911843338408364827440633077163441511054119738418883455110464461411587105242897593889307752555874863229259288859525186904103044775936
  · have hl : 674 ≤ Nat.log 10 (324 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_414 : tooDense 414 := by
  apply twentyElim 414 101 1863 6166563234440370059152976885363102337911183166865550300072617161289712233393538647433878558056463883346729794435263668972173373428942283773745165077485064468166736600170041516838009776766662228500000232734081874368265312420766345076915973816744301998660478774846295717627563601611932101020607155338150626236587008889589142439206386198890772990799493843064001594995033746997649082748885978901947730581494073965672780011310890281395984628025867375397228927690598238603410312330062991852623230614908633297973878503819132683762970313499138877292357700584017594473643402662542465581927411603606122885573538364133031966903094662513452499602381756550466719719180231118554445615401038078984326979274090289764354914151265078647717888
  · have hl : 905 ≤ Nat.log 10 (414 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_585 : tooDense 585 := by
  apply twentyElim 585 144 1939 308593617514483195984813541345635041407645967303955693942409605315839290839374010138683654478447357045746740331754858917501638301862221501459560882424281203900079515681688897396619436491678834475065685395534403249417678466424090166115770334333101072591576248779977060204677484558279050914401266898126258114255972828882422021546445472563556522787836323679178290172184649698518472325515367255669575444914798562260338640886483286900395761421321975820835747628993115433938995102989346713540632688345160498804309564268577433731295830158410170303069901042912609347168344526761573897943175933319052962660401770867561335128737011134856830140272580284235178922550733313033186102410483693566470307182953044534468631426132473050904790544053973234623133786891724372403332959062117409998881687474544758962064981769738728550300683469860633088207399632379584441236433199174925367914570980921800443903903290917927105451119860171429984814909145631981456298436039790751524639238850204087862532608289189516066074343185244071293452570007892555873437192436767108760349518667541360802511618220783951805141960656845813206661430191316725848815938320215365163941888
  · have hl : 1366 ≤ Nat.log 10 (585 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_612 : tooDense 612 := by
  apply twentyElim 612 150 1935 602489756548039358995051788263514344562629047640700064118899315455206914622216590073407232347858219937950608966466961279208197605936283884692070093495029160076371307239491210715061999285562680878687972910179692918073953510374296400451893129185151332467545965952789496302487088922436276209522370124200436073726796763664246339524658456260003402336496298733388974711990071648913235304456038825830488342452947968559245319947571187083715057155645679397376342850073766885751516824546878838710059549382314774508534969130471862479621171847867875446778976357781015160451301991904879580817323244164645834625353918856993941470105433852465766759648479899553072160661028995192866906489921722363848662285423789164739372923462187153992765719023469422743140402700864182975907927487025452780460609891480190520027216940209556345027173809375651958637034744182236585090923534469901036284851918886106979069498874242626832520693142328093144354805282550753114584098187110820485003758436197553675862390609476983714711911555505642469279522966700906261416583417240795193097367156643659771962468265317725768918109959296847887912663092491626697307955072106152343607764932695663223762193519917182087904680572525189066526112534516992049152
  · have hl : 1441 ≤ Nat.log 10 (612 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_639 : tooDense 639 := by
  apply twentyElim 639 158 1915 116064695386361793127765231215605599872449890278319369491929415517621432406474255666486907827090761707262131912409792662205983876097604275389065583632692867424172373912120358937150369161981615933200600322148002630706896204991837246457961617899366890519235542668468556128714817233832670515210883199079143058216791932441170337889178635983657778810932036189203191698388492391723705156252101803498502898287923091146282233573857091963990980066844954905813767898299776955989296985933057635093042610708600191209278968317817670097562787653809890033480411805642428134716306146332262408375113204177030266702553168940756331937132183249675677819049415636584589701245357807351731596401920952437407842628218112791951450776070761976560812434003790582046966229527284627202383338693551229197142320309126994600391557147941370599637256779174682088611722858048107841789656118381724648495467481904249280618194828168526036044109837734633875325976363257951540260225371153371976816939611728384684764447371396247823339181132748470362987910357743621414987353845944027651869307730000001640348023887548035183911630556861530837088914646567762734094614668249318753685983091381813722991635980067914547580214015006369732431796682359116342436363619808052845819563577311493589002415250548115027434938081155743744
  · have hl : 1517 ≤ Nat.log 10 (639 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_648 : tooDense 648 := by
  apply twentyElim 648 160 1919 22112687423994537893580070524540913860167144293641727608527982368020667863096697773524287984459567060165826705698935169006099391578308537960189713527708956551182219232645085334818050361332102516938801171463075787367394740839456248401990402635284136454511886761745215805435816012997343231796327363292267406942377646326643610686933895709350113534993238000069415071988189170044944771357499156055665919415638490691617276916107805037546485227194815760134494662525174842084715179383827189644365370016079576834230663541848587819791338234006465568408743058360620258816711205839857469941677075913667085870704963057597340881227079706153768483696834218239015835791520156494957699908438037197695694362986208086756452245378525569550000022946816974374904343155553390504632356678900152419548306615037454944577735286345266039458337346669808854403799218587742645071072155650531185735583523774218437931508540735008451733442441596820585036261817017104077604069766034312999695953318752833438382916549617156901824256442242536982753640476650133697576612912046834284035955009063313973345304421675798436848403194551444628743597447336407671930186991122811375709718444253700942846361117096915427659817182725229397281793002939148785818693813544984292893039752858625242221763400210178943800852783493422919420738938924722781421568
  · have hl : 1542 ≤ Nat.log 10 (648 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_675 : tooDense 675 := by
  apply twentyElim 675 168 1899 6427254802957606592068169057141918928560190308989843615159679754539680027207404405836552080945471513348869582315648739248028903682233313366740363831304387568194982136762528581466596005832505655643306257078712400284041498163342301637463527098423411725857903585122178592711947801354105886320203557714779903909778072653937588656109913491805450333205562482390952790148519263376793222063233190471449020022821960503655350215273903768759824239178242842866536857369281084757713936467262830882853635938408136719793573474801533106924252978623344989469081641257074673008643488299358114564094151859497039722843446561494099084594582276043694243538144937838695276121784684971009399875788164641037720930440385040532282938304355535306737219688001277518031214408180337887557199503095566784278754786079691371794570958917705639982688744262221993108979964465786035441505665927281006596779037551884883975608109464700594581605654098340979338030105033382081724860361263016840476975325747871534753474040130949587242935976671357501643187546802533644156733492536751970812403025285227530431870216435748866062174549617557065615558508932489561122075868641001015369942875562424646670942500775323735727586413581027212983126521654819849654006399737064984350149700394710644672732496165909642574225278885036617426262299967775187294611584872194303268836276216333902816618979866238680285804093177423986688
  · have hl : 1618 ≤ Nat.log 10 (675 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_738 : tooDense 738 := by
  apply twentyElim 738 182 1855 10347222213577266258901858785500285591166422044092334856958016568483375883705481630891680143051620744112781987440963234584155327818203678376867632939872037121329659029726554596114981135796660514451382128188618182476974773319422708619073488135487918957069168219406804066748859414682710307560260509982874437193669375016473495839691359815269994959577572002507764754858854786116578474104591935433049520788683461731833416804645911129080280811629441826657252124970777325325232005062193080971461654434376026950254585342390359778179697771423521426926833483126607890305503467876620670652073556543227824529482811091197434086760839906949504222868830954949218307048610731044104863776402795055181473240240425319894649865260153473086516588109971995119782350155097441550797251842020785197545222116040858285274017910344082733262432242582693658732914075195409229874043567552742172529449663160601134443084574659878348875584136309384040355782080373612246785383037814197344389994379784444547930632218993319931034095051988262247893804087830372723076645417176650044335536220448229469592561975441443024158591322711485631572291236841152544987201900044111965093368819840014211426176982493005385258059531975138771957705203574910957741414693546264086191966104500590375677442575854154248028786821979243867468429829847108009770262688395076673107352981905626487734929648282640689739441345585929053648553994870507399431941377505608563181699494309436190588454645704026793820936175126791392644745149596856301476379336237742608950458569490604217084410569115036188946726912
  · have hl : 1797 ≤ Nat.log 10 (738 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_783 : tooDense 783 := by
  apply twentyElim 783 194 1803 1133699303271770161508298999594019231711604200504255733888052495088928291252818397052976610444546447731573573590841499123529939849809121456179711950797361297320493048615312380237968219148080204770836247911227106901719028541872221675542483552404771832192058981866567453175452860371447999273035562317809239113199130350353024672084029374590717039150654503826100150512930748205604379520771289418333039159755005909643724303541354906554528563788623355771846209092797799579391157498370688657514804691483209703873656847162846349238860964029587191174674490739664753270384273084817426335962331789997032531226505502164003637240570084734672710504268650142464451491681170950590360281857334551425754558402006540193501600518039146496219484820953066106482133619274515205834065873937543715140102509749196641816772365584517917397283718444164141926489762040241276436921802474583825859212112362588360642219848383106650569327035222594832831618478945640610837736654178932778325701262706681797393189582774374339379517940508720761705877869643655278053999581584117397246176315567041718698942639681490445065386779175201912137881617812072337488754468863299216055055352400814232690978093896924596358741969479207469324816704038352132119001061448878049394499536745043554435668383965073384280734702228730939263681741459007281234392816919423275802366281595852662707288849657269817109011007135602492503127170149726244508636647500906566509025704862275614475374771977420677335118480727310216996797403391473767459802137343310672673107499334873694828547917263723744052642988594606717189193992144745149941014059346474525685688539581307741250934226953798204546143623716383125726553209659474313216
  · have hl : 1927 ≤ Nat.log 10 (783 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_801 : tooDense 801 := by
  apply twentyElim 801 199 1787 1033876077136161451832025557779416302752607635047673374291956046362078832803466716207977786222344102967259361435438415080237378378109691011857447789478545199470203172242753529109470487233207174188552467343470679214496227525785217648972140063442091256261710569055240901252330683114524150774607389603186343553815587856392042321052030803940879130893859857840763764632649098446665363284466274283810408629300128216058796327903321431940756484086740598839346023918742625640560858647841096987546956384830218456723828656072086390506128922741518182408403014254583620735066176949169773056038426915863607790657402361094428200463550483885559696726122270359650884005275048109265054856789512952739998882356290046028143245551452452398547412932542503480703928034811392094255653219920200392846399540212058008692815180172346513058450533324359060156016373866317478401426463484911325528237815936459625731052090505204560339381816582452223183891013636536532915284082211001250092510396894632478330671854258620717385010872458917823248010690276549467875939184455093070620514676834563995042585471664119498158820551895506022936321033419586491393330546700725081262489887156583075683734526857341530075944395050889266017978723678331586257933524997269189403870268890264711537439811771547602334892665433866258866910185914960582467202737584441768951985769867044990344146447297893098597716536272446496693275250309534554188873359833215142419233375317025741474410792429462672157074779060041277872145627820087942854070688595126082563957331974762936308860177460800381081555770731153472316528165320304333121622305851846484448651451927074689518435194910716872809197877456001478410462939868459815598274577623908440113028961519632873990571943788544
  · have hl : 1979 ≤ Nat.log 10 (801 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_972 : tooDense 972 := by
  apply twentyElim 972 240 1519 8729321125172242559334290498453196824968603382739256751256719038129266241883592390778918474492886624584765424334648807505477047627797631742901959348488870090019660136652563441054531067205548406160922533270059684116745422652994131649670615264933689654545676708010073574242402786479973874013677824949574376935541371316204232365377356950802232283394547960707170010175656161314854234483736093435885938670127686863965475978136084714313224614536683456688758830397342543178260885550054844669570550298789348788955570761584964403158913572229566706134917093296156664066102412936143762526735555100660895050629314310381139837907621166103457903194614139035036346653112795069480870942761511274118489733451152975776513979082083159903137868313717804700484017789823751296444831652323660632439732118627143432986517893301519579955150289789797008800015727818438383820685151961836495668589955412112281870358660318268314513548836421089788360358138467790061987871173749371986456916555896901558150427723265488377305249832644157065440857998562254639373221112000459489867605021210345909993526369501300181507770308452218868716154821730279819810933874596572481526342502751823340452702535194238270299459743104946978063188221724392563145286119770960248491051333112800225698208210218693234912508484500569597884186507234308881661832312706652317543139928636952604942975390789256648313423897262083211171110210613095078399867052237385763282613050247551342523277041435478961959099632397680776180506212718723588883039144591076775063103858055700941475630747891754779723624130298214029444865337206235224240365747455368971918183917654952950720177790460865016933601219060014078520541670028296633160924673766697882451322410814259649939529830435145884489090494221370240065561840683734357559754343150557371092370738958732226361635933825652376516265117495482194790417987043746915805365901098985282787602995418109434491682823682231268645290239723970735499085508151993091038403734202455666006039278199088780188583334548450971789933015755768196199556654127022199589335331496565101768063022633000861965717632550973596024413988048467668742858946247001062965901243502034729769622275789209873043627891620597078514068892490894671872
  · have hl : 2483 ≤ Nat.log 10 (972 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_981 : tooDense 981 := by
  apply twentyElim 981 243 1499 42478497250739880762856563187083008436878998262580590675518018916308812883847888319257612211159216609785831803004441019925532766645028600112467029911594671506374404279867870998761791711332258347378713657387724462956223723983943826567789769251499703516735832563437421205022376362135664555116568764492608986978987800612600456470762870684825095177528378377234359229421313708957625665683255164475774626414089396623714426393488048131427680571620871301001934942726872988776772724055395335842861699332145537299460724070475887940702290340572551862487126490681478292126685586625818867630006482529301548913306166127104095807870156658469765471449185790501888319887910647073313458492795861058688831140726577070678935009441596834078387351339149367340998852061548723385670093926376712105424121425283508619620751802892073980855633143533956609027335368609290094013958297371914221428161375453679388512835598158954068210641855082729951740419732362003245543592099657972638549539490418231622430988483571099430630061504125473395078219648951066063864776367725895384366632756694242045525620409358985233035521699560834765765362799867034502569923859401918953407371451374970681752326893008370485485524682765620682345576711065202959865090165812548890149731316914572663940981673171838256536325471614961810565250667043208302603745881561217041454308688792799612110125236139629023110049292848577265651213539900270983015022603027338311319051267422969714579713290469567343265349386961732371101104868753935425628334344567543637635408411747388896413788404719489713690943340693541322831641822346870607330786730936920352110127118457396467493358870274150449067922324383790865688620256519419215692363328396948418483289488546638378207080353565602214442223251506639335299516038234528091305404895761053023074914581952691413758834583761374965392998728903964036263677367912433843220243433169886615814677574554949403508501743995605804877940821516538251946816850410677795297911274432803085482876630274815035078695242023548154374871663477074418719041543876321913648988690115244824156560522311182262013477191642626025235134161629464647855962230023883191794922534247542277213285013438347206861440376878121851877870525204628303765044795532069581816332288
  · have hl : 2510 ≤ Nat.log 10 (981 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1080 : tooDense 1080 := by
  apply twentyElim 1080 268 1295 24578912665981336732252816777262085095679631018956687111030527084146497171946228867240160326232366566288959610558138012473337693410914381738382644801840950183961406578235346460639464549906103682456204497094624330554673657030979295756726374121731780700241435841879654558856456447099849922950436685995723461184557095523042345254022515850449515819210781886013170146709479787234757686278430484567922370559998026591873257785922909399545389997993270816293330825819079983655540559255870353175551910132192059793694100425908640802578734874036844202643542780295942291674436335288004303588391876508265655969066739848140437881144507081144694975548878985287962899864886472462956584024387672928804708870847524124405700406850902981355807053492055937440948156632390821560627769204158982752164609219015040065441252809587576758018547378767584935822968839113435918787534570739601439564671440813280585998810486714319889500224903964091369375796804332933057666012150990752869715139009146787488269436546837015818599359248151244848674441628019814382179806087346199938683259647870033888881130503306497752660659335511687208296146387709525462512906535099247172072347945683200868449163622971089030143817369878273446897668822234560488882338708510993830712795752566411019110278847879549607177819665837916151057009209523365084558849079792103281405932413590135672063881411803639898225451626406481999390522287784838552934179308099331204165099571735552415189624917735505633084910418120028183988206148661894572766437990586429012368321282808505734450746692712370581567331712096694337581678114253901476209340324401797683062257376953619294047384621655798209361244720863186786763387084660963434426133068671720847032243854589497101931867188674146383244852782606503688969392001454708220503992063594924647229874373980293785726574494286313543740614300582603508481216323672793680601410738887007527956466344507913902125145394179723080858938887310617501128027353742655312846188403962607766245502664451708498035752099084165191982043473806418067833759859455698747940483404407156249645569764594670657733050970012725385950107764805697071995351145821793281928372946489896150651240172332753191675061286841180565032756597795742085902748530348786592581218669522412590827046834303608020520093661660938119785666216157646073076535055157478486418523634388163518864605225472806850947689422203192144987026284194401237698389941467369959571062407618904100367352786352923229787260576046684681849438691188646853281685278945252587905216718403528556544
  · have hl : 2808 ≤ Nat.log 10 (1080 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1089 : tooDense 1089 := by
  apply twentyElim 1089 269 1267 215113929205459047081343583908257542784729758216242843210104016323843991107845155494344397191511269527467017483347974026793495555745417299864108750035049568603740437507406911291688748716211500925012314342259767425921560086967957188820106795336970433927166647004362583256692706010285128743658142580520429109928453916542625335213088150507250147292947607025370091753410237030530345947546540996617122430246439650708679763960488735774148220069104130445391099529373971512203860256010038004151879905788886094192963282586199143794681407101137772164049145170038816971885956210420277073027927812093233744308249344739738993589863918058764597059885589905626626157046506643061738282431750978888168710623482652865590975951380150297078741147891770581462700807526157816145092158617121439696253096356801062699296453222158649299312903354748747209174990871468452583670468569320787366973423175664761343118759189230271852194161627368623183722651718148282219039671058266648020683455400187453066414598269683122983577074549055933317143531995978877273020754932279419367487858053124609630573113740894432586673667937899285398647334089462284570138147699168978527974050057486832606426755340470704524613736720322532002036261146297402882393527280887902661365159243847632215657009526646120879344011385379707703940870053400215305726197495749513592956877278053472984214675022148693958389302442021793679098144058788621984716651573141926941104961064875841217877953499074688747422135751189618706852486063621885160688022311945717883365391118261396105415022831076543495438960742359552076350837226229463821188894335864911447312740527842697851706477071427909143935941440050350318481739801229129648679853472502449325304081196459049560693684321690147795240688956825542064425526411960571838751056791329752052544541595725120080088685662248534442425191199815086232524068510889422136851629106780431676823650141448193061663527801008800464684162877033355776028166109539889282067685729418907785327355256667741673788140879785066353440469426022580137048815669032402918349698226390341285603496780987217896432484179316260589205440864100642072698289065048520627083618636481324996679760752349430480751860801947079191789997749988082237486264236364979268640128371727313567841032765492874340698963339618712496554404788958269343541233489707786989591169391915066551006274222593092788893197838781598193194110883191139700121493045968740545210795644925326344567547717191389199800689965690690559817671214692568807819423148424245735737758737205602624991835531685882065826357444608
  · have hl : 2836 ≤ Nat.log 10 (1089 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1188 : tooDense 1188 := by
  apply twentyElim 1188 294 1031 86614942373797237921430201684916060466118731533912015373192772466610238877126002238216140195890289129541416340270354679734162061217374712911324541106365595939515278821140466294078940451807909011419647880551166352351552360747439782845124267325902321112030140888643016094480915161563065242507417819367818886433688867596527984724083971139413857523437615950865854124882569417945853589379746066923807442872057297347201664350138000139751181103316642835890816684443779242958701278516758238350277091244702493041787895394782299816453629786038824110222242017176404972295836657088740005353903445814712871699585460289784232318295901702492675185728910833993676004359391450488747528540968347746583449488648322181173742151263493162240806611319637641605425760677727617744167099381768753277041042916966105388258457959249394859106766240088399265735824126496107193303185103571438898537163981641260656950414174728754613132151433705415558012970568436731923834764291131144687747725989673504964661425764614055238522532093945719515832763311627715459521967475227235738921923270722908864667096511142253487011843430788290476631184281554839927353983500413353269878667426594155782276769180501882494294551990237320079689239445721860726477125164799153326196690886146827542356376120221334367971478339041317942251686644150802060029704501026103301761203395946261672308490193700156490541583263640117838257033916464440435846549819961682323218819632612245196811919328648264650387119822384610392402988978840028416147054902714154028168602534570570949616984767491572714111092515005546314379150625862631445026767651694358723262984203848680928380024117393693635216485986132674277644123778967171324632551685389941694467285850162153746956612036497193421903832177046057532045038090994903554707015565954909689363644194191645758047753869751767301207487890783851382962636191930355094879556070688965908160095651833863768603218824101177881510211301466828669310583866941380576151386411363058026460071411645100856496739721931592650325448453220726105917771235487141329033466363446527347652337973751593024289522330797100397825588095861744281847507473933482514600019406380119133477382703305376628041603218129703552654620912319184096547093863685582218660853268427882669908578262721220855973114604354064442631973816517039691720584202616098366237452282900230278612543552335144790191849930531392935811748744494334742743325157577297609153760146981729122173897406219113909197387488578729699670331480555246957205462669394702845081992235165012681964764137712778893336763684147750543139602165558679230859379446909484561890391962281036368783302296533836649679518116994083139138208903425780486891335802225690800931634175501938901351053976393026341115078540726648981159366869083151376443472490838355903835730832181477640732749528474073526065388006408058347378027003904
  · have hl : 3138 ≤ Nat.log 10 (1188 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1215 : tooDense 1215 := by
  apply twentyElim 1215 301 947 7522791709903812418940829201655083678002323953587516347168719127289855710124034543021852251892207612725681660614206633458386553192002826445657954194601187593401827977913182624963120804261434873663981163150212210686499580299414758266174175170436186817076413004852135030653765570810229596144477258321044517473459385275806002574941062834732603514819764278527133221574393731739194912146936112191290042736018556894276390704105543739016353758461178835378370701905266452032269520456354202205005099238729879316697178083033248093147825630402590768440310958911112854067321801731223082897590697744121950339274569567421870037825800792701766872449022424788038451430702722654239666909365386567114471765124388904154152555868372660373902512471935530827412615524297104734989760524114163970003774634495021089120320600502871541293888388734859693492190124787089125108582566483433536867171357336535806290136450750385800837720996840163939331396452173699658308762639330864868495096190883597266742767359135767114257471047125753740197033410841820450965051005054878088654233503358639727409651062543870674682708525802876416404964163103398671109508758151819599786538798106339952858714631054060984970426013240712828205873610205468701158861591898132474729428824886220462784223433779715509293088086060710747821719434537294465308080234953980739081032660453072453259166696008128299054667725202175220293787982803652837162907587168533008626840797313544792359802921313489755604383234335368897839900776863178441317354071822838745474444630471159237521473527705444795619250255584744367997087299001465781984487701017671701729561859780035737305541901816906152123709955516983587681462031709590770995251765645907851790422310794679657920276896765127512537970777619477329222196787810314152906501268972405968911566104730704662605681698578777646426137249357986102331952499068814739653491320598848285603615688198692741917177061775723434115431127975374377635235739003078625923251667732734664487314761049082769004168698211356970934993543904396833917014269921165085597728917703742340324420323404397327659272289898700215616597883008829258266002398503433704749549627163945236066514152950768247850771345140098124907324573856190389217281887361045930023637606448350858550307412828233787152214890989465158317464544832641722857024517966031833073735196991840114720982229472037880726046064071278322660494648848358130255622051677374403420007024076367921529417457224298043233669640989742257521420235725086376928646700823810584373634813272704578162621029738763627731068793439427863290075562416301495104720115196127971264329363637939878468708788651415318660886211668367649546388451235651087077657195333626977068865691966584393988661822114133657655530531650103820673003481921615620015169174793667173278947790005621477450013745209955739660456616949376727377208828058592088298251625441249898414519496758933747523655545763682892646764436718746599424
  · have hl : 3222 ≤ Nat.log 10 (1215 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1260 : tooDense 1260 := by
  apply twentyElim 1260 314 831 1620151411664759030623416995592540841079984202669986248307875397363581703440142151374642500944889145781602433958977715644741116369091595827642275248099777163727908722784508588029471985041014098043204430227679905343018976528553667451979216511338248997855266322652396047248015300547464343220098111228500958335871793388963679318271393567625384969628562412145129290014975199163258220032556374320080814620477488649060432370018765168645143767080681967434430801949304656857919453273935114389570244579578499912169961379772801754179226642035046529769887592717579923634681425885183710646165154944336739609179130713403094462606935409039324699228281214863388025075227524927380200857317326608484072826527082708453907357225701639031652572026874288697767100834454203712912170699546016714125666731275294134269779399659911646705823068045486621209997649500696409497002348008920717729727764141381684334281821924955914003100525173946954060636660957990443109568617700907511544092351259111844512692918463823941601431088019723041392287171959094567908179970381774542017495481366352229456816589798602141727609982755483741076537478802952338696155684194372019743666683145300498151931421452130342072391401330602147537234526263197427464806602806503500177690415025467943763478211288353150785186056595892349893471712081558594501016141883586172651193013252639423529165992951476982858780221358982752266450215812157151962975978066080664386638963859479430918657778123651011013283210662873033688279929711810171246996496382287340860539676528260358427797310651863550238485460660947496141499050267260981500910307056963149000211552518404222801785542055219846302751588599146208251454130396704036116164796546563689109552286307283330230067670979158846767527811833054349102552122341958739087922654589150315723044929551170381024058610324591019311053272464071046962777494797019465234587526547296249179554374921819035994783408327295341593090904605748729866681875853052222176446319973903962701378800754367742293579667393749877516215269189670176278783878721873254555075411339307341591158613720405975746459601123038204785630468405622340286138971706136027520085578861650059724872651605849937005354422859514711024553138702553408746518264573142796296748020096115788655909155561983376691886879285352485473353040976090802209214128481728653998631786489999743556369978066389502615132759535989059838372264197124919390001561813388780368303006874982403661861479995008248377552543716780513198852929871735964196286152160176694606350887941529112244585822913436464659805924724665828525833831512628825629847477902870668897793134004848468557667084486344027822186547442917992837496987540457425085002654144356859975816192450616516788309311742532342768355229923398727846309907371748319427226538078680071601188921599590906247605447524659303229990464579590001132176017702427282297075368744852020659590483364265076947970729567999817522132529579291797069222039471165614057255630984263464699251926372905612084133463934755575126445245489601935466818844983329945191983772290752791504224256
  · have hl : 3361 ≤ Nat.log 10 (1260 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1332 : tooDense 1332 := by
  apply twentyElim 1332 331 623 1856066924515135126121743409726907353832569918454220367532705203036632807867928906511642264266835318596566804505974303777305105562314669160959732997656199471632744229290173670287402101244131880393946457436684952754610109004574419663620561857069587317361805337561036841708047888087423938285273460783598934595368508887940312738584981905971249237721449176401352250214649749361165599291987215896113854090326594325172519571073239958701241024415191267421329349841715296051337824814825785219863974282895269626791459654708850886173373271307974171852448747994926137324899792401138585129398275333688869747870306466607233028868065472995731687404459352085167147763852473196254991098509535461365047020896336639647432275611086781781944802020520332425521663898765773029312335943341596991596701900376416977757273302104632095137065890892731962682136536040940790273818721289814362038455510009695418194421274456370030353035854885215116899477655342129198330579909877416884922897125340172293281042070805051692165222727575747476266773520092056391714583728325050951529048013745685973168743320735250163628007024508063973261971507747826035973320378732773119499314616811692418584888816705978038341653559510918528472741598240743164041784976024433472234932777584127983115895300165521196720885390331638308080355409179529419372573473241736555196171951719620872187840170803984607262774150437466922169026003523961779108280486339275281904481119988999131847388460953128802058100942652965135451286913115108238867515332598292284545678386743000623277139496137285829690188829567924596628367558335462188505706604403943201117314750004613075244371057946478013666249792750077362403370048429125898014937306188048220137861612928979683952532181052925963812475273100897901159779953110491680032726391700816838540708935221831995285401250239427790960715854205287799588612015928866571920865838649600167664219307124986014705154791501708062210547464943991434745769189606617802362620343416083185132837562271065730719888887911955996911632578887542859916794792814572445826310311965824351323312417658264867303593055980746407809647812811648498025113914796528446122313079381884940731883256785106888958099938290585838432178281406155995166782184882905610559066761870147084124293864758914008554933514408198725508661134263723531998959684736394147414323796742802300566436703697237988078345291920315795030373092871566743248407924431283144069401517457158332996627726662784811507533980708209441739717813633111407450774741550465116444655256957930363681201216776062201963679049420629975385288280251063881213286739128341427435565589698406001853715608734242793964517546929719044967277990426459319500897218356537139978383572786607534032748641625150966609734681659497230142736240064498212745931939900740815416349941413327117792404843302819696179739696822636559451953305760368558956307533038525354670770079215111484017297332523473038148259092089445855929488013666081115510507210669016337970526629015890379682014641386759081825381517377023165884598561144058529387630279795891509974337696502945233930526401578754822822312049324111395777004427354447867960416779057381089532129092124434694377178807505800614991046671399443445301138210260728817771077679052698215160977385828233577729065027980603556334927872
  · have hl : 3585 ≤ Nat.log 10 (1332 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1395 : tooDense 1395 := by
  apply twentyElim 1395 347 427 8409123455881303882829941308719265018303456495703530858088257130597768567274298618329092234865366867839456772486145738777897562458928822601216817001463860167399192996086163459495214398261475180438867587138064108647367490024282697721216929529113148995520919834852818255938104263821601414258644511580855265812267651457689384468163612887572095924503529246229100320253835541024740777150970408617040228647957628900669538444143822535351772531891316944550262983644250475879968670602527258539341595134477372527276731298638170551083799841935649044326159762264731179210307299521373827318547957252271727631172875499879067415992322935747140704446851347903065813114559175910498797856462579523468893173022643017444535971941549754493830224476215622253819005281368060188315041216134379684198103337888646406489110187169638807380100164939785893112331227595776252828691057401865476992574764905308339728999944369913962465572628834193789128769025326572758300969995292289342448558524706931220727626985777755186833038358324833993833980120834038542524773714416524931232735417532753832910669353815267873764952209391266757815134341628963760898957200673938666051476465534852928844400440914715124233195502099647906675395387353819218016587728345683026039971984975186911645211772529562122742069815043682143021196025148830579243215831033384157058352678941655300367663594374699229913411839706124331423791285322849892105811387168404572938481272210341924364530363381097204392524678895165867336582738559762570538011128549953720412586214007263895317570436358121566116795520519493825308960224864848162535653616968925729771804024463509042965912149279646991335066186954401238885096444179670087772661948877913569516809870748931845821082120343007269103810649875429152069029838620269865753712915486011830400992148794267846105693202441515794316176064492371535603199675916710553638738632101557982023615704274333956830443682869082699823752611139159397315116458039474252511389388514855410679826894586191667431205854719926225881570552368534579883038164806670874145199996273462864311465603436256754170536052239596504410397694444470558072944117243456438664286128889212081123072084072935324982615545695814083827235397899320940039872883938806804145676525186518924140447053884620522050369827291972761040743813897263225460670004504437867228872505786573203675562538377211347477355174556988414090369166535079621191489410712039609548233857134089873564227744104551634787482439371397984423091381490984123299970696565959690601497385704273625284304978778383899890423465931761575172412719354905131253994643693461694261110424753486058022845651479610348126207396235693666941906439677430077078379935480028658382808091865089211407634781235611152366105256114242297191528969951978833377280565150271216033904264660879449274275549204211791216991324214715558158803238396969957492498515725892859330535904519793155081389828454095629031618755358211295282884502152454432432983578415702439455829084070388829594680430829254600025890803692593631534416085033733326420262858706742475266266232059836059598352417283335715771976671154331949283779926338249222285856280298336267047468458073927791989489306575237350594071009395870209319391381484014400944801551785901227183837193794017609730953835096413325281843344736060125498557883653101585803720554554706627083867904500025344729748900547412527164676360030162152581006314598049453069354169678648905543477448412240843036961652208318060568151151465201664
  · have hl : 3782 ≤ Nat.log 10 (1395 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1413 : tooDense 1413 := by
  apply twentyElim 1413 351 371 191654629328252417170982202620089561707488394716142292596180918550758603118806422672447377484158211134966707500696049197602809638855234050633411516792958041468610319841949454199547506282005419622085868506500617027479945547533895269373969806800434535519347369179259303832598356274993904596273322058990154332642172981348268120600475850963191816287181140478618164108953719789992059397904104390302657966436636438306247141381992743498117670596923687652713710677107906347379545554616444123512184117348003234659743356199073567631093960130049931673524933568464220966574513512759399571898764492258208304340959393636712888609786037943258528025912198068906458251606843169324193851691388980558042075299269263409785282890736928129380551407096418625896517135338784079319844076796244088237473280187165127705403242680919740604372868698876778121680152038639386947381911797854376032590672876584804031067112068971610546381512617786914971023636258258510934035708229120459844845365907490296062952377757356380725702399169759713089721766532281001185390030316348999726829294181085975739758862725192621581145826139560677984436326521684916550877363945343930660685994769171307790636807110736351984145969613920618099175987257173103341768423778052104752834339141057061412214881216412631559870974714312430360671176240194175052735669244626680026874881230937972326371405350507614068480598123272669873461492430927680873595226908428902718981811068077868878375456897902829557039637854859329006861296954293234239931375002163068395322406300797917996933768113330356421215661919657883029719821980591104753395214998095658079828997093565750404759259964108991673230371939629956632912612484174392008596448210598056877030176851588452408688901380034990399701030698145457611526012735837778034102738952496125630915218797412523985385115326161151567024716202554689784901081138010972977395600051287019941432550323206173985522256243931968955955694171270346329084192811978436346364917730585493727181432052653663708986858222580342063159647902857048858546527240476091862699868980192194474232522547737647568114261625359547490102805291393887502945215742199705489915440331317223399325858184571001779812928002756978767260092329859314737627662678851283355690530618937585938982796386539039012749524441983831066813763165285791188461709764584834872288725426911781680464584760597173581733944325905055251705971830185030732515129662875300912526889290229682419096274393894690770552830728672021343423422756759048492486614657408766514956861205356841859187239113931414211793424656224705279480057531110030752547829566152531654288901663709203262938949064607237387164010404495283889837174945934513989353025049147357436264063608553952297151939372058180855526630193311772303970107060176086021776802999488215791157213263225785353477884607630396860051872232021711081834057655660112053761758068596139273292016859754939738661897822814122719000389166167372796052182094498124679088772297419166901321249228090292083243760383389873827408426415845291120227545848200777319019109845202906188582510914643234230891865327784189103718287068077274389734978472696398745919952144204276659645911209242215513865647499990146083129508333786269128818781351141893624696703211551446565277428613650051438417851019683176651034925674028501456595777220964729973122983272912539993334853006065242287332908025804059243208570858649487003945970400111492298367515531468717309285573942943650399929243623496722375412700609276573868997342696983760614264030722784057333860143109492441088
  · have hl : 3839 ≤ Nat.log 10 (1413 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1503 : tooDense 1503 := by
  apply twentyElim 1503 374 67 11323287473072153305999783228082631975695781952194910577093696086485545305708630698831774528300767852736475641490422813563559911374971163844046345378901474849611108502351053382586463408434165856281115587624401546115911009979090468836581683361991749497764975135042094240279701518954417951142920423941017981343162548361556328228807579524436024323718804347999829693790617155195844718825015077760619562020698606380839377673312665220021765830283841080132556627024400662480414645132720686116661972441695752763823638396558956673498643949977072098904730773516133111439689236075744523856386232591392158893291745072346545971741717505763838540857434790776943377352093444066945021733511210125290836065338752731588004872677800228985234448619066727742047764544945696998611315656831667322734824379077541900737774281224040296198042317977972600442729958698148209664293606777493045975708997123705401825796431193268901071610602940624569589597537436330488545773599665526823072361093852422346467641425114199092095622377359257680846684034290523542859487669445764936023083758467497455171053898456189119806301097503515466574974108210887264677261713712461339697924190453684154203479353944277498070981080482434414404736761129565634884483343763498468512199607374752374351659819400794067022530956831298169660969843118366668181221471082009276953303714387502084105435324910816385561304974504757837027580973661862500103024884895714233612855090679038123500241424021720625379663683961700372954061046231456476755651518595762602122876961279328623202815557060405563215094523561613564368510927398591297564709531254617717047793921619442380721249488464850556593286471875734314534711256820664533323032591212459217142224075963096769896817679054421572379128616181710153607788701121349947369591168594498489995351296950627190777273346487325842161392962411410914038854304876268589998505556379955283211877899971738766145867890303857870624810398276901227869633108292409976095437664599065122026780074711466593732430379641375985313855037715521330495365085879981140582647043714062477732101818302979935975225801917315775880460741139211042250012190774012028931030537948339505640634409582860702369508437035709371662688921780738031121946380690616889814623488219994090627753816471088738412250990784890258376943219368659845550034636093434499794661878987996300672250101307258141795636456364450906923503918472779411646466310095520646405298195662642973621335677726853696690889500728823662221749182154306601707895640873478860758670304175611821463888581677425598478657244913143210564804375003328705803519213377622299165363165882147803627696356382213551243404179728150772862047773632048098430468339332770456138445912044529967640194815042223904473269807295566405075333603507328300187197991537683332481244889082100961502595603632470514570357811744237314752162895921752502089587629933761498321768453999314500548242220518018656211493130635270579970644534527033584460420339396676686780826778453665405212031557512698133894348031484727447068242467126301713758699547767539295496098805997074576811297765902813362136195011113649744275007355628681400899281747566297023300661438585045739224255621329987941019845841938352245807188023315137137094963880132849690236667895900859559130888216733449892257315224391393566062958635002642874616945010913523441001439972849508461644868314716864483682540076190582677808020587305924397343428394769178747303997449699020338688570481128417484223268571409779373927156139923519965918649066487381094614508937890951610775847764699751842684768874529765923466938801760505588856940090826467850334609891398946553185235854449343455688019763427991124194433830271281877187605271812959590395206064710235607465153603954915515409012286930373126941959513539492994437475322288779178970437132921858219311104
  · have hl : 4124 ≤ Nat.log 10 (1503 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem twenty_378 : tooDense 378 := by
  apply twentyElim 378 93 1823 91429899751371561154063120317178414569070875425850110282582561760210178996938412846014383003710897379924686755844565305858558250110413829244777637522231206407566193718353216841697673864070745695634577487019243619543396060868422233178540719548948729749664487084243649309780337338567592578803676086649228160043579381404828731652128663096940159588258249360301929940598373113337387569550990637336456434865505752340164191681864361559781475006645778278628168709944790381098594334574660171443742617364879960999918852225744575823173223723232952030622209998368656785343353923666680781364285014059573072463615316592331814842923193583048230992005300224
  · have hl : 811 ≤ Nat.log 10 (378 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_405 : tooDense 405 := by
  apply twentyElim 405 100 1859 3956264168711151077040051036275695540441832032473992711872834659228176897258327355337271434393123877871489549008912283425023210747434123232534308389713407469806377953407029747321406204221215151276228041503124172528104548583712516482056982175589515091962456318538143822759257855212212394940998858858448111743252753097703423293092932399139306378765741407682050501649535468379254031286213902096048814799307922869514739230563792451341555756462714044692325818849005626551534536245191296196806495533923039612554868525652805515957308947114172318815491275096628095839690902940369184288003526684673072832907018619922456052335308484754326776460122783244285224349788901910453949759832119346192530748832732233596928
  · have hl : 881 ≤ Nat.log 10 (405 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_504 : tooDense 504 := by
  apply twentyElim 504 124 1935 149529182045653368519663973645867524453297614045029790464227619710024996762286646708850880587969350474159911489177381671945432441249877727889447036173134239372813412954760804073022209117235753782682340421917091234993497883630988661570180812799355513784803409641704268353975034442725786479854260324964200697489886294825601855640378860018852066956822463944542674208259593151483029018290792180093612263966085613173462741168929525621086858936741933717431300299398137444292233308861282012312663478534968412635250275047628427164064125242911896710498893642560752686270269640251513351542267638747050402677533453246700618490231833268817878924581516561656167892099255162336764873453862026464573587661417301333496485864583642381002489466935472296064398696998237583597885065350213361757001424842712875478562099593723775992581219364299475478649049641745345721014401977085870092912420729878607346777472810551125106174320517121465212866350237922982100992
  · have hl : 1144 ≤ Nat.log 10 (504 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_522 : tooDense 522 := by
  apply twentyElim 522 128 1935 92056612390185326847775215636825909987514075475053651213659884006144400193616279957985376259177925133864053004595236889043989935920918346316456551575189703047420036383701180711213585834701476362303174233725798876146989957332188677121377259191614688722732059906355359578592684770364809453250753614634894059314989212848753970171267367478607709994477793618077378573444517774063321225507843635327169196717651033170576946525660459769974268005402677592903685826520497439315467945945972423897369607615215558194305330985500856162733032009176712837970292561525435768891910603316739110375737587904219723741210189000856674310461238596758134694950601635249391167126405002293504765790619922457010485779182395196779822102466700551857451607838978320618316056060147284718809502657336936915341631817588837233550846521223571372466932308621591933880591487544595004963529872983451741120959414335576059172625723488014899445815638353662544944507246824842295151603624363763842418358562399982381637245599744
  · have hl : 1193 ≤ Nat.log 10 (522 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_603 : tooDense 603 := by
  apply twentyElim 603 148 1931 5307044138692251190872211055806320950183612417601258623707948993798770604042958280505045884571225871918498565902340236441750727171501923652010761125957457233476859287407754276175700939781849960856678232821972312373210833085285597423078771842414185602063653644276841773346665193333763977423402786202279206917518537780081368472481766723513574990945302884085438637273815911310641898906667640861125967260934527784623962376135133672532655199861377531383024088193835315502599932683795180875666519687521367712515578838125833718557040340242287969018266761295554855650660221369658728809822954240424961698499852350277289890321390374502539310888598460743333792779274457202626115393359772621142842402340841267860703300137560138779130818260210150709513135192636435136911419837897626612632184694249939164865387143843806432287592022233757637444053834430607118189071702320650706760019944749459722141621067019056892247802328067800163218424844781020587153478456001625483741652043606757315718563888086250045241117465046485427857453097746846359160566830224284493758275083190640978698091582176524207972269577955164695351722517680840488429177703253532911366944668913969190443162086529421459590504890050281472
  · have hl : 1416 ≤ Nat.log 10 (603 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_657 : tooDense 657 := by
  apply twentyElim 657 163 1915 477341950326306431614586894765038085107431731256523641679529038715469304716820963151252881665821817452946441737863838048520866564622617554210363184681647002282735609150030112972485636150220826570211319116068783236296333365551264798307651687780223287286834963804122321603883555553835868255603545244346488787691368246287555359710167183137664285811169288713649596695157490286721811986025402909464897136831509474666415353002752158287610785283856612336605147872311479832347453736921726382521372456232607935933929411359435013797149650761663599295192250321479639847391597259317825151614441100873014291515988099906775615952624283923054098012498213546102562748257181857497922724598195566747011323942114520343738474158805200098003079890244289219354387143050013983702797861689540868995865807208668320056602958447819715350057928108874118783349918993440204275936505120971358766468874741618708625853248344657914209562388815196385978927040718887575310221759672735682026850715350536361259777828965835300967151805442278076028408326518325897429778922260385148066308284813684427233766242231003365414297343547320765484918268846500842535568027243686125689924738170704656681195816864201346174904921913144377290743753885603950129126725203503151964502661574533146236486506297207211701277341699549303760652789114333932635396109033283072000673185792
  · have hl : 1567 ≤ Nat.log 10 (657 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_693 : tooDense 693 := by
  apply twentyElim 693 171 1891 6990739298018047898467501005068072648696646412433894933795451906879046555902241829769955144813146887338063492310440997778854489178463782677059583393898837937165026996669768341153856923853791998181623367763527415114415018019027479588757988150390138719042717499629775580350661607092271213143780053246179111071977818885877770657049698767120834619424234025704410414819355941299200561249302516454613854077590874037477310184964241761673161513461612369831459498249057307944700599713329301605963277653913246880569418717520062526414032775217118847625727134773199149327754087714344148407747585812397661362709267084237372064371261985892327678395175556392248948230521996282188244766036358448194630677791941311935252823845000759696205949374400919450323758904061601922961269740187201210597803950357685697332742322951170748386463098175103311523860294301024022278938092264113369439817953386118216240855259537807699793287523205873806868463431901143282081770134655980704042318116102354153555799533249443913076777612090779993368076246616505625079922181836422136022994276826157325311106863460759845100286383794235704961102494539443514843841216604403314996415938538161384319861434022519536494317612549162258205313770286144513375219850586113781579207496426844524917660425490673218584642557163306536618467556899998817020366338407828796026599208025905938174713030252964090176938476368271257230613110962266273014689992537402144067897790562304
  · have hl : 1669 ≤ Nat.log 10 (693 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_729 : tooDense 729 := by
  apply twentyElim 729 180 1859 8366685117340729189958693175536199483672860109032410903807641229444998749423473165118356707207139638090069517832125847643905148541406257191768403402913603306624460945999153884874136279793982522328436826633986838681197482250851446651266668538961331218172799220498668830011508813681934431076332080811178683032313130207354108784860597728538457409280462369434957273495181725397546876983011927118722017409172127156636009673970511323031712649292770060850572935935630590395391669674793176089616561743305728675618266016712139830817212532987005861905027547181299457007678011061335174397057370552103850816618726190748966731086912418622375509784675648057439739315833887945366082351778194972021260549514818440655477605913364100466140445161471841223626986995103641726917431590100519623842929789906609260842464833932221002184150904429164943472859287267440345771173931866982502599918775677466670493837153477490889541812896203612533239813208450827757505451179400547058642130832930157951487885062612945795711976467567303796587287434701831712798730283079016574051867963077232566724953527665489574603046229715266896727260940581559237920174354300099025664441561544458749737653582348911871753352543878279331416719420498052799153062357913708100700524473580354830391697738604408502179556837970015594462650141843891816246062025310240232189903727365063221665975083772715953999027650314085032995741949652280087059505127295088123336550146692891054566718358924080761101337635477704607509046723442325498461664736473962163044986959479259004928
  · have hl : 1772 ≤ Nat.log 10 (729 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_810 : tooDense 810 := by
  apply twentyElim 810 201 1775 2968204385642596528416044499044205914172886388952569211583597084579072109662887285877960889563660330943411499470912931539478672458639324815217010283226995809092539337590528678000913570472596649671127064079699470844596331624913643957248458114817882825488159149250817805308637399217712829471923320626878632596860758425517127419251950210132077026507877621708039489003226141741002736756970299589015359805930143773398484359334520532428263762789312781713758922462280785955524390867509525204092227342933631496341652435902890686596237246700235179595566530773686165814775334408030733020439839462954307756278809600029475089102782159572703124766775090516750483024067243598969665778366867110581570486386585168443611887049249234027714647508385149385986600424257277997875005526592038596439715066254232580520831438925171755544059922051576535996575603440012976666612854235038748298113375559719218108884133004564411485160295826887998260388025182740528924475091012599110826347121139758042796208200096517382373456999637285250099893417521558999951918407940976594902630265198582169248195766085074328790158350046659158075107036729046065668997183321340001044371695098202527298354061120314186934628548404457955916307309119794661051282079590010336430229482389878984824836405072162949592834344937295920404746747526747741328959705302073977494097378838100831853943879799103658157668527887238879188857490899143653616848685828477434578874560800665219126281565162039024401484943503934017126874993826901170186423814017678866714474969252438390067356196613100115808731623051782741289446079354570696793279633205415708750609088060657084510246411793562348598587938839085803439625138582311167920136740054448617856702093336858885386048468077667325980815558207187451904
  · have hl : 2005 ≤ Nat.log 10 (810 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_837 : tooDense 837 := by
  apply twentyElim 837 207 1739 4012408656791810165134574874021175433040468884075314496446495776808215881111210743408627901757953429499617559645609076236968598262004215920701657411160719035091301252406102282784154850971434332116304306969567272381666322216069888179428052981339174167908961726590386996348263175483394624391481646972754573741644008134856920528597655604940210145011040550737982319104178698919998451320859507844888192387953313909223290127988044630250701959261583663999944608255257478651173918441143738272115601463528958290012671132156979892269455925809472540732231056533015880680381451186805272901865373597367319861001649718305925614501080306618330519921864836958522328573897481115700338364802870230213790419198716402220830459654700087058008110936556182755832016073433214891301769070847681302168187969008459416356709404931727328412025934935525496050139826352333547236976083401009155464558839364151117570654526956855994854037172443233290193158335148999033772800913558736676238242160904414972881793737804045774652260547236469194777826029303363289481932492995263905684125827551654833867626371172043118924372819341421033757353820073193431549591198769145617633010992697097905479192574918698216231549172239386296837246258637550771835412466855408270036791332945180313233216313216263728924169315451610521758714363020770476173502579277654917700584768672697830564999953006816159838281251175098614600870406282440303525026036277782805083584446033578457630753415576056828121310376135439281764337723415407399781708662780081673235586879408785009796220809747543465267937987388236660424720986446189799672921904032897834159399584995764158082275295023534530382655435046572372854678061631413031204231318034837294620420329516915929070261799132311213951118370223680936403983031536823649103463752713154853979510000470918315922292374449897835855872
  · have hl : 2084 ≤ Nat.log 10 (837 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_873 : tooDense 873 := by
  apply twentyElim 873 215 1683 3486455098184472013702272031165127885549434830424274223611396584046341016291547616719226939286689817344603476657686821048109441091304392904315704488114346044024329181503353606283368690656069398290165610533187709364185627491722832662475435697558240778711531634818010446196002340937019739057489748003576580813331513408329331822014061708505302248608594586724864011222087450477299916711448822085038545730679044358458063507767613151524664942967911212802526948419229130040807033224322093058386798637048092151822327970408834425666018515602499703157097301585553024524496906021429660047334705057790725275163380885670194262996035635165952407027297579188651297966554377928322009564163544264956494658089331738521754978329449191517840253251626497673682285652755016650774472007685326940916468555924702205560237803695240470004775260455953875423249716751347683404555668650432910142242675715961757303808157601826031866159808532230120526593795950279167507258176742184982372364074730461324651630323742635339253226308753153479644113519116103060421158066842483222640385850676039166289913171936120246066187534901496550401634528615165705029268311573595344945088181364230275533788938633401330170715597646798879047324154140085231824295187885718715445718488820028606548072697029259897160057494966371654093570073970251204927841802243329495473358179347242629922000839813930452949233639584496801097773312383484097967346034199553328657388640610068615297212400518547922229154412594023449022236067977076942275062662027762464520633106569345844445638551034632185643559127576376459379534855706162512409792339273306758061891972813218379356320866357701406977333059945019797512652084515544694104941397368720276025665169751947232190563465345089311817030803711579475026127137413420496771846202398353807157637902219498457981085093541524838961119092477829941884020659630286360748870848184346117575732288579434265249393860818120107482677197668352
  · have hl : 2190 ≤ Nat.log 10 (873 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_900 : tooDense 900 := by
  apply twentyElim 900 224 1647 68912853138167401033178317531710744779819705540899446138007520945279370572780174837087270892704930991106696556754684950394769094713279107340589180652753149755211398125917576950301967952905644427521453724051383549628461283717290254494703981910152506914335916827379565837723238921155154314899969366044272966361131397219223074568514259134385585386828167634383099504798603748894917502480172192056437212441781649027190378979811848945762044245600371001204434547685650833787808214575295293459292470748747276985204069065231809167866407959226167628670689964119057563460802557967080855852210378847088903224031076660404481800259008320720072206518259869479287729043905965687193895359449865681534026534308041171061121098615653511917363519364182556548330647404078422521833178700709254315982223965819629753473714610667222484789932544366639429544234484805044288768703523067171472892335846077678274739262597796507329989668824826779563088476845899345627720101678131384227921367992787179926088597101307872259018131072918909108819965108289699491428379522672806122137867354407703738998430903845171879962112145460011905903167268199472786647435094315184626824656647228399767993553351782175869298127830872016318788827754010358837138345400582147874566136153807686107684855559877133471366123880404536286844701062071296057085131703755413208371806017354342393462642209373681784562135305297556045807324937729015558306881960092616001323860161463232177592149651053935546226419986008002258689692182732902054339535755163866862849410434416804724240404165359302435211954807985184830965435948077655688918451987089924913127940074525557985972781721881923624127473551991520940537413761074677438253269368774108158084139623488829849668064907061842389319423328713689671828885158117671469578273844123472601098433665689832763947507538745943983833754937823117387140950419066775353665936278544950718931045577327805951377991870007327872148620630223983339173921040501644099653111421616385522963287553325948850080031422021632
  · have hl : 2269 ≤ Nat.log 10 (900 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_954 : tooDense 954 := by
  apply twentyElim 954 236 1543 14209592227113785237679890194833033101448449425692982702507841898528110770139040073132989275039233510963931513241825054702234810482768615263277249584020089001441700380158049095446304159645377893193811631793150774989651966829100995228271583321230551863415653818597687529659801995425431188587817926448163720113635300232864795169737277071798813540389215744015524937586874933838101155228493126407294951069763308379780447313075921819052641827789526464743066337438369545945215301081783782993042999878557454373060178658830202035532076692955695776604437521359199876769991423634944131838759323679364426859750899639614983930115245481807537192373528814407026544555803517387757397987560658832493729541157157491181580905292211469598378439071264223990938290753256711833214135558899063498353852514561590598488287581811610002582086840788163904268245004550689902265737706194229756064861937693278417488586500124890237070028746820677971499809832853101889713965749582579030642699620266785346803243901501523462918349818209597664661687926001926950109697988100691621400635549131293450928702286856788771521128796260848243868239754253589904040331641402811174426654429161513242810249696368978553685125693410097510668947846875692542061028043473005210679854511628086938079796080132832076150844375661684948545903862935594690971245880332671669138299492463520701525189735228832588098783540162393495267427918088997079453691774327466143858967819018095133031989811556722531881072807075921716983867254868573422690395849176435715052551041514379381174729913627049585520901407596368089476904173699443972400696133955325469319826133354261377094854568967943735411355852043127680664836250324629503245623805158010364234916392817654491928570074483015712631674321544563606827938391913724601949152719232413814537440352350630213591123967147480819810926554097226829601272199120650587243321693120484654815601413446404421757665885139680436093044134363482236441498810602800123467008533460688664084760359443244307942178864326768764250100597869408743117162822064056084356242475005178416828551815945400192224882780187273301086343637906574492944105371369917517400855140472551855095808
  · have hl : 2430 ≤ Nat.log 10 (954 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_999 : tooDense 999 := by
  apply twentyElim 999 246 1459 3004151496676541100471287299320520100534607778743628186637490876867789237842096412185838207822433407369802728487152918605752960912115711037186161537101393009026133763767308415574347340899341547791735004733341298677061601916925325372234642958220640637335373815216863189238135447928002311646046360262135772913716960660422269719996613618617309241438897124742041330647738148348705751115721184483166264579227925431068248859133071448798665683754977078783583925471971229592197855592470234057803286834716361346416189675350113181462235608839725271527438041051808022131606405420483223768171516315700063767794064842585554726334553489734493424623207007783292582856786555052061532419753758395911524332896741700290904603207362395240994702343645032879324480735985875695100358469325769844270537232590142250269530408128323426162118595456999824893364914713990471843836813411006116579187068580829325179182418205394466607018397509862784175346848335533721480475703992263929807172040184886506994216306460037867511794465444901838396900513656731851267051405821726683141696045760746851269836321830036907317591277761035621332265950630581490337251506964539768276321944646528103807319308541986983996644283830855357073338829449742340451247252947987125013458634205017918402811842272969125830391753932252014479925992659582532855242773407631773901568116440448222209954168495316522714394557649651369254452947418210390955329038787291195804171414779973884078851922380334340262040114899220115922843515890226327074602116028953629465668517967174709893683632007548356589124661111585898627650468907911966275695711552206787004145723738319240401712038044143195354849736334961847855520200079454423343087747900619379284348444196948738394824475454869569214137762620849786339142789309659065808722798848937685557507910149271336191276735067328951514184425594990526489182622124704999869028334936282577509598061289717441060345101067211293107212550482149662561634524586397730034726122128635542520684812383040137067241403489013131711493340260218965302657891454188552976515942369789526340649859818348953329132531493093251905526290524347142811957339384641380822139220247410905194110374018302996510659597348698066321805995796046757879979609159471560456756419610920779880275477898489294648152348142634154722328576
  · have hl : 2564 ≤ Nat.log 10 (999 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1044 : tooDense 1044 := by
  apply twentyElim 1044 258 1367 96399711899900888771302814386132368413557173288776485568832580846021692391657425698278167253036142116696651675495459802686208372287332747929614014207625471779579985665324643135892396987904459933131357069109984181423968602894110251117204269226905434592108437911115039519191578082377100452952399535702010006923936692634847886604035033766914856151984505769854393358705898649339594532118457790001195098497498090588254806352615758308262635284508884177764110401318324438328371546621352364345561550071741652233096533841148105437723025786410407281606719980263200760500391686373806123026014442624725172325990932410909608667133336313577095800987887722598408971497966386299836176066695443461193580808337773075916268780299796282710677611734011451137553764376500210314199938597249768792013079817279019908666126390565622323828276354687405486436190644354228462942487636762235664351330767255949030573599245653057482645188984957024666107118073467859748567669219186266882907741148892517082140295749886725412884663183568022972132532409167778053464963123692823718204684506889097399887548371108931614219146202403702483116504709137244223747154107712158945898753549523283503214593150988174256231259588641929527468529837739989770401688054326698435106132056004438382628528488067434533905728526946664484671113004214528440589539094341515677762700742302462940796976637446227628177045094413756698725231987672848693442742262557691272373034368444310989372913732847297049953704680740018727081864888719988058032049021353604384229444848310196420428375443893886936170555902514696315397365930034195554638376701275415402907351486097575270127851840162040436216324964561013761951797137653271333488924032500737648355883250206910866529110093427650298611691417825514880441987217750788444806805974433195034616028726781842520327666668862441263763172676943964789909447633026873060736280313239095496627359978280644099612629775551751604851414935230171624963567932116400895415707377249459619902704648946782367973984088398767383392496408205618477020809906115578761769329768658722132414096499296178901681370420364266369044132677955332132890078753898259272338431715827544983514310613143934661597505747218895468568731072747885896387967780912623156024333602330722035007571309195559227020775991781801319623500015655680501768615504226182041616793669681154906833850052794713978331161679888923643290337829509168472023218502827718559460753408
  · have hl : 2700 ≤ Nat.log 10 (1044 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1125 : tooDense 1125 := by
  apply twentyElim 1125 280 1187 73260332282531412725429709416714153840316384195422440879493173407993457356159795149980068253566237847622141336562653386741760787597062777523713189012534093710503105898570805137980478582243223571680206942439287534190343481724775489707699671482032948321714539075142327161950964288905687506681841863330954414236175367286882479729945247719505478096430313114631489698789154519868213002018767589464775814253751585594331729241143407396757330284177503473151394655945597356507540592632772991175803466069416719806944701373548655591941611683923469323499329739435187011654655204016526269117642070528208131589824908211314992570469163420130117958417720542519664690069646648255408749231877344886606868374482098787651764521454369970889649237368151456104314663244135660739550580467064058610190527851968198731530702478383881008169802408346619060030958937222269671715300676935230657333895903569754600987840647263796480763578251260350340599428956024260036995711849119060301515590219334400075602548529003795636860703142916331883420677692942940476996041390514144959030389958306613528397111486970876664906088972244918020139949057309162465343700856387532689744396731687479788437602205510635991646874246978486491322283180441425847187491729345503256949327914687295304224561207095168994497429421134422235200912099582540118860073249009245632565420234406054424434295481313616407688108935841721827518438655880795841120280001856455049612091246187994498239062780841564427897167412234841414054118166069490842649146501773153024121655456544559683443419203365352032518412236450845119658320662270907931116580390663738792041415111372101541132943989527301065124674174397518135617422598069259806005465851958229450704295856500349143916345519813103714910595431632087426260530038155049742837479412325768641501689779732656788753165056090905644320260008955817743611177035873335971773724546865733540430774162548378295221487717022711984821142989420322070049516136890356747809743471866659469796760095231366254427981002155955709945328242480065738720840202829929950552428003784000436343413312863354688856519865387458507180266261471413601059984830644897696744870980411148568294819492187240099619727835760107807118123249355362058284087803816875392534550104791035930751612089503349084821996877589830708125138199087754282677369287084010719666581221818204412099463470058422538717808233163804528787843928706549100560097841452736769403734601781457718243806793286729911355674136057270046460512437254195530580516473362915215243107361775915328371549160833923189840236691874751803151676314336939207305688457571915746204460336538319513472657901140090082997642447498990801911808
  · have hl : 2945 ≤ Nat.log 10 (1125 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1161 : tooDense 1161 := by
  apply twentyElim 1161 288 1099 1105013358113663406520748477363157605691259255063339810623939550737210118220767093430841784337501631817676580349613242389944820299447093550770620750578702221308457071102973643687558336177319606225373473363329660245692252992049893918001960983831930407155793331236285789874046188112361381815499267037205935397343996760513235734359916235944889488459950280700028347763554402834353253328223593784142034730629640581098875885366182342540090653639886665984012917669870308849027409206823079049359525275446778854024970221668571609404910379351534121265810041669711705699013871658772866926296879950079260761986270549199935267294761934204258963304288553867489875451772652275178253242773444495234326811144740568593280477004801493205720780907769724726136336345193858383115448667129834880035260504296069930984801978371285463746959346904446115942536631968580884798543094054154831741905813707794223469254672884698650392362896027126073515371273184308479462937174551348508772400659861144182215831716669849366478792005750392499398590404813126942888588641719210453896463085608355125944146873689055387859139114120631171188911046393406858764091465037063251011402559757920324490680684046337535605997926867674589192251117436535937779565628407457110125069173474050637518296244671476366651427785704408273830350212551759756334228313898869550162540795340851197965506786629848987999382409510345707294305592599199681721554345861127986440274480639269520917062283291261430027635400835719732881794287179547780541631778914732075568669172024453536819608935106814698530840649166581534827703221421735396826079941787142386704294822808179915345775972830931630909849174824247258411085243643231846912608243407864443357044962263496511581045881781109117512893322522081514460394872837737534864524286311723011862941086720988127318066102886852973985769105708081757573316342066797310064981111785345614515562770976489628287574389131785604006716632499733005447449087981750914505014697137079113177146807797215326138310435297715886518915205036272125055941653206073321997464500787504790472668321806924129201958476832109474145252372643290969804897909736026590560349648984822214385030591209009370121778655441906668196906248734865611038039106802351413782622556795933892144922476904156920719382683684264466924377859025382367914682999474005136892967257798156005506398963747525021556944198163978651197706955543759947348545034486654286010259677312820976390136153803054543151126661151161910533108172439374972248833591548018786965017359886616292935165645065231013516678271131414636599702777637190847021656797061968445485329980685282075537244306041197236647616643540833932712378703116266712029487203212614391308494732362550908622660513790986430821282392152374834057359144571873007763456
  · have hl : 3055 ≤ Nat.log 10 (1161 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1224 : tooDense 1224 := by
  apply twentyElim 1224 302 935 9008215257849473299336548480605302991497706522154761254336894572389718026942393992184900952678324143120734310140151808776826886329666228628273214615232711948274696584154883430297070230701497900773407915129361290681216200405025719307001620894011859413999162818133824691338430476829941222593805462336867282423381455891342485967614664634861199878939312330656190254519631193367509681680440285143242181281611160352972105899390890617739667478441465278530207213183593912744761960721502150450676155691572780105801960297980629603495526559233545492545859545249127377448413792919929450126796971161303034810539277627501907611072741188795927165904914845194071752363550878775814947972233816527403042422005119312933950260298759840006443710668163341612704823405735726416058349669457015960158236150325955019952726905861747584165951177225609635505932878325489346810901661704477760490079318637816103899519340176030120833438062273593291722545084413272018932477551843982961540848168805589884165769135912598475783428715270707575174986867195678471000365957494453865350095525119018675917109294887247453185068140852109100955895794993454596713901797289125902231409681164766660633879165783985418021274650669572881790438184489712562404261181591687844130917930214671794872482638829267017678561917875585361989760743199367562165056260858540577971868704376684591766208164545525848767158925988261300633661868613685025525805930613181089022137637849408702973522210281120495968811823621766891922427984959930829811287959305618301531982190138392871135270013730727078562215794602927127878555541720847151939067833599671349385285308291562285619453354499201701290575696934530143527220397084943541101525562151803415901326984095969698127658530767888361363641300164775515847528332509249728420928012748736541081880526034799311686909781888534227205223005225198011052289288790346587465154556522779088668048694724863388660084454463251287380733964842529562846419826342706576105336886068083630329481819809603884528830362893094636663371762805308658772712649040229106001902322959168876964269141656772411807344474865861998799793514337062461697975763654648749208530057341032761744177238281477810585682357752601875384686982366596229362162584379451708756013139606531469813169681793097318065888670316642365676776510689302552060934827131085329229186053050438604404784673401926366622338619049833218297606745129177513553223317375681367184965303355286581086416964300015949551502802143030460243186358333935202535833061707492766837679041071704095248093818100957392016563086106502439311588841344840047892693895010634902676680107518088737378531775721540585476921909791783477685887488476038014620294348859942781460151997056413846803444767045607623644051265995394351493620207581799166627417865243783729108917417309861612975033664816494924097762019782029568016345242656189121337323588957946575645612097946445368508161991261092644898414415313737492564928036815587584060640198656
  · have hl : 3249 ≤ Nat.log 10 (1224 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1287 : tooDense 1287 := by
  apply twentyElim 1287 320 747 6768973139967456701683649626807002160330402146626052220153584286602786317607157509372423712458481642593596664124113488822984003440507457089351576439569647664759648093816779945297921167246345524380457047225468694998915876690207709107602848161859770311169559905039403951209003863922121622225981115913161790663316289655332652187477115340687537919334274031419834210616390846023060370969507316232488556499460675368186541375819048390462953354551680742440518457536389317063294322108519974433909161055725462752794149637055607417043590753533802807102589325652377648465575933848211762969656397286909667111224834227536529626540770743321703187065250513400975294597192252188216976308406757747465438391800372273787134503550608496988644378554843930990224323705838510483224634202922988047890561414054033032072856345101983309872717701513656675445468533752521788479354260775253946721597511014297161603572503403130422492115063723801882835571553120692575657029357433249767946043542727165330066144465177996032048319529632245214615269336783983069632839033507247252684384614594217137397577015836188996622655118270387039043526000784454403967730269799743685599257750079624956842098136346362485826169590872033309557071790442035306027894850588116695812013944862583971249155434854815127586127579217050482932496124246049036466640977806472974102842334839628725870804064554784179940481494333419081835336536090693715312182437192134755145671397802026360139343773437629848525380065394006090358385935551009010168320101202803838902873351570327345594825263054263021138415546237526536654964441657214494956398988851368207706827906379751058833755154527540142455951183830841122486998935579840722501478924455067883315412832737000711589504431848430348831477653714523275698869592089224933299198413747582675230276139755156210689834189995883130536335077168998409872597620104491675212565181419173040762801381427173083952970443611687139238417758927109374803299189320161571554050353625520554682671697251400345470396511421329160840242611470159591388837883020386097647289090939339940895538701298239458137756289838586568729080611076176110082787590591063215336974986762366295834674263805837453733515553311782501250958605196681862561889803153176861335552859015346078322167703544507552329034726523723184798801426797113163454946166027678283264838064289424115375682247557087154106525812201890728655488630459641493999434120291012388178789327522259998294618612993867811262971394198836737941424713844532028313890436054340134334755721265686731788589902971315281539017529372002142661049243370333721842080113015650484597311641856369867623995137247743587599940623099103358152953053440674382776259875975582610732099856276323594513940394141311179143788171133266794880559205674242412957257948480296410589102014441133668400170547238496665709912379408587438722324040384007972129603823963609216815593373473497794538995983735922001385754717171941092048690792313977513186072393926673226497550576703374102623445464753880499176486356934142148489023999628195172069091579977634733297446320712590206765324306456698065287225752885608882933873622315685593985525933852852224
  · have hl : 3445 ≤ Nat.log 10 (1287 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1305 : tooDense 1305 := by
  apply twentyElim 1305 325 699 174011047657293467653698822984853250482764602567892155328585960176333745319340046361114337294478960268192844301025170411750091653890174649314924808266723772556985501703591689907773609807083363792173884584647112693709598183138569525099909992087703668948583454865369696004877859475758919854997344349159649361248106242696428615038404999506705904652785339871471122412407215694620570119465449249808365205855192054087053517052251780556202724891543538440614140752762477840763067872512478251275128544877433659966304385491027819259662886733061516291650758447037539485430796611741569810513761026494498994380582042051593968721642600104416059083684772320440021232549549372949102400399132487693113618802162005238003854186154448929959503717636642097093211363624796684832464905119859804815561397551157805878394877539047383708579680116947013908537752712888751253943174005603467948298122982044010894496446744072639492645029786392916190209391170091742056057797173004459658520649992211426921219021408224830541842700766685347878883833614554795380353041791668849946692542538472487488967235861761469621908053016229582887818899300790032969887968273327872082541785745618506104942039444014955527655068412669204445585725322811177870848594933804945508839594171906088175137501013705443030377982770272673865280685195781783216318328653872256743918688711651386350351783229552930792961975827759561114159222048581644786593601016006817549197150808940409111152842045468873109216622766521468980793856514774038616801889842458831685321778664306817715420520419125093564019243289168958202181691046916242686298388642669480359836004717503468757783065020464668900467249941351660140426478463535802626728154065460504753917832929923116200569501617562858357706145733165856859180781935047551450314540337954296840843001282724429061573759467961718189446264023889072971441475261589166622888312691856685388619232515911027140895652381333918370473398459792495228185061729678862548859223507344393632241139422824272983070958135205052483712767100003686430068686020959857063965059386314874847692310179536081904081867926581429031088897061309644422706982467212793895081561369294263367526235797819419213206829959115883718957115797484347038719960368153107131735893116158993408324750217013571359055857110806352957166988968564581516598806011118634445654551816594407198463186375944955911884564391871858241319188910962110911856011387327403738148839974767351771013404263420959414426524161633940543520043005631180822040761854903430969356631009604061857396827724395564330902965462675425233332660451972093105682139398506809144108942618145901924688839416446818102829889394737981356987938165746607481838913510398578984105690843815278607464809029641756063659351089194625429083125455752882751136367394718979647770113720832197025417526829916653846260186439064920244142046974059524497187396254994240491072257395634429059123914324697172453271886326049331329965733309817252705394220542557353968201549432008691126413421859454805955893607032692106963458380035930607156502868085230752293211817038497326488608083447754530409592228939379139549923140608524468254228971843118042348185510507433198252591460356885312660535574020489216
  · have hl : 3501 ≤ Nat.log 10 (1305 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1404 : tooDense 1404 := by
  apply twentyElim 1404 349 399 20848636060948197241065412546860375624942452760520838174681075049749424126903309327386963864855395533739958828093969507515156252071199811865247953265345120196530458310036804413774841627690228903558986440832486196137519458377038104328271494833421919505138297756654683180537766574863007267723734190966751946015437906456015555999146998903121565032585183866008021350583924364242861972383910690592233473658696113722531710946409236269164821111937235482159134077719615107752988867414443222589473656562051814005206269767622320351948982980687703333675448498970780511513988781417685497669197269848383241931042651932797138120247191678273389948545386578753313643704971077080416861421654280293201576788170404860631735996367019082989484809068801741907168997680060036976084903152763571386210434832226198812896900676912297828160903191823630230101039242697160521656717041354893323805775078275451631619683275092791588687762707227131255599077905630826411955333788182570987064513114570981611871499864543078882123855820727271161196987284306121115274852674774327954782251048122451643871037676256214259509705057522076212830579894792471871636621945957006884384863693570196096653738738952919010937644811886752131317474106799357649465877153004003375781498709566875097457013234623618569789696722585580857332586943151886945372035649065383153359873207174491529212863889877170368655029653308982118327770668063571512798866178682178416184694798747719760518942135136445137470784805081765920901119000147691642029050031051647256123047404676561658185940220733278847762243664868042280822640941302112079430381598822515690793705833574267666419351383155739923591888129421960408803770230749566668688078270708900126501423335598870827885896413322860839528831281569384585852911571821980516619693830574034683647636089617725422939006002036918879409627897425246006683432715362870806378330851052983488503037435702426018860373008285687742992329162570793843197552002174297820817597708965215152029703481807127417692707236695882176260794563367771998712165606964286679890239030082318720659766966076261003624065754365163937812600223851812814431018873768853988632959326870547937381126795722607703823927052078872092349060196184607300050501851860938676520737604859980383053085100489479555563809112578713295977446497003855095737750237110354101549469059286238140538117511171189261844286087266221166055080008895403817420303017470051145499637125284902161909372091044075826724414299827760071686207348939750849946638614709144991127320943791860192462856504768882864380794465282937073842204195278837524123891189795239957514196365254007759606012287313991354349627832927608935727215344354247852584390442317272006098138249185905849685788939140944795234357178022044872846822051388159831657374978767137355037370024050892260861774911612492941207707986698819037734630560724702845320682368289931679185197799750601637764071876393650996630498441633284719607510906754978560774699433064619148726879740920085116444842377723303280079909144933886941014508053754463871322641053642009908143922500178199708173971546243904600536324355404558394544434454559427271281742203215475622908519628714474260056626419254087184217682817671450695135342664879863522581615986245724337134089061052191304337481417878384889243983039456238227863575395816366352050501120742501420409610187790627118874468618174873162133044674697177756184147647460585438478738357536971410864926857406111910045272478746825499246663151473135910129258262902490722260221952
  · have hl : 3811 ≤ Nat.log 10 (1404 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1431 : tooDense 1431 := by
  apply twentyElim 1431 356 307 156953412904325841611600784047640778164474928095483558663091598129801006195213777721496008039334132434854641993093907537264665073577289021458821026364163267795404243350315266689066538660524966843245981408731728127915191651613385888435695722091174124535006529424618310008442798399288082113081981694320489860106915220571832151352103957488713560566828723286314824219050295405229297315759177715492018623316536717383055102113606440373720096435481897296199134444646610354459529339351376673727878253889719051093190121923908578705911446811492315234806938308181042092400731572781432946242171078382419158612074547068880515018250293464508253359400636091924894571599361267201560891403486705837512429099238638236435654887278384104275232511476448045990920166001185970031057470870640885845560337870803613563919909200383446972315748268477875978389958908009264369536346759523312896430082893690865253881114047574537129688605527608107394207250282444443421366830869478077026972332811111625712978269736124980303100462485315803500135924438128309359313395020458651178924411191587470229521158609926970292404754516748563844676796444506206647168156350682738565354283245087619488052612424316985381828622652766695783764607156245170569694594206423889181915777322912026817864710188675991534551847458599175337802464169061126090424437411033809053470457159926234439782114458879343020852386377638541386012779298419409252507371173378068785929891584416719476678920536254914140779903097094550149160611924159893891729682916281323675569803663742362054307396217157234573182878630364527794211880825733410483608713729261643882650447931038848362326676364481120061281249268038999083942275304639341925162939211277203064676921161446096699018811791028873755788563699487553651586606132759738770915664616492810148272696610370135324293938784562746824113738306304554556916748106176679189648809732305671541925825778792629452539298867014796117929593181478104186581666873971106915347875207947420756698339121080040536033477409973905013200092565366099359967040990603329663466147869924369740569048788358396477306048562939787930291324865509701746529739316414331443815166671476589117184067899673628405179728330377660777406547769234209924638786376401210668096801832087200160417714487773702284840072876120665616900413029812995568190568214542249746655104776422202647321223078591013909405548955749174000387407061357222171706958232344318936262803825097823457283973189669240947191065946633784698141479133704533490595416151855255400071614424764614513499246247895153395777672697607746414455033274800511484740757625236386293418485856922856990596556968272545489975887914325886026313326596109668291838513819677778948365664203519250526363873617809965696054483366640315106582411932185181663162285415200600162043088051638956814125405793417435471146263441772071388726931714047844758185188740627884538321645995722864198859347694453390917420070428915041653337581357162853531362690863880931433085641223463242839202582569823759595825376642205848030373540292201192954248036433616346988047803413142170698417086865972156662505607196620837167596077762472543906113308675679575499004589289561004019257660454723998068979689876684817680840578018981758719357962157943640877331054397722584447353583480071256411425391805537687738920491524312024937030375092631264826492314418360799822133532833457413211938256034200128493379390055633086841567880547110773035978258578779618674906438523824575580064050320702672271677950912734316555725105390214855547193036270778581541662725263015513107169863547441320379674014625493417984
  · have hl : 3896 ≤ Nat.log 10 (1431 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1467 : tooDense 1467 := by
  apply twentyElim 1467 364 187 1014252756540843596140453199877806920073398830756361253759883078431989126181817155632459477377783362120978657622001075040968964515670634393172630765415281520102756074541742825787095365237658684164619405727466127891246884074460218706512775756767765967721728237858367778332872012743684818157630600365445900367531855122198751321625301108907209607879235572824602214621574689051111923556735412146590452435185458543511815498736985563538416094845015469008396848699091282636897107201110962846225358208630902832854968401289948092832400172150374741929454627322832406760454902563748821405572697257286400317920896032153890579412676349012002337295603556423054594311958501215055581356903102676898248524126452598789447436365137962770338981765146844001032397279310798631237884962335174544603574369264274128209652908112863443488228625688955831496268379913726943359652995615668586370733103546950547237311486801050209091462023085527825103126331694491145027915219185661136815474760781608229088340431894527752705793821187149034249157399631829818363281357567894866884245044349938697790876798041026599895735381232595836759635317608233715107185454522571729996248108957848495847787554095109952610253494513541904971895919286233586363389194476895251339532468259692493092546527916950687578135438850780212636597964815639780898104544036462200525979148929432363120615854121133236484422609997436391769486776432364555574399263543339238431155914246210484853997440449050311824877078474451640330583827423390854585966105306434081882045497589433656121701007579798565929008173327965669964098372948149768241241233404434125039990811043069306940965017502784913486832269212624118290374033259999511417129883559438314700842722472404111809909063392418909261925427904306016312912867784611210307621836799240481164166063115634664719684543176337754571951760030111921941927961099186603474693151897152011955037545826182667036183754619121541703329992788196933953094035890789470122699839401624577390200785889317902615849968043947413761606612883282666465904215042406082127755215974798293252565839059912707496626037780650083095660513199067371135850304623034050739136429164734483535156778169905839760290592259170440143772043213681118620629373117141767967370393960748666922766371480845187921931983202565831550274526148684657267817945752014377539841544360130056749105046448732602780587557878588123784018020268878017497113602394849740166263493198865537602285828468517448831020775659851079917222936916094283527928651939984006308478694454214667641510061811257781466132749653732109513826057396291903184406099558890851766486741234965966782177926489072138163138286537996354364531449282801074568465934529316489529474927965342976629015398039020805168565021407014939971067235917654548319535174785315279960509860390235336256016584508578065407265400307751194528527948839613738237225892494981698579662657576386615978163395944517259073134005934805996260990267609169115637903064944852700218220060576839837535764198414020214448007153527641531537647096129777488521999974448888294897964154009332653842332423787170664393217193563796838824262757943864728572952139287544744036592502369928443242224698328204731966393571548587586602230164260300014322876482922490621394617303497506728816357943935626275896117434914929636022356325593628377211632181480556791437049336490468476595886548762764549663178564148725462534699279760530355439976136667090860609533811822799901719005700487864214906209989360640257074519731746676368191383698255057596962857709814522042471838253999295295817856467238229351927058268140121860787687059443536742078153842371276307788973231797113457977473944795407153682313002958997327521126532729764027826176
  · have hl : 4010 ≤ Nat.log 10 (1467 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

theorem twenty_1512 : tooDense 1512 := by
  apply twentyElim 1512 376 47 54797421571150605889234908900913070469871158160816176035652006645640791516059045072470865651736686289948368308580709777054971345414137380797522789069845253811185079876056823334185379560701214705342207365471388470935646157052051666784856564667723469061747270278412546498267732045069674951601956205768538242816631282029768975085313586884573261481279511339864913273375641473031108106428302936221236434903092751401915183182066057016357458936862094460133613531205729282316744274828109253118463108805580359398160608420762796146632093132292232753466252810221886559609341978869144242318135584445474227063228141404262367233675131535594265299260794483765530729689423773642654219922493853094439647354389432595343437725795184273512586636715555090050381681366746465873262363751590780412287781034417056662944092082742414801123154231332279225189684108313455792547057169158871294132973537633548788637431913229935765238290667584300873474122808213124036715457312398159748200682862026673317030263839026947080013593900649138162982789173138655060435080111976055128163745613207396655660818581125251525787111854170236660497065175336384846985445594700035818731992518023522639999262431533841628160160031144293641155346973791629370216338865701354811959695045949884507652635714868925173750683803430211357413436395523034025523323360754622456938658799947532145804600156136125796336097520367270788644322090587980796164646324430480668634590673322169263449102308795362146362529108050791679901472848739839539347187855300956988732869744661345265203725853571099409569821222699523586498778578000223300648594238441932970024853480145158563972293736748706155944392284737938895784406985198812645060571315275375004406402330252097185434827040291501429115006925466546064077456040134641269297885828395593559202437590367583969837585675200903702334614377226952553589375890406262138573273998392624263418224393775107485052100590361875872371337010216512290260395726691095245478163643570175542339724781369796044416724826657212907356546735172392018381419964923438728654793712221385514615206491119078600263378423077035751411036120897198248334329895577544940290972551998341548984089823634301933479045079403253084103877293033102278435677432640720137076676104754982774928502779750019729514645033305269979425121504306048056777993960845810534650625481856219225110574088137977876438473216648781044889013595264142012564786756092380692276465914492656601831260921227296643374749216333015086339281804670068892531258605095968808218167442952802123760250717179254843130520887324767503343363039564001580064974511884710249779542186310067015401072541600893704590846385461146871163892152580588805040600308974480616719916211611360416717054839901172653743963768390029066212083202126242797058861745162803621134389087557583204530561206279622204565196992850225111310446929920419581490567709084691172542089946683443114394731933562950370796009245962376773420600873657881440755944562343436475462803261703521148534515076582162948960997363941268467366729610292531765148255917799680349803945320587684564311640061020438721863447060095379419648021572894072324462200349451493071522186063324483372160067658483477318196191845198397171299761790658328935679243407919697831776859328079848989955952979760415165410064910635399597114038297479115325874243474887364291945446486397956282465861288838482899792054584599750874597651569488588173205577884648080172545447231782781682518238906432000332564801970313213987312253768705645845574893512693622394231143178877444249710393548855953289556981104270392808018407505128835565503187965358070564957182033283653907957300026318494436388032265299636810434743067226771115873466589998118049816545433385722851677240928793837997791123642601458338777837716950632380341063550966091471259791147320542108939028735531594938150039142268928
  · have hl : 4152 ≤ Nat.log 10 (1512 : ℕ).factorial := Nat.le_log_of_pow_le (by decide) (by decide +kernel)
    omega
  · decide +kernel
  · intro x
    fin_cases x <;> decide +kernel

end OMA.DecimalMultinomial

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem two_fifths_nonzero (m t : ℕ) (hm : 0 < m)
    (hr : 2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) : 10^t*m = 1 ∨ 10^t*m = 1512 := by
  apply two_fifths_from fixed_through_270 _ m t hm hr hn
  intro i hlo hhi
  interval_cases i
  · exact twenty_279
  · exact twenty_288
  · exact twenty_297
  · exact twenty_306
  · exact twenty_315
  · exact twenty_324
  · exact twenty_333
  · exact twenty_342
  · exact twenty_351
  · exact twenty_360
  · exact twenty_369
  · exact twenty_378
  · exact twenty_387
  · exact twenty_396
  · exact twenty_405
  · exact twenty_414
  · exact twenty_423
  · exact twenty_432
  · exact twenty_441
  · exact twenty_450
  · exact twenty_459
  · exact twenty_468
  · exact twenty_477
  · exact twenty_486
  · exact twenty_495
  · exact twenty_504
  · exact twenty_513
  · exact twenty_522
  · exact twenty_531
  · exact twenty_540
  · exact twenty_549
  · exact twenty_558
  · exact twenty_567
  · exact twenty_576
  · exact twenty_585
  · exact twenty_594
  · exact twenty_603
  · exact twenty_612
  · exact twenty_621
  · exact twenty_630
  · exact twenty_639
  · exact twenty_648
  · exact twenty_657
  · exact twenty_666
  · exact twenty_675
  · exact twenty_684
  · exact twenty_693
  · exact twenty_702
  · exact twenty_711
  · exact twenty_720
  · exact twenty_729
  · exact twenty_738
  · exact twenty_747
  · exact twenty_756
  · exact twenty_765
  · exact twenty_774
  · exact twenty_783
  · exact twenty_792
  · exact twenty_801
  · exact twenty_810
  · exact twenty_819
  · exact twenty_828
  · exact twenty_837
  · exact twenty_846
  · exact twenty_855
  · exact twenty_864
  · exact twenty_873
  · exact twenty_882
  · exact twenty_891
  · exact twenty_900
  · exact twenty_909
  · exact twenty_918
  · exact twenty_927
  · exact twenty_936
  · exact twenty_945
  · exact twenty_954
  · exact twenty_963
  · exact twenty_972
  · exact twenty_981
  · exact twenty_990
  · exact twenty_999
  · exact twenty_1008
  · exact twenty_1017
  · exact twenty_1026
  · exact twenty_1035
  · exact twenty_1044
  · exact twenty_1053
  · exact twenty_1062
  · exact twenty_1071
  · exact twenty_1080
  · exact twenty_1089
  · exact twenty_1098
  · exact twenty_1107
  · exact twenty_1116
  · exact twenty_1125
  · exact twenty_1134
  · exact twenty_1143
  · exact twenty_1152
  · exact twenty_1161
  · exact twenty_1170
  · exact twenty_1179
  · exact twenty_1188
  · exact twenty_1197
  · exact twenty_1206
  · exact twenty_1215
  · exact twenty_1224
  · exact twenty_1233
  · exact twenty_1242
  · exact twenty_1251
  · exact twenty_1260
  · exact twenty_1269
  · exact twenty_1278
  · exact twenty_1287
  · exact twenty_1296
  · exact twenty_1305
  · exact twenty_1314
  · exact twenty_1323
  · exact twenty_1332
  · exact twenty_1341
  · exact twenty_1350
  · exact twenty_1359
  · exact twenty_1368
  · exact twenty_1377
  · exact twenty_1386
  · exact twenty_1395
  · exact twenty_1404
  · exact twenty_1413
  · exact twenty_1422
  · exact twenty_1431
  · exact twenty_1440
  · exact twenty_1449
  · exact twenty_1458
  · exact twenty_1467
  · exact twenty_1476
  · exact twenty_1485
  · exact twenty_1494
  · exact twenty_1503
  · exact twenty_1512
  · exact twenty_1521

end OMA.DecimalMultinomial

#print axioms OMA.DecimalMultinomial.fixed_through_270
#print axioms OMA.DecimalMultinomial.fixed_below_ten_pow_390
#print axioms OMA.DecimalMultinomial.two_fifths_nonzero
#print axioms OMA.DecimalMultinomial.arbitrarily_sparse
#print axioms OMA.DecimalMultinomial.signature_reformulation
#print axioms OMA.DecimalMultinomial.fixed_count_bound
#print axioms OMA.DecimalMultinomial.exact_balance
#print axioms OMA.DecimalMultinomial.even_alphabet
#print axioms OMA.DecimalMultinomial.fixed_doubled_sum
#print axioms OMA.DecimalMultinomial.no_odd_nine_times_power
#print axioms OMA.DecimalMultinomial.nonfixed_matching_ends
