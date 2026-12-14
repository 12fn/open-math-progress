import OMAStatements.S_oeis_a384955

/-!
Partial results about multinomial fixed points. The finite exclusion proofs use
kernel reduction of integer identities and of explicit lists of bounded triples.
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

#print axioms OMA.DecimalMultinomial.fixed_through_270
#print axioms OMA.DecimalMultinomial.fixed_below_ten_pow_390
#print axioms OMA.DecimalMultinomial.half_nonzero
#print axioms OMA.DecimalMultinomial.arbitrarily_sparse
#print axioms OMA.DecimalMultinomial.fixed_odd_without_four_eight
#print axioms OMA.DecimalMultinomial.signature_reformulation
#print axioms OMA.DecimalMultinomial.fixed_count_bound
