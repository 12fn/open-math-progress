import OMAStatements.S_oeis_a384955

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
