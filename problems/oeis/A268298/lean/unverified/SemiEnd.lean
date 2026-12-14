lemma semi_ineq {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime)
    (hl : 3*p < q) :
    A p q ≠ B' p q + (p*q).choose 2 := by
  intro he
  have ha : 0 < A p q := Nat.choose_pos (by omega)
  have hb : 0 < B' p q := Nat.choose_pos (by omega)
  have hAB : B' p q ≤ A p q := by omega
  have bound : ∀ r : ℕ, 3*p ≤ r → r ≤ q → A p r < B' p r → False := by
    intro r h1 h2 h3
    have h := ratio_mono hp5 h1 h2
    have ht := Nat.mul_le_mul_left (B' p r) hAB
    nlinarith [Nat.mul_lt_mul_of_pos_right h3 hb]
  by_cases h9 : 9*p ≤ q
  · exact bound _ (by omega) h9 (far_size hp5)
  by_cases h640 : p < 640
  · exact small_neq hp hp5 h640 hq hl (lt_of_not_ge h9)
      (semi_mod hp5 (hp.odd_of_ne_two (by omega)) hq hl he) he
  by_cases h5 : 28*p ≤ 5*q
  · exact bound ((28*p+4)/5) (by omega) (by omega) (upper_size (by omega) (by omega) (by omega))
  by_cases h20 : 107*p ≤ 20*q
  · exact common_impossible (by omega) h20 (by omega) (by omega) he
  have hq := quartic hp5 (by omega : p ≤ q)
  have hc : 2*(p*q).choose 2 < A p q := by
    have h := Nat.choose_succ_right_eq (p*q) 1
    rw [Nat.choose_one_right] at h
    rw [mul_comm 2,h]
    have h1 := Nat.mul_le_mul_right q (by omega : p ≤ q)
    rw [show q^4 = (q*q)*(q*q) by ring] at hq
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans h1)) hq
  let r := 107*p/20
  have hr : q ≤ r := by unfold r; omega
  have h := ratio_mono hp5 hl.le hr
  have hl' := lower_size (by omega : 640 ≤ p) (by unfold r; omega : 107*p < 20*r+20)
    (by unfold r; omega)
  have hr0 : 0 < B' p r := Nat.choose_pos (by omega)
  have hl'' : A p q < 2*B' p q := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right hl' hb, Nat.mul_lt_mul_of_pos_right hl'' hr0]

lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (h : p < q) :
    a (p*q) - 1 = B (3*q) p + B (3*p) q + B 3 (p*q) := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have h1 := hp.one_lt
  have h2 : ¬3 ∣ p*q := by
    intro hd
    rcases Nat.prime_three.dvd_or_dvd hd with h'|h'
    · exact hp3 ((hp.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp0 h)).symm
  have he := residual (k := 0) (by positivity : 0 < p*q) h2
  rw [pow_zero,one_mul,zero_add,pow_one,← pow_one q,
    sum_prime_factor hq hc 1 (fun f g => G (3*g) f),pow_one] at he
  simp only [sum_range_succ,sum_range_zero,zero_add, tsub_zero, pow_one, tsub_self, pow_zero,
    mul_one] at he
  rw [Nat.sum_divisorsAntidiagonal (fun f g => G (3*(g*q)) f + G (3*g) (f*q)),
      hp.divisors,sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
      Nat.div_self hp0,Nat.div_one,one_mul,one_mul,mul_one,G_unit (by nlinarith)] at he
  rw [he]
  simp only [G, if_neg hp.ne_one,if_neg hq.ne_one,if_neg (by nlinarith : p*q ≠ 1),
    if_neg (by omega : 3*q ≠ 1),if_neg (by omega : 3*p ≠ 1),if_neg (by decide : 3 ≠ 1)]
  ring
