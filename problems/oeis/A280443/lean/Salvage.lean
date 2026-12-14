import Mathlib



namespace OEIS_A280443_H1

open Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L23-L25 (via LTS Wiki)
private def ez : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), (Nat.choose (2 * (n + 1)) (2 * k.1) : ℤ) * ez k.1

@[simp]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L27-L28 (via LTS Wiki)
private lemma ez_zero : ez 0 = 1 := by rw [ez]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L30-L32 (via LTS Wiki)
private lemma ez_succ (n : ℕ) :
    ez (n + 1) = -∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * (n + 1)) (2 * k) : ℤ) * ez k := by
  rw [ez, Fin.sum_univ_eq_sum_range (fun x => (Nat.choose (2 * (n + 1)) (2 * x) : ℤ) * ez x)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L34-L53 (via LTS Wiki)
private lemma E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0) :
    ∀ k : ℕ, E k = (ez k : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [hE0]
    | succ m =>
      have hm := hE (m + 1) (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hm
      have hsub : ∑ x ∈ Finset.range (m + 1), ((Nat.choose (2 * (m + 1)) (2 * x) : ℕ) : ℚ) * E x =
          ∑ x ∈ Finset.range (m + 1), ((Nat.choose (2 * (m + 1)) (2 * x) : ℕ) : ℚ) * (ez x : ℚ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ih x (Finset.mem_range.mp hx)]
      rw [hsub] at hm
      rw [ez_succ]
      push_cast
      linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L55-L85 (via LTS Wiki)
private lemma even_add_sub_pow (a : ℤ) (m : ℕ) :
    (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) =
      2 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * a ^ (2 * k) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range (2 * m + 1),
      a ^ i * 1 ^ (2 * m - i) * (Nat.choose (2 * m) i : ℤ) +
        a ^ i * (-1) ^ (2 * m - i) * (Nat.choose (2 * m) i : ℤ) =
      if i % 2 = 0 then 2 * ((Nat.choose (2 * m) i : ℤ) * a ^ i) else 0 := by
    intro i hi
    have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · rw [if_pos hi0]
      have hev : Even (2 * m - i) := by rw [Nat.even_iff]; omega
      rw [one_pow, hev.neg_one_pow]
      ring
    · rw [if_neg (by omega)]
      have hodd : Odd (2 * m - i) := by rw [Nat.odd_iff]; omega
      rw [one_pow, hodd.neg_one_pow]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    exact ⟨by omega, by omega⟩
  · intro a1 _ a2 _ h; omega
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨b / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L87-L88 (via LTS Wiki)
private def F (M k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range M, (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L90-L98 (via LTS Wiki)
private lemma alt_sum_odd : ∀ k : ℕ, ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j = 1
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, alt_sum_odd k]
    have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have h2 : (-1 : ℤ) ^ (2 * k + 2) = 1 :=
      Even.neg_one_pow ⟨k + 1, by omega⟩
    rw [h1, h2]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L100-L102 (via LTS Wiki)
private lemma F_zero_of_odd {M : ℕ} (hM : Odd M) : F M 0 = 1 := by
  obtain ⟨k, rfl⟩ := hM
  simp [F, alt_sum_odd k]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L104-L154 (via LTS Wiki)
private lemma F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * F M k =
      2 ^ (2 * m - 1) * (M : ℤ) ^ (2 * m) := by
  have h2 : 2 * ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * F M k =
      (2 * (M : ℤ)) ^ (2 * m) := by
    simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range M,
        (∑ k ∈ Finset.range (m + 1),
          2 * ((Nat.choose (2 * m) (2 * k) : ℤ) *
            ((-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k)))) =
        (-1 : ℤ) ^ j * (2 * ((j : ℤ) + 1)) ^ (2 * m) +
          (-1 : ℤ) ^ j * (2 * (j : ℤ)) ^ (2 * m) := by
      intro j _
      have hev := even_add_sub_pow (2 * (j : ℤ) + 1) m
      rw [show 2 * (j : ℤ) + 1 + 1 = 2 * ((j : ℤ) + 1) by ring,
        show 2 * (j : ℤ) + 1 - 1 = 2 * (j : ℤ) by ring] at hev
      calc (∑ k ∈ Finset.range (m + 1),
            2 * ((Nat.choose (2 * m) (2 * k) : ℤ) *
              ((-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k))))
          = (-1 : ℤ) ^ j * (2 * ∑ k ∈ Finset.range (m + 1),
              (Nat.choose (2 * m) (2 * k) : ℤ) * (2 * (j : ℤ) + 1) ^ (2 * k)) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (-1 : ℤ) ^ j * ((2 * ((j : ℤ) + 1)) ^ (2 * m) + (2 * (j : ℤ)) ^ (2 * m)) := by
            rw [← hev]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hinner]
    have htele : ∀ j ∈ Finset.range M,
        (-1 : ℤ) ^ j * (2 * ((j : ℤ) + 1)) ^ (2 * m) +
          (-1 : ℤ) ^ j * (2 * (j : ℤ)) ^ (2 * m) =
        (-1 : ℤ) ^ j * (2 * (j : ℤ)) ^ (2 * m) -
          (-1 : ℤ) ^ (j + 1) * (2 * ((j : ℤ) + 1)) ^ (2 * m) := by
      intro j _
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl htele]
    have htele2 : ∑ x ∈ Finset.range M,
        ((-1 : ℤ) ^ x * (2 * (x : ℤ)) ^ (2 * m) -
          (-1 : ℤ) ^ (x + 1) * (2 * ((x + 1 : ℕ) : ℤ)) ^ (2 * m)) =
        (-1 : ℤ) ^ 0 * (2 * ((0 : ℕ) : ℤ)) ^ (2 * m) -
          (-1 : ℤ) ^ M * (2 * (M : ℤ)) ^ (2 * m) :=
      Finset.sum_range_sub' (fun j => (-1 : ℤ) ^ j * (2 * (j : ℤ)) ^ (2 * m)) M
    push_cast at htele2
    rw [htele2]
    have hm0 : 2 * m ≠ 0 := by omega
    rw [one_mul, zero_pow hm0, hM.neg_one_pow]
    ring
  have hpow : (2 * (M : ℤ)) ^ (2 * m) = 2 * (2 ^ (2 * m - 1) * (M : ℤ) ^ (2 * m)) := by
    rw [mul_pow, show (2 : ℤ) ^ (2 * m) = 2 * 2 ^ (2 * m - 1) by
      rw [← pow_succ', show (2 * m - 1) + 1 = 2 * m by omega]]
    ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L156-L189 (via LTS Wiki)
private lemma ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) :
    ∀ m : ℕ, (p : ℤ) ^ (2 * r) ∣ ez m - F (p ^ r) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [ez_zero, F_zero_of_odd hodd.pow, sub_self]
      exact dvd_zero _
    | succ k =>
      have hrec := F_rec (M := p ^ r) (m := k + 1) hodd.pow (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hrec
      have hez : ez (k + 1) =
          -∑ i ∈ Finset.range (k + 1), (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * ez i := ez_succ k
      have hf : F (p ^ r) (k + 1) = 2 ^ (2 * (k + 1) - 1) * ((p ^ r : ℕ) : ℤ) ^ (2 * (k + 1)) -
          ∑ i ∈ Finset.range (k + 1), (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * F (p ^ r) i := by
        push_cast at hrec ⊢; linarith
      have hdiff : ez (k + 1) - F (p ^ r) (k + 1) =
          (∑ i ∈ Finset.range (k + 1), (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * (F (p ^ r) i - ez i)) -
            2 ^ (2 * (k + 1) - 1) * ((p ^ r : ℕ) : ℤ) ^ (2 * (k + 1)) := by
        have hsum_eq : ∑ i ∈ Finset.range (k + 1),
              (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * (F (p ^ r) i - ez i) =
            (∑ i ∈ Finset.range (k + 1), (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * F (p ^ r) i) -
              (∑ i ∈ Finset.range (k + 1), (Nat.choose (2 * (k + 1)) (2 * i) : ℤ) * ez i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hez, hf, hsum_eq]
        ring
      rw [hdiff]
      refine dvd_sub (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _) ?_
      · rw [← neg_sub]; exact dvd_neg.mpr (ih i (Finset.mem_range.mp hi))
      · refine dvd_mul_of_dvd_right ?_ _
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by nlinarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L191-L216 (via LTS Wiki)
private lemma pow_prime_pow_sub_dvd (p : ℕ) :
    ∀ r : ℕ, ∀ x y : ℤ, (p : ℤ) ∣ x - y → (p : ℤ) ^ (r + 1) ∣ x ^ (p ^ r) - y ^ (p ^ r)
  | 0, x, y, h => by simpa using h
  | r + 1, x, y, h => by
    obtain ⟨K, hK⟩ := pow_prime_pow_sub_dvd p r x y h
    have hx : x ^ (p ^ r) = y ^ (p ^ r) + (p : ℤ) ^ (r + 1) * K := by linarith
    rw [show p ^ (r + 1) = p ^ r * p by rw [pow_succ], pow_mul, pow_mul, hx, add_pow,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    have hip : i < p := Finset.mem_range.mp hi
    by_cases hi_eq : i = p - 1
    · subst hi_eq
      have hp1 : 1 ≤ p := by omega
      have hsub : p - (p - 1) = 1 := by omega
      rw [hsub, pow_one, Nat.choose_symm hp1, Nat.choose_one_right]
      have hdiv : (p : ℤ) ^ (r + 2) ∣ ((p : ℤ) ^ (r + 1) * K) * (p : ℤ) := by
        rw [show ((p : ℤ) ^ (r + 1) * K) * (p : ℤ) = (p : ℤ) ^ (r + 2) * K by rw [pow_succ]; ring]
        exact dvd_mul_right _ _
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right hdiv _
    · have hi2 : 2 ≤ p - i := by omega
      have hdiv : (p : ℤ) ^ (r + 2) ∣ ((p : ℤ) ^ (r + 1) * K) ^ (p - i) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by nlinarith)) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L218-L219 (via LTS Wiki)
private def bh (p k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ((p - 1) / 2), (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L221-L221 (via LTS Wiki)
private def b (p k : ℕ) : ℤ := 2 * bh p k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L223-L228 (via LTS Wiki)
private lemma le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L230-L386 (via LTS Wiki)
private lemma ez_sub_b_dvd (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    (p : ℤ) ^ (k.factorization p + 1) ∣ ez k - b p k := by
  set r := k.factorization p
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd k p
  have hezF : (p : ℤ) ^ (r + 1) ∣ ez k - F (p ^ (r + 1)) k := by
    have hd := ez_sub_F_dvd p (r + 1) hodd k
    exact (pow_dvd_pow (p : ℤ) (by omega : r + 1 ≤ 2 * (r + 1))).trans hd
  suffices hFb : (p : ℤ) ^ (r + 1) ∣ F (p ^ (r + 1)) k - b p k by
    have heq : ez k - b p k = (ez k - F (p ^ (r + 1)) k) + (F (p ^ (r + 1)) k - b p k) := by ring
    rw [heq]
    exact dvd_add hezF hFb
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases Nat.odd_iff.mp hodd with hmod
    omega
  have hpow_congr : ∀ x y : ℤ, (p : ℤ) ∣ x - y ∨ (p : ℤ) ∣ x + y →
      (p : ℤ) ^ (r + 1) ∣ x ^ (2 * k) - y ^ (2 * k) := by
    intro x y hxy
    have hsq : (p : ℤ) ∣ x ^ 2 - y ^ 2 := by
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring]
      rcases hxy with hd | hd
      · exact dvd_mul_of_dvd_left hd _
      · exact dvd_mul_of_dvd_right hd _
    have hpr := pow_prime_pow_sub_dvd p r (x ^ 2) (y ^ 2) hsq
    calc (p : ℤ) ^ (r + 1)
        ∣ (x ^ 2) ^ (p ^ r) - (y ^ 2) ^ (p ^ r) := hpr
      _ ∣ ((x ^ 2) ^ (p ^ r)) ^ m - ((y ^ 2) ^ (p ^ r)) ^ m := sub_dvd_pow_sub_pow _ _ m
      _ = x ^ (2 * k) - y ^ (2 * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, hm]
  have hF_mod : (p : ℤ) ^ (r + 1) ∣ F (p ^ (r + 1)) k -
      ∑ j0 ∈ Finset.range p, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k) := by
    have heqF : F (p ^ (r + 1)) k =
        ∑ p0 ∈ Finset.range p ×ˢ Finset.range (p ^ r),
          (-1 : ℤ) ^ (p0.1 + p0.2 * p) * (2 * ((p0.1 + p0.2 * p : ℕ) : ℤ) + 1) ^ (2 * k) := by
      unfold F
      rw [show p ^ (r + 1) = p * p ^ r by rw [pow_succ']]
      refine Finset.sum_bij (fun j _ => (j % p, j / p)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_product, Finset.mem_range] at hj ⊢
        exact ⟨Nat.mod_lt j hp.pos, Nat.div_lt_of_lt_mul (by omega)⟩
      · intro a1 _ a2 _ h
        have h1 : a1 % p = a2 % p := congrArg Prod.fst h
        have h2 : a1 / p = a2 / p := congrArg Prod.snd h
        rw [← Nat.div_add_mod a1 p, ← Nat.div_add_mod a2 p, h1, h2]
      · rintro ⟨j0, q⟩ hpq
        simp only [Finset.mem_product, Finset.mem_range] at hpq
        refine ⟨j0 + q * p, Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpq.1]
        · dsimp; rw [Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hpq.1, Nat.zero_add]
      · intro j _
        dsimp only
        conv_lhs => rw [← Nat.mod_add_div j p, mul_comm p (j / p)]
    rw [heqF, Finset.sum_product]
    have hinner : ∀ j0 ∈ Finset.range p,
        (p : ℤ) ^ (r + 1) ∣
          (∑ q ∈ Finset.range (p ^ r),
            (-1 : ℤ) ^ (j0 + q * p) * (2 * ((j0 + q * p : ℕ) : ℤ) + 1) ^ (2 * k)) -
          (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k) := by
      intro j0 _
      have halt : ∑ q ∈ Finset.range (p ^ r), (-1 : ℤ) ^ q = 1 := by
        obtain ⟨u, hu⟩ := hodd.pow (n := r)
        rw [hu]
        exact alt_sum_odd u
      have hterm : (∑ q ∈ Finset.range (p ^ r),
          (-1 : ℤ) ^ (j0 + q * p) * (2 * (j0 : ℤ) + 1) ^ (2 * k)) =
          (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k) := by
        have hp_odd : ∀ q : ℕ, (-1 : ℤ) ^ (j0 + q * p) = (-1 : ℤ) ^ j0 * (-1 : ℤ) ^ q := by
          intro q
          rw [pow_add, mul_comm q p, pow_mul, hodd.neg_one_pow]
        simp_rw [hp_odd]
        rw [← Finset.sum_mul, ← Finset.mul_sum, halt, mul_one]
      conv_rhs => rw [← hterm, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun q _ => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      apply hpow_congr
      left
      push_cast
      exact ⟨2 * (q : ℤ), by ring⟩
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hinner
  set t := (p - 1) / 2
  have hp_eq : p = 2 * t + 1 := by
    obtain ⟨t', ht'⟩ := hodd
    omega
  have hp_split : ∑ j0 ∈ Finset.range p, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k) =
      (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) +
      (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1) ^ (2 * k) +
      (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ (2 * t - j0) * (2 * ((2 * t - j0 : ℕ) : ℤ) + 1) ^ (2 * k)) := by
    rw [hp_eq, show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_bij (fun j0 _ => t - 1 - j0) ?_ ?_ ?_ ?_
    · intro j0 hj0; simp only [Finset.mem_range] at hj0 ⊢; omega
    · intro a1 ha1 a2 ha2 h; simp only [Finset.mem_range] at ha1 ha2; omega
    · intro j1 hj1; simp only [Finset.mem_range] at hj1
      exact ⟨t - 1 - j1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j0 hj0; simp only [Finset.mem_range] at hj0
      rw [show t + 1 + j0 = 2 * t - (t - 1 - j0) by omega]
  have hmid_dvd : (p : ℤ) ^ (r + 1) ∣ (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1) ^ (2 * k) := by
    have h2t : 2 * (t : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hp_eq.symm
    rw [h2t]
    have hle : r + 1 ≤ 2 * k := by
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hm; omega
        | succ _ => omega
      have h1 := le_two_mul_pow p r hp3
      nlinarith
    exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
  have hpair_dvd : (p : ℤ) ^ (r + 1) ∣
      (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ (2 * t - j0) * (2 * ((2 * t - j0 : ℕ) : ℤ) + 1) ^ (2 * k)) -
      (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j0 hj0 => ?_
    have hjlt : j0 < t := Finset.mem_range.mp hj0
    have hneg : (-1 : ℤ) ^ (2 * t - j0) = (-1 : ℤ) ^ j0 := by
      rcases Nat.even_or_odd j0 with ⟨u, hu⟩ | ⟨u, hu⟩
      · have he1 : Even j0 := ⟨u, hu⟩
        have he2 : Even (2 * t - j0) := ⟨t - u, by omega⟩
        rw [he1.neg_one_pow, he2.neg_one_pow]
      · have ho1 : Odd j0 := ⟨u, hu⟩
        have ho2 : Odd (2 * t - j0) := ⟨t - u - 1, by omega⟩
        rw [ho1.neg_one_pow, ho2.neg_one_pow]
    rw [hneg, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    apply hpow_congr
    right
    have hsum2p : 2 * ((2 * t - j0 : ℕ) : ℤ) + 1 + (2 * (j0 : ℤ) + 1) = 2 * (p : ℤ) := by
      have hcast : ((2 * t - j0 : ℕ) : ℤ) = 2 * (t : ℤ) - (j0 : ℤ) := by omega
      rw [hcast]
      have hpc : (p : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hp_eq
      rw [hpc]; ring
    rw [hsum2p]
    exact dvd_mul_left (p : ℤ) 2
  have hSb : (p : ℤ) ^ (r + 1) ∣
      (∑ j0 ∈ Finset.range p, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) - b p k := by
    rw [hp_split]
    have hb_eq : b p k =
        (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) +
        (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) := by
      unfold b bh; ring
    have heq2 : (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) +
        (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1) ^ (2 * k) +
        (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ (2 * t - j0) * (2 * ((2 * t - j0 : ℕ) : ℤ) + 1) ^ (2 * k)) -
        b p k =
        (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1) ^ (2 * k) +
        ((∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ (2 * t - j0) * (2 * ((2 * t - j0 : ℕ) : ℤ) + 1) ^ (2 * k)) -
         (∑ j0 ∈ Finset.range t, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k))) := by
      rw [hb_eq]; ring
    rw [heq2]
    exact dvd_add hmid_dvd hpair_dvd
  have htot : F (p ^ (r + 1)) k - b p k =
      (F (p ^ (r + 1)) k - ∑ j0 ∈ Finset.range p, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) +
      ((∑ j0 ∈ Finset.range p, (-1 : ℤ) ^ j0 * (2 * (j0 : ℤ) + 1) ^ (2 * k)) - b p k) := by ring
  rw [htot]
  exact dvd_add hF_mod hSb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L388-L391 (via LTS Wiki)
private lemma factorial_eq_prod_Icc : ∀ m : ℕ, Nat.factorial m = ∏ i ∈ Finset.Icc 1 m, i
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, factorial_eq_prod_Icc m, Finset.prod_Icc_succ_top (by omega), mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L393-L460 (via LTS Wiki)
private lemma fact_factorization_le (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ m : ℕ, (Nat.factorial m).factorization p ≤ m / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set n := m' + 1
      rw [factorial_eq_prod_Icc n]
      have hne : ∀ i ∈ Finset.Icc 1 n, i ≠ 0 := by
        intro i hi; simp only [Finset.mem_Icc] at hi; omega
      rw [Nat.factorization_prod hne]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun i => p ∣ i)]
      have hnot : ∑ x ∈ (Finset.Icc 1 n).filter (fun i => ¬ p ∣ i), x.factorization p = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        exact Nat.factorization_eq_zero_of_not_dvd hx.2
      rw [hnot, add_zero]
      have hdvd_sum : ∑ x ∈ (Finset.Icc 1 n).filter (fun i => p ∣ i), x.factorization p =
          ∑ j ∈ Finset.Icc 1 (n / p), (1 + j.factorization p) := by
        refine Finset.sum_bij (fun x _ => x / p) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          rcases hx with ⟨⟨hx1, hxn⟩, ⟨q, hq⟩⟩
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ _ => omega
          rw [hq, Nat.mul_div_cancel_left _ hp.pos]
          refine ⟨hq1, ?_⟩
          rw [← Nat.mul_div_cancel_left q hp.pos, ← hq]
          exact Nat.div_le_div_right hxn
        · intro a1 ha1 a2 ha2 h
          simp only [Finset.mem_filter] at ha1 ha2
          rcases ha1.2 with ⟨q1, rfl⟩
          rcases ha2.2 with ⟨q2, rfl⟩
          rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at h
          rw [h]
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          refine ⟨p * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by
            exact (Nat.mul_le_mul_left p hj.2).trans (Nat.mul_div_le n p)⟩, ⟨j, rfl⟩⟩, ?_⟩
          exact Nat.mul_div_cancel_left _ hp.pos
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx
          rcases hx with ⟨⟨hx1, _⟩, ⟨j, hxj⟩⟩
          have hj0 : j ≠ 0 := by
            cases j with
            | zero => simp at hxj; omega
            | succ _ => exact Nat.succ_ne_zero _
          rw [hxj, Nat.mul_div_cancel_left _ hp.pos,
            Nat.factorization_mul hp.ne_zero hj0, Finsupp.coe_add, Pi.add_apply,
            hp.factorization_self, add_comm]
      rw [hdvd_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, smul_eq_mul, mul_one]
      have hsub : ∑ j ∈ Finset.Icc 1 (n / p), j.factorization p =
          (Nat.factorial (n / p)).factorization p := by
        rw [factorial_eq_prod_Icc (n / p), Nat.factorization_prod (fun i hi => by
          simp only [Finset.mem_Icc] at hi; omega)]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [hsub]
      have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / p) hlt
      have hdiv3 : n / p ≤ n / 3 := Nat.div_le_div_left hp3 (by omega)
      have hdiv2 : (n / p) / 2 ≤ (n / 3) / 2 := Nat.div_le_div_right hdiv3
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L462-L462 (via LTS Wiki)
private def IsPInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L464-L490 (via LTS Wiki)
private lemma isPInt_iff (p : ℕ) (hp : p.Prime) (x : ℚ) :
    IsPInt p x ↔ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ ¬ p ∣ b ∧ x = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro h
    refine ⟨x.num, x.den, x.pos, h, ?_⟩
    exact (Rat.num_div_den x).symm
  · rintro ⟨a, b, hbpos, hnd, hEq⟩
    intro hdvd
    have hcross : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      have h1 : x * (b : ℚ) = (a : ℚ) := by rw [hEq, div_mul_cancel₀ _ (by exact_mod_cast hbpos.ne')]
      have h2 : x * (x.den : ℚ) = (x.num : ℚ) := by
        conv_lhs => arg 1; rw [← Rat.num_div_den x]
        exact div_mul_cancel₀ _ (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)
      calc (x.num : ℚ) * (b : ℚ) = x * (x.den : ℚ) * (b : ℚ) := by rw [h2]
        _ = (x * (b : ℚ)) * (x.den : ℚ) := by ring
        _ = (a : ℚ) * (x.den : ℚ) := by rw [h1]
    have hcrossZ : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast hcross
    have hp_dvd : (p : ℤ) ∣ x.num * (b : ℤ) := by
      rw [hcrossZ]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hdvd) _
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp_dvd with hnum | hb
    · have hnat : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hnum
      have hgcd : p ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hnat hdvd
      rw [x.reduced] at hgcd
      exact hp.not_dvd_one hgcd
    · exact hnd (Int.natCast_dvd.mp hb)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L492-L494 (via LTS Wiki)
private lemma isPInt_int' (p : ℕ) (hp : p.Prime) (a : ℤ) : IsPInt p (a : ℚ) := by
  rw [IsPInt, Rat.den_intCast]
  exact hp.not_dvd_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L496-L503 (via LTS Wiki)
private lemma isPInt_add (p : ℕ) (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x + y) := by
  rw [isPInt_iff p hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, hnd1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, hnd2, rfl⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, Nat.mul_pos hb1 hb2, fun hd => (hp.dvd_mul.mp hd).elim hnd1 hnd2, ?_⟩
  push_cast
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L505-L506 (via LTS Wiki)
private lemma isPInt_neg (p : ℕ) {x : ℚ} (hx : IsPInt p x) : IsPInt p (-x) := by
  simpa [IsPInt] using hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L508-L511 (via LTS Wiki)
private lemma isPInt_sub (p : ℕ) (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPInt_add p hp hx (isPInt_neg p hy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L513-L520 (via LTS Wiki)
private lemma isPInt_mul (p : ℕ) (hp : p.Prime) {x y : ℚ} (hx : IsPInt p x) (hy : IsPInt p y) :
    IsPInt p (x * y) := by
  rw [isPInt_iff p hp] at hx hy ⊢
  rcases hx with ⟨a1, b1, hb1, hnd1, rfl⟩
  rcases hy with ⟨a2, b2, hb2, hnd2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, Nat.mul_pos hb1 hb2, fun hd => (hp.dvd_mul.mp hd).elim hnd1 hnd2, ?_⟩
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L522-L523 (via LTS Wiki)
private def IsPMulPInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ y : ℚ, IsPInt p y ∧ x = (p : ℚ) * y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L525-L528 (via LTS Wiki)
private lemma isPMulPInt_isPInt (p : ℕ) (hp : p.Prime) {x : ℚ} (hx : IsPMulPInt p x) :
    IsPInt p x := by
  rcases hx with ⟨y, hy, rfl⟩
  exact isPInt_mul p hp (isPInt_int' p hp (p : ℤ)) hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L530-L531 (via LTS Wiki)
private lemma isPMulPInt_zero (p : ℕ) (hp : p.Prime) : IsPMulPInt p 0 :=
  ⟨0, isPInt_int' p hp 0, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L533-L537 (via LTS Wiki)
private lemma isPMulPInt_add (p : ℕ) (hp : p.Prime) {x y : ℚ}
    (hx : IsPMulPInt p x) (hy : IsPMulPInt p y) : IsPMulPInt p (x + y) := by
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  exact ⟨x' + y', isPInt_add p hp hx' hy', by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L539-L542 (via LTS Wiki)
private lemma isPMulPInt_mul_left (p : ℕ) (hp : p.Prime) {a x : ℚ}
    (ha : IsPInt p a) (hx : IsPMulPInt p x) : IsPMulPInt p (a * x) := by
  rcases hx with ⟨x', hx', rfl⟩
  exact ⟨a * x', isPInt_mul p hp ha hx', by ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L544-L547 (via LTS Wiki)
private lemma isPMulPInt_mul_right (p : ℕ) (hp : p.Prime) {x a : ℚ}
    (hx : IsPMulPInt p x) (ha : IsPInt p a) : IsPMulPInt p (x * a) := by
  rw [mul_comm]
  exact isPMulPInt_mul_left p hp ha hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L549-L567 (via LTS Wiki)
private lemma isPMulPInt_pow_div_fact (p m : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    IsPMulPInt p ((p : ℚ) ^ m / (Nat.factorial m : ℚ)) := by
  set e := (Nat.factorial m).factorization p
  set u := Nat.factorial m / p ^ e
  have hlt : e < m := (fact_factorization_le p hp hp3 m).trans_lt (by omega)
  have hu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero m)
  have hupos : 0 < u := Nat.pos_of_ne_zero (fun h0 => hu (h0 ▸ dvd_zero p))
  have hfac : p ^ e * u = Nat.factorial m := Nat.ordProj_mul_ordCompl_eq_self (Nat.factorial m) p
  refine ⟨(p : ℚ) ^ (m - 1 - e) / (u : ℚ), ?_, ?_⟩
  · rw [isPInt_iff p hp]
    refine ⟨((p ^ (m - 1 - e) : ℕ) : ℤ), u, hupos, hu, by push_cast; rfl⟩
  · have hcast : ((Nat.factorial m : ℕ) : ℚ) = (p : ℚ) ^ e * (u : ℚ) := by exact_mod_cast hfac.symm
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast hupos.ne'
    rw [hcast]
    have hpow : (p : ℚ) ^ m = (p : ℚ) * (p : ℚ) ^ (m - 1 - e) * (p : ℚ) ^ e := by
      rw [← pow_succ', ← pow_add, show (m - 1 - e) + 1 + e = m by omega]
    rw [hpow]
    field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L569-L570 (via LTS Wiki)
private def ModX {R : Type*} [Semiring R] (N : ℕ) (f g : Polynomial R) : Prop :=
  ∀ d ≤ N, f.coeff d = g.coeff d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L572-L573 (via LTS Wiki)
private lemma modX_refl {R : Type*} [Semiring R] (N : ℕ) (f : Polynomial R) : ModX N f f :=
  fun _ _ => rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L575-L577 (via LTS Wiki)
private lemma modX_symm {R : Type*} [Semiring R] {N : ℕ} {f g : Polynomial R}
    (h : ModX N f g) : ModX N g f :=
  fun d hd => (h d hd).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L579-L581 (via LTS Wiki)
private lemma modX_trans {R : Type*} [Semiring R] {N : ℕ} {f g h : Polynomial R}
    (h1 : ModX N f g) (h2 : ModX N g h) : ModX N f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L583-L586 (via LTS Wiki)
private lemma modX_add {R : Type*} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : ModX N f1 g1) (h2 : ModX N f2 g2) : ModX N (f1 + f2) (g1 + g2) := by
  intro d hd
  simp only [coeff_add, h1 d hd, h2 d hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L588-L590 (via LTS Wiki)
private lemma coeff_mul_range {R : Type*} [Semiring R] (f g : Polynomial R) (d : ℕ) :
    (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L592-L598 (via LTS Wiki)
private lemma modX_mul {R : Type*} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : ModX N f1 g1) (h2 : ModX N f2 g2) : ModX N (f1 * f2) (g1 * g2) := by
  intro d hd
  rw [coeff_mul_range, coeff_mul_range]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxd : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [h1 x (hxd.trans hd), h2 (d - x) (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L600-L605 (via LTS Wiki)
private lemma modX_sum {R ι : Type*} [Semiring R] (N : ℕ) (s : Finset ι)
    (f g : ι → Polynomial R) (h : ∀ i ∈ s, ModX N (f i) (g i)) :
    ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd
  simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => h i hi d hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L607-L622 (via LTS Wiki)
private lemma X_mul_deriv_prod {R ι : Type*} [CommRing R] [DecidableEq ι] :
    ∀ (s : Finset ι) (f : ι → Polynomial R),
      X * derivative (∏ i ∈ s, f i) =
        ∑ i ∈ s, (X * derivative (f i)) * (∏ j ∈ s.erase i, f j) := by
  classical
  intro s f
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, mul_add, mul_left_comm X (f a), ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i hi => ?_)
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have ha_erase : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert ha_erase]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L624-L639 (via LTS Wiki)
private lemma deriv_prod_modX {R ι : Type*} [CommRing R] [DecidableEq ι]
    (N : ℕ) (s : Finset ι) (f a : ι → Polynomial R)
    (ha : ∀ i ∈ s, ModX N (X * derivative (f i)) (a i * f i)) :
    ModX N (X * derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i) := by
  rw [X_mul_deriv_prod]
  have h1 : ModX N (∑ i ∈ s, (X * derivative (f i)) * (∏ j ∈ s.erase i, f j))
      (∑ i ∈ s, (a i * f i) * (∏ j ∈ s.erase i, f j)) :=
    modX_sum N s _ _ fun i hi => modX_mul (ha i hi) (modX_refl N _)
  refine modX_trans h1 ?_
  have heq : (∑ i ∈ s, (a i * f i) * (∏ j ∈ s.erase i, f j)) =
      (∑ i ∈ s, a i) * ∏ i ∈ s, f i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, Finset.mul_prod_erase s f hi]
  rw [heq]
  exact modX_refl N _

private noncomputable def G (N j : ℕ) : Polynomial ℤ :=
  if j % 2 = 1 then 1 + C ((2 * (j : ℤ) + 1) ^ 2) * X
  else ∑ m ∈ Finset.range (N + 1), C ((-((2 * (j : ℤ) + 1) ^ 2)) ^ m) * X ^ m

private noncomputable def U (p N : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range ((p - 1) / 2), G N j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L648-L655 (via LTS Wiki)
private lemma G_coeff_zero (N j : ℕ) : (G N j).coeff 0 = 1 := by
  unfold G
  split_ifs
  · simp
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [coeff_C_mul_X_pow, if_pos rfl, pow_zero]
    · intro m _ hm0; rw [coeff_C_mul_X_pow, if_neg hm0.symm]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L657-L663 (via LTS Wiki)
private lemma U_coeff_zero (p N : ℕ) : (U p N).coeff 0 = 1 := by
  unfold U
  induction (Finset.range ((p - 1) / 2)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
      G_coeff_zero, ih, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L665-L787 (via LTS Wiki)
private lemma G_deriv_modX (N j : ℕ) :
    ModX N (X * derivative (G N j))
      ((∑ k ∈ Finset.Icc 1 N,
        C ((-1 : ℤ) ^ (j + k) * ((2 * (j : ℤ) + 1) ^ 2) ^ k) * X ^ k) * G N j) := by
  intro d hd
  unfold G
  set a : ℤ := (2 * (j : ℤ) + 1) ^ 2
  by_cases hj : j % 2 = 1
  · rw [if_pos hj]
    have hderiv_1 : X * derivative (1 + C a * X) = C a * X := by
      rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_C, zero_mul,
        zero_add, derivative_X, mul_one, mul_comm]
    rw [hderiv_1, coeff_C_mul_X]
    have hmul : (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k) * (1 + C a * X) =
        (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k) +
        (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ (k + 1)) * X ^ (k + 1)) := by
      rw [mul_add, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      calc C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k * (C a * X)
          = (C ((-1 : ℤ) ^ (j + k) * a ^ k) * C a) * (X ^ k * X) := by ring
        _ = C ((-1 : ℤ) ^ (j + k) * a ^ (k + 1)) * X ^ (k + 1) := by
            rw [← C_mul, ← pow_succ, mul_assoc ((-1 : ℤ) ^ (j + k)), ← pow_succ]
    rw [hmul, coeff_add, finsetSum_coeff, finsetSum_coeff]
    cases d with
    | zero =>
      rw [if_neg (by omega)]
      have h1 : ∑ k ∈ Finset.Icc 1 N, (C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      have h2 : ∑ k ∈ Finset.Icc 1 N, (C ((-1 : ℤ) ^ (j + k) * a ^ (k + 1)) * X ^ (k + 1)).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      rw [h1, h2, add_zero]
    | succ d' =>
      cases d' with
      | zero =>
        rw [if_pos rfl]
        have hN : 1 ≤ N := hd
        have h1 : ∑ k ∈ Finset.Icc 1 N, (C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff 1 = a := by
          rw [Finset.sum_eq_single 1]
          · rw [coeff_C_mul_X_pow, if_pos rfl, pow_one, show j + 1 = 2 * (j / 2 + 1) by omega,
              Even.neg_one_pow ⟨j / 2 + 1, by ring⟩, one_mul]
          · intro k _ hk; rw [coeff_C_mul_X_pow, if_neg hk.symm]
          · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
        have h2 : ∑ k ∈ Finset.Icc 1 N, (C ((-1 : ℤ) ^ (j + k) * a ^ (k + 1)) * X ^ (k + 1)).coeff 1 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [h1, h2, add_zero]
      | succ d'' =>
        rw [if_neg (by omega)]
        have h1 : ∑ k ∈ Finset.Icc 1 N, (C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff (d'' + 2) =
            (-1 : ℤ) ^ (j + (d'' + 2)) * a ^ (d'' + 2) := by
          rw [Finset.sum_eq_single (d'' + 2)]
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro k _ hk; rw [coeff_C_mul_X_pow, if_neg hk.symm]
          · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, hd⟩)
        have h2 : ∑ k ∈ Finset.Icc 1 N,
              (C ((-1 : ℤ) ^ (j + k) * a ^ (k + 1)) * X ^ (k + 1)).coeff (d'' + 2) =
            (-1 : ℤ) ^ (j + (d'' + 1)) * a ^ (d'' + 2) := by
          rw [Finset.sum_eq_single (d'' + 1)]
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro k _ hk; rw [coeff_C_mul_X_pow, if_neg (by omega)]
          · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [h1, h2, show j + (d'' + 2) = (j + (d'' + 1)) + 1 by omega, pow_succ]
        ring
  · rw [if_neg hj]
    have hjeven : Even j := Nat.even_iff.mpr (by omega)
    have hsign : ∀ k : ℕ, (-1 : ℤ) ^ (j + k) = (-1 : ℤ) ^ k := fun k => by
      rw [pow_add, hjeven.neg_one_pow, one_mul]
    have hcoeff_G : ∀ m : ℕ,
        (∑ r ∈ Finset.range (N + 1), C ((-a) ^ r) * X ^ r).coeff m =
          if m ≤ N then (-a) ^ m else 0 := by
      intro m
      rw [finsetSum_coeff]
      by_cases hm : m ≤ N
      · rw [if_pos hm, Finset.sum_eq_single m]
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro r _ hr; rw [coeff_C_mul_X_pow, if_neg hr.symm]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have := Finset.mem_range.mp hr
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
    cases d with
    | zero =>
      rw [coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
        coeff_mul_range, Finset.sum_range_one, Nat.sub_zero, coeff_X, if_neg (by omega),
        zero_mul, finsetSum_coeff, Finset.sum_eq_zero, zero_mul]
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    | succ d' =>
      rw [coeff_X_mul, coeff_derivative, hcoeff_G (d' + 1), if_pos hd,
        coeff_mul_range, Finset.sum_range_succ']
      have h0 : (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff 0 = 0 := by
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      rw [h0, zero_mul, add_zero]
      have hconst : ∑ x ∈ Finset.range (d' + 1),
          (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff (x + 1) *
            (∑ m ∈ Finset.range (N + 1), C ((-a) ^ m) * X ^ m).coeff (d' + 1 - (x + 1)) =
          ∑ _ ∈ Finset.range (d' + 1), (-a) ^ (d' + 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt := Finset.mem_range.mp hx
        have hxN : x + 1 ≤ N := by omega
        have hyN : d' + 1 - (x + 1) ≤ N := by omega
        have h1 : (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * a ^ k) * X ^ k).coeff (x + 1) =
            (-1 : ℤ) ^ (x + 1) * a ^ (x + 1) := by
          rw [finsetSum_coeff, Finset.sum_eq_single (x + 1)]
          · rw [coeff_C_mul_X_pow, if_pos rfl, hsign (x + 1)]
          · intro k _ hk; rw [coeff_C_mul_X_pow, if_neg hk.symm]
          · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, hxN⟩)
        rw [h1, hcoeff_G (d' + 1 - (x + 1)), if_pos hyN]
        have hmul_a : (-1 : ℤ) ^ (x + 1) * a ^ (x + 1) = (-a) ^ (x + 1) := by
          rw [neg_eq_neg_one_mul a, mul_pow]
        rw [hmul_a, ← pow_add, show x + 1 + (d' + 1 - (x + 1)) = d' + 1 by omega]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L789-L812 (via LTS Wiki)
private lemma U_deriv_modX (p N : ℕ) :
    ModX N (X * derivative (U p N))
      ((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ k * bh p k) * X ^ k) * U p N) := by
  unfold U
  set t := (p - 1) / 2
  have hbase := deriv_prod_modX N (Finset.range t) (G N)
    (fun j => ∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * ((2 * (j : ℤ) + 1) ^ 2) ^ k) * X ^ k)
    (fun j _ => G_deriv_modX N j)
  have hsum_eq : (∑ j ∈ Finset.range t,
      ∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ (j + k) * ((2 * (j : ℤ) + 1) ^ 2) ^ k) * X ^ k) =
      ∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ k * bh p k) * X ^ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold bh
    rw [← map_sum C]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, ← pow_mul]
    ring
  rw [hsum_eq] at hbase
  exact hbase

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L814-L815 (via LTS Wiki)
private def wQ (p k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k * ((ez k - b p k : ℤ) : ℚ) / 2) / (k : ℚ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L817-L845 (via LTS Wiki)
private lemma isPMulPInt_wQ (p k : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    IsPMulPInt p (wQ p k) := by
  set r := k.factorization p
  obtain ⟨q, hq⟩ := ez_sub_b_dvd p k hp hodd hk
  set m := k / p ^ r
  have hk_fac : p ^ r * m = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hm_nd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm_nd (h0 ▸ dvd_zero p))
  have h2m_nd : ¬ p ∣ 2 * m := by
    intro hd
    rcases hp.dvd_mul.mp hd with h2 | hm
    · have h2_eq : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2
      rcases h2_eq with rfl | rfl
      · exact absurd hp Nat.not_prime_one
      · exact absurd hodd (by decide)
    · exact hm_nd hm
  refine ⟨(-1 : ℚ) ^ k * (q : ℚ) / (2 * (m : ℚ)), ?_, ?_⟩
  · rw [isPInt_iff p hp]
    refine ⟨(-1 : ℤ) ^ k * q, 2 * m, by omega, h2m_nd, ?_⟩
    push_cast
    ring
  · unfold wQ
    have hq_cast : ((ez k - b p k : ℤ) : ℚ) = (p : ℚ) ^ (r + 1) * (q : ℚ) := by
      exact_mod_cast hq
    have hk_cast : (k : ℚ) = (p : ℚ) ^ r * (m : ℚ) := by exact_mod_cast hk_fac.symm
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [hq_cast, hk_cast, pow_succ]
    field_simp

private noncomputable def EPoly (p N k : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (N / k + 1), C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L850-L857 (via LTS Wiki)
private lemma ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (EPoly p N k).coeff 0 = 1 := by
  unfold EPoly
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [coeff_C_mul_X_pow, mul_zero, if_pos rfl, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  · intro m _ hm0
    have hmul_pos := Nat.mul_pos (by omega : 0 < k) (Nat.pos_of_ne_zero hm0)
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hmul_pos.ne')]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L859-L920 (via LTS Wiki)
private lemma ePoly_isPInt (p N k d : ℕ) (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    IsPInt p ((EPoly p N k).coeff d) ∧ (1 ≤ d → IsPMulPInt p ((EPoly p N k).coeff d)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases Nat.odd_iff.mp hodd with h; omega
  have hpowPInt : ∀ (y : ℚ), IsPInt p y → ∀ m : ℕ, IsPInt p (y ^ m) := by
    intro y hy m
    induction m with
    | zero => exact isPInt_int' p hp 1
    | succ m' ihm => rw [pow_succ]; exact isPInt_mul p hp ihm hy
  have hterm : ∀ m : ℕ, 1 ≤ m → IsPMulPInt p ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) := by
    intro m hm1
    rcases isPMulPInt_wQ p k hp hodd hk with ⟨y, hy, hyEq⟩
    have hyp : IsPInt p (y ^ m) := hpowPInt y hy m
    have heq : (wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ) =
        ((p : ℚ) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * y ^ m := by
      rw [hyEq, mul_pow]; ring
    rw [heq]
    exact isPMulPInt_mul_right p hp (isPMulPInt_pow_div_fact p m hp hp3 hm1) hyp
  unfold EPoly
  rw [finsetSum_coeff]
  by_cases hd0 : d = 0
  · subst hd0
    have hz : ∑ m ∈ Finset.range (N / k + 1),
        (C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m)).coeff 0 = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [coeff_C_mul_X_pow, mul_zero, if_pos rfl, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      · intro m _ hm0
        have hmul_pos := Nat.mul_pos (by omega : 0 < k) (Nat.pos_of_ne_zero hm0)
        rw [coeff_C_mul_X_pow, if_neg (Ne.symm hmul_pos.ne')]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    rw [hz]
    exact ⟨isPInt_int' p hp 1, fun h => by omega⟩
  · by_cases hd_div : k ∣ d ∧ d / k ≤ N / k
    · rcases hd_div with ⟨⟨m, rfl⟩, hmk⟩
      have hm0 : m ≠ 0 := fun h => hd0 (by simp [h])
      have hmlt : m ∈ Finset.range (N / k + 1) := by
        rw [Finset.mem_range]
        rw [Nat.mul_div_cancel_left _ hk] at hmk
        omega
      have hs : ∑ m' ∈ Finset.range (N / k + 1),
          (C ((wQ p k) ^ m' / ((Nat.factorial m' : ℕ) : ℚ)) * X ^ (k * m')).coeff (k * m) =
          (wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ) := by
        rw [Finset.sum_eq_single m]
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro m' _ hm'
          rw [coeff_C_mul_X_pow, if_neg (fun h => hm' (Nat.eq_of_mul_eq_mul_left hk h.symm))]
        · intro hmem; exact absurd hmlt hmem
      rw [hs]
      have hpm := hterm m (by omega)
      exact ⟨isPMulPInt_isPInt p hp hpm, fun _ => hpm⟩
    · have hz : ∑ m ∈ Finset.range (N / k + 1),
          (C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m)).coeff d = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [Finset.mem_range] at hm
        rw [coeff_C_mul_X_pow, if_neg]
        intro hdm
        apply hd_div
        refine ⟨⟨m, hdm⟩, ?_⟩
        rw [hdm, Nat.mul_div_cancel_left _ hk]
        omega
      rw [hz]
      exact ⟨isPInt_int' p hp 0, fun _ => isPMulPInt_zero p hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L922-L993 (via LTS Wiki)
private lemma ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
    ModX N (X * derivative (EPoly p N k))
      (C (wQ p k * (k : ℚ)) * X ^ k * EPoly p N k) := by
  intro d hd
  unfold EPoly
  have hmul : C (wQ p k * (k : ℚ)) * X ^ k *
      (∑ m ∈ Finset.range (N / k + 1), C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m)) =
      ∑ m ∈ Finset.range (N / k + 1),
        C (wQ p k * (k : ℚ) * ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ))) * X ^ (k * (m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc C (wQ p k * (k : ℚ)) * X ^ k * (C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m))
        = (C (wQ p k * (k : ℚ)) * C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ))) * (X ^ k * X ^ (k * m)) := by ring
      _ = C (wQ p k * (k : ℚ) * ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ))) * X ^ (k * (m + 1)) := by
          rw [← C_mul, ← pow_add, show k + k * m = k * (m + 1) by ring]
  rw [hmul, finsetSum_coeff]
  cases d with
  | zero =>
    have hl : (X * derivative (∑ m ∈ Finset.range (N / k + 1),
        C ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) * X ^ (k * m))).coeff 0 = 0 := by
      rw [coeff_mul_range, Finset.sum_range_one, coeff_X]
      simp
    rw [hl]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm (Nat.mul_pos (by omega : 0 < k) (Nat.succ_pos m)).ne')]
  | succ d' =>
    rw [coeff_X_mul, coeff_derivative, finsetSum_coeff]
    by_cases hdiv : k ∣ d' + 1
    · rcases hdiv with ⟨m1, hm1⟩
      have hm1_pos : 1 ≤ m1 := by
        cases m1 with
        | zero => simp at hm1
        | succ _ => omega
      obtain ⟨m, rfl⟩ : ∃ m, m1 = m + 1 := ⟨m1 - 1, by omega⟩
      have hm_le : m + 1 ≤ N / k := by
        rw [hm1] at hd
        exact Nat.le_div_iff_mul_le hk |>.mpr (by rw [mul_comm]; exact hd)
      have hlhs : ∑ i ∈ Finset.range (N / k + 1),
          (C ((wQ p k) ^ i / ((Nat.factorial i : ℕ) : ℚ)) * X ^ (k * i)).coeff (d' + 1) =
          (wQ p k) ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℚ) := by
        rw [Finset.sum_eq_single (m + 1)]
        · rw [coeff_C_mul_X_pow, hm1, if_pos rfl]
        · intro i _ hi
          rw [coeff_C_mul_X_pow, hm1, if_neg (fun h => hi (Nat.eq_of_mul_eq_mul_left hk h.symm))]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      have hrhs : ∑ i ∈ Finset.range (N / k + 1),
          (C (wQ p k * (k : ℚ) * ((wQ p k) ^ i / ((Nat.factorial i : ℕ) : ℚ))) * X ^ (k * (i + 1))).coeff (d' + 1) =
          wQ p k * (k : ℚ) * ((wQ p k) ^ m / ((Nat.factorial m : ℕ) : ℚ)) := by
        rw [Finset.sum_eq_single m]
        · rw [coeff_C_mul_X_pow, hm1, if_pos rfl]
        · intro i _ hi
          rw [coeff_C_mul_X_pow, hm1, if_neg (fun h => hi (by have := Nat.eq_of_mul_eq_mul_left hk h.symm; omega))]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      have hcast_d : (d' : ℚ) + 1 = (k : ℚ) * ((m : ℚ) + 1) := by exact_mod_cast hm1
      rw [hlhs, hrhs, hcast_d]
      rw [Nat.factorial_succ]
      push_cast
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hm10 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hmf0 : ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      rw [pow_succ]
      field_simp
    · have hlhs : ∑ i ∈ Finset.range (N / k + 1),
          (C ((wQ p k) ^ i / ((Nat.factorial i : ℕ) : ℚ)) * X ^ (k * i)).coeff (d' + 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (fun h => hdiv ⟨i, h⟩)]
      have hrhs : ∑ i ∈ Finset.range (N / k + 1),
          (C (wQ p k * (k : ℚ) * ((wQ p k) ^ i / ((Nat.factorial i : ℕ) : ℚ))) * X ^ (k * (i + 1))).coeff (d' + 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (fun h => hdiv ⟨i + 1, h⟩)]
      rw [hlhs, hrhs, zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L995-L1003 (via LTS Wiki)
private lemma isPInt_sum {ι : Type*} (p : ℕ) (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_int' p hp 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add p hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1005-L1013 (via LTS Wiki)
private lemma isPMulPInt_sum {ι : Type*} (p : ℕ) (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPMulPInt p (f i)) : IsPMulPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPMulPInt_zero p hp]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPMulPInt_add p hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1015-L1049 (via LTS Wiki)
private lemma prod_ePoly_props (p N : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
      (∏ k ∈ s, EPoly p N k).coeff 0 = 1 ∧
      ∀ d : ℕ, IsPInt p ((∏ k ∈ s, EPoly p N k).coeff d) ∧
        (1 ≤ d → IsPMulPInt p ((∏ k ∈ s, EPoly p N k).coeff d)) := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    cases d with
    | zero => simpa using isPInt_int' p hp 1
    | succ d' =>
      simp only [Finset.prod_empty, coeff_one, Nat.add_one_ne_zero, ite_false]
      exact ⟨isPInt_int' p hp 0, fun _ => isPMulPInt_zero p hp⟩
  | @insert a s ha ih =>
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
    obtain ⟨ih0, ihp⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert ha]
    refine ⟨?_, fun d => ?_⟩
    · rw [coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
        ePoly_coeff_zero p N a ha1, ih0, mul_one]
    · rw [coeff_mul_range]
      constructor
      · refine isPInt_sum p hp _ _ fun x _ => ?_
        exact isPInt_mul p hp (ePoly_isPInt p N a x hp hodd ha1).1 (ihp (d - x)).1
      · intro hd1
        refine isPMulPInt_sum p hp _ _ fun x hx => ?_
        have hxd : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        by_cases hx0 : x = 0
        · subst hx0
          exact isPMulPInt_mul_left p hp (ePoly_isPInt p N a 0 hp hodd ha1).1
            ((ihp (d - 0)).2 hd1)
        · exact isPMulPInt_mul_right p hp
            ((ePoly_isPInt p N a x hp hodd ha1).2 (by omega)) (ihp (d - x)).1

private noncomputable def HPoly (p N : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 N, EPoly p N k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1054-L1056 (via LTS Wiki)
private lemma hPoly_coeff_zero (p N : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (HPoly p N).coeff 0 = 1 :=
  (prod_ePoly_props p N hp hodd (Finset.Icc 1 N) (fun _ hk => (Finset.mem_Icc.mp hk).1)).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1058-L1060 (via LTS Wiki)
private lemma hPoly_props (p N d : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsPInt p ((HPoly p N).coeff d) ∧ (1 ≤ d → IsPMulPInt p ((HPoly p N).coeff d)) :=
  (prod_ePoly_props p N hp hodd (Finset.Icc 1 N) (fun _ hk => (Finset.mem_Icc.mp hk).1)).2 d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1062-L1068 (via LTS Wiki)
private lemma hPoly_deriv_modX (p N : ℕ) :
    ModX N (X * derivative (HPoly p N))
      ((∑ k ∈ Finset.Icc 1 N, C (wQ p k * (k : ℚ)) * X ^ k) * HPoly p N) := by
  unfold HPoly
  exact deriv_prod_modX N (Finset.Icc 1 N) (EPoly p N)
    (fun k => C (wQ p k * (k : ℚ)) * X ^ k)
    (fun k hk => ePoly_deriv_modX p N k (Finset.mem_Icc.mp hk).1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1070-L1086 (via LTS Wiki)
private lemma U_map_deriv_modX (p N : ℕ) :
    ModX N (X * derivative ((U p N).map (Int.castRingHom ℚ)))
      ((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (bh p k : ℚ)) * X ^ k) *
        (U p N).map (Int.castRingHom ℚ)) := by
  have hU := U_deriv_modX p N
  have hmap_eq : (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℤ) ^ k * bh p k) * X ^ k).map (Int.castRingHom ℚ) =
      ∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (bh p k : ℚ)) * X ^ k := by
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom]
    push_cast; rfl
  intro d hd
  have hcon := congrArg (Int.castRingHom ℚ) (hU d hd)
  rw [← coeff_map, ← coeff_map] at hcon
  conv_lhs => rw [← Polynomial.map_X (Int.castRingHom ℚ), Polynomial.derivative_map,
    ← Polynomial.map_mul, hcon, Polynomial.map_mul, hmap_eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1088-L1125 (via LTS Wiki)
private lemma UH_deriv_modX (p N : ℕ) :
    ModX N (X * derivative ((U p N).map (Int.castRingHom ℚ) * HPoly p N))
      ((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * X ^ k) *
        ((U p N).map (Int.castRingHom ℚ) * HPoly p N)) := by
  set Uq := (U p N).map (Int.castRingHom ℚ)
  set Hq := HPoly p N
  rw [derivative_mul, mul_add]
  have hterm1 : ModX N (X * (derivative Uq * Hq))
      (((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (bh p k : ℚ)) * X ^ k) * Uq) * Hq) := by
    rw [show X * (derivative Uq * Hq) = (X * derivative Uq) * Hq by ring]
    exact modX_mul (U_map_deriv_modX p N) (modX_refl N _)
  have hterm2 : ModX N (X * (Uq * derivative Hq))
      (Uq * ((∑ k ∈ Finset.Icc 1 N, C (wQ p k * (k : ℚ)) * X ^ k) * Hq)) := by
    rw [show X * (Uq * derivative Hq) = Uq * (X * derivative Hq) by ring]
    exact modX_mul (modX_refl N _) (hPoly_deriv_modX p N)
  refine modX_trans (modX_add hterm1 hterm2) ?_
  have heq :
      ((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (bh p k : ℚ)) * X ^ k) * Uq) * Hq +
        Uq * ((∑ k ∈ Finset.Icc 1 N, C (wQ p k * (k : ℚ)) * X ^ k) * Hq) =
      (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * X ^ k) * (Uq * Hq) := by
    have hsum :
        (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (bh p k : ℚ)) * X ^ k) +
          (∑ k ∈ Finset.Icc 1 N, C (wQ p k * (k : ℚ)) * X ^ k) =
        ∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * X ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [← add_mul, ← C_add]
      congr 2
      unfold wQ b
      push_cast
      field_simp
      ring
    rw [← hsum]
    ring
  rw [heq]
  exact modX_refl N _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1127-L1188 (via LTS Wiki)
private lemma UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
    (p N : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∀ j ≤ N, ((U p N).map (Int.castRingHom ℚ) * HPoly p N).coeff j = c j := by
  set Uq := (U p N).map (Int.castRingHom ℚ)
  set Hq := HPoly p N
  intro j hjN
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
        coeff_map, Int.coe_castRingHom]
      dsimp only
      rw [U_coeff_zero, hPoly_coeff_zero p N hp hodd, Int.cast_one, mul_one, hc0]
    | succ j' =>
      have hderiv := UH_deriv_modX p N (j' + 1) hjN
      rw [coeff_X_mul, coeff_derivative] at hderiv
      have hrec : ((∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * X ^ k) * (Uq * Hq)).coeff (j' + 1) =
          ∑ k ∈ Finset.Icc 1 (j' + 1),
            ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * (Uq * Hq).coeff (j' + 1 - k) := by
        rw [coeff_mul_range, Finset.sum_range_succ']
        have hz0 : (∑ k ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * X ^ k).coeff 0 = 0 := by
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [hz0, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro a1 _ a2 _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hklt := Finset.mem_range.mp hk
          have hkN : k + 1 ≤ N := by omega
          have h1 : (∑ m ∈ Finset.Icc 1 N, C ((-1 : ℚ) ^ m * (ez m : ℚ) / 2) * X ^ m).coeff (k + 1) =
              (-1 : ℚ) ^ (k + 1) * (ez (k + 1) : ℚ) / 2 := by
            rw [finsetSum_coeff, Finset.sum_eq_single (k + 1)]
            · rw [coeff_C_mul_X_pow, if_pos rfl]
            · intro m _ hm; rw [coeff_C_mul_X_pow, if_neg hm.symm]
            · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
          rw [h1, show j' + 1 - (k + 1) = j' - k by omega]
      rw [hrec] at hderiv
      have hcj := hc (j' + 1) (by omega)
      have hmatch : ∑ k ∈ Finset.Icc 1 (j' + 1),
            ((-1 : ℚ) ^ k * (ez k : ℚ) / 2) * (Uq * Hq).coeff (j' + 1 - k) =
          ∑ k ∈ Finset.Icc 1 (j' + 1),
            (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (j' + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        rw [ih (j' + 1 - k) (by omega) (by omega), E_eq_ez E hE0 hE k]
        field_simp
      rw [hmatch, ← hcj] at hderiv
      have hj0 : ((j' : ℚ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hj0 (by push_cast at hderiv ⊢; linarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1190-L1207 (via LTS Wiki)
private lemma c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
    (p n : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsPMulPInt p (c n - ((U p n).coeff n : ℚ)) := by
  rw [← UH_coeff_eq_c E c hE0 hE hc0 hc p n hp hodd n le_rfl,
    coeff_mul_range, Finset.sum_range_succ,
    Nat.sub_self, hPoly_coeff_zero p n hp hodd, mul_one, coeff_map, Int.coe_castRingHom,
    add_sub_cancel_right]
  refine isPMulPInt_sum p hp _ _ fun x hx => ?_
  have hxn : x < n := Finset.mem_range.mp hx
  exact isPMulPInt_mul_left p hp
    (by rw [coeff_map, Int.coe_castRingHom]; exact isPInt_int' p hp _)
    ((hPoly_props p n (n - x) hp hodd).2 (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1209-L1250 (via LTS Wiki)
private lemma dvd_num_iff_dvd_int (p : ℕ) (hp : p.Prime) (x : ℚ) (u : ℤ)
    (h : IsPMulPInt p (x - (u : ℚ))) : (p : ℤ) ∣ x.num ↔ (p : ℤ) ∣ u := by
  have hx : IsPInt p x := by
    rw [show x = (u : ℚ) + (x - (u : ℚ)) by ring]
    exact isPInt_add p hp (isPInt_int' p hp u) (isPMulPInt_isPInt p hp h)
  rcases h with ⟨y, hy, hEq⟩
  rw [isPInt_iff p hp] at hy
  rcases hy with ⟨a, b, hbpos, hnd, rfl⟩
  have hcross : (x.num : ℚ) * (b : ℚ) =
      (((u * (b : ℤ) + (p : ℤ) * a) : ℤ) : ℚ) * (x.den : ℚ) := by
    have h1 : x * (b : ℚ) = (u : ℚ) * (b : ℚ) + (p : ℚ) * (a : ℚ) := by
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
      have hx2 : x = (u : ℚ) + (p : ℚ) * ((a : ℚ) / (b : ℚ)) := by linarith
      rw [hx2]
      field_simp
    have h2 : x * (x.den : ℚ) = (x.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den x]
      exact div_mul_cancel₀ _ (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)
    calc (x.num : ℚ) * (b : ℚ) = x * (x.den : ℚ) * (b : ℚ) := by rw [h2]
      _ = (x * (b : ℚ)) * (x.den : ℚ) := by ring
      _ = ((u : ℚ) * (b : ℚ) + (p : ℚ) * (a : ℚ)) * (x.den : ℚ) := by rw [h1]
      _ = _ := by push_cast; ring
  have hcrossZ : x.num * (b : ℤ) = (u * (b : ℤ) + (p : ℤ) * a) * (x.den : ℤ) := by
    exact_mod_cast hcross
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd_b : ¬ (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hnd
  have hnd_den : ¬ (p : ℤ) ∣ (x.den : ℤ) := by exact_mod_cast hx
  constructor
  · intro hnum
    have hd1 : (p : ℤ) ∣ (u * (b : ℤ) + (p : ℤ) * a) * (x.den : ℤ) := by
      rw [← hcrossZ]; exact dvd_mul_of_dvd_left hnum _
    rcases hp_int.dvd_or_dvd hd1 with hsum | hden
    · have hu : (p : ℤ) ∣ u * (b : ℤ) := by
        have := dvd_sub hsum (dvd_mul_right (p : ℤ) a)
        simpa using this
      exact (hp_int.dvd_or_dvd hu).resolve_right hnd_b
    · exact absurd hden hnd_den
  · intro hu
    have hd1 : (p : ℤ) ∣ x.num * (b : ℤ) := by
      rw [hcrossZ]
      exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_right (p : ℤ) a)) _
    exact (hp_int.dvd_or_dvd hd1).resolve_right hnd_b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1252-L1273 (via LTS Wiki)
private lemma prod_X_sub_C_dvd_of_roots {F : Type*} [Field F] :
    ∀ (s : Finset F) (f : Polynomial F), (∀ r ∈ s, f.IsRoot r) →
      (∏ r ∈ s, (X - C r)) ∣ f := by
  classical
  intro s f hf
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : (∏ r ∈ s, (X - C r)) ∣ f := ih f (fun r hr => hf r (Finset.mem_insert_of_mem hr))
    rcases hf' with ⟨g, hg⟩
    have hfa : f.eval a = 0 := hf a (Finset.mem_insert_self a s)
    rw [hg, eval_mul] at hfa
    have hprod_ne : (∏ r ∈ s, (X - C r)).eval a ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro r hr
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun har => ha (har ▸ hr)
    have hga : g.IsRoot a := (mul_eq_zero.mp hfa).resolve_left hprod_ne
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hga
    refine ⟨q, ?_⟩
    rw [Finset.prod_insert ha, hg, hq]
    ring

private noncomputable def revPoly {R : Type*} [Semiring R] (m : ℕ) (f : Polynomial R) : Polynomial R :=
  ∑ d ∈ Finset.range (m + 1), C (f.coeff (m - d)) * X ^ d

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1278-L1290 (via LTS Wiki)
private lemma revPoly_coeff {R : Type*} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
    (revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0 := by
  unfold revPoly
  rw [finsetSum_coeff]
  by_cases hd : d ≤ m
  · rw [if_pos hd, Finset.sum_eq_single d]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hi; rw [coeff_C_mul_X_pow, if_neg hi.symm]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · rw [if_neg hd, Finset.sum_eq_zero]
    intro i hi
    have := Finset.mem_range.mp hi
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1292-L1356 (via LTS Wiki)
private lemma revPoly_mul {R : Type*} [CommRing R] (a b : ℕ) (f g : Polynomial R)
    (hf : ∀ i, a < i → f.coeff i = 0) (hg : ∀ j, b < j → g.coeff j = 0) :
    revPoly (a + b) (f * g) = revPoly a f * revPoly b g := by
  ext d
  rw [revPoly_coeff, coeff_mul_range]
  by_cases hd : d ≤ a + b
  · rw [if_pos hd, coeff_mul_range]
    have hcongr1 : ∑ x ∈ Finset.range (a + b - d + 1), f.coeff x * g.coeff (a + b - d - x) =
        ∑ x ∈ (Finset.range (a + b - d + 1)).filter (fun x => x ≤ a ∧ a + b - d - x ≤ b),
          f.coeff x * g.coeff (a + b - d - x) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (a + b - d + 1))
        (fun x => x ≤ a ∧ a + b - d - x ≤ b)]
      have hz : ∑ x ∈ (Finset.range (a + b - d + 1)).filter
          (fun x => ¬ (x ≤ a ∧ a + b - d - x ≤ b)), f.coeff x * g.coeff (a + b - d - x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        by_cases h1 : x ≤ a
        · rw [hg (a + b - d - x) (by omega), mul_zero]
        · rw [hf x (by omega), zero_mul]
      rw [hz, add_zero]
    rw [hcongr1]
    have hcongr2 : ∑ x ∈ Finset.range (d + 1), (revPoly a f).coeff x * (revPoly b g).coeff (d - x) =
        ∑ x ∈ (Finset.range (d + 1)).filter (fun x => x ≤ a ∧ d - x ≤ b),
          f.coeff (a - x) * g.coeff (b - (d - x)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
        (fun x => x ≤ a ∧ d - x ≤ b)]
      have hz : ∑ x ∈ (Finset.range (d + 1)).filter
          (fun x => ¬ (x ≤ a ∧ d - x ≤ b)),
          (revPoly a f).coeff x * (revPoly b g).coeff (d - x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        rw [revPoly_coeff, revPoly_coeff]
        by_cases h1 : x ≤ a
        · have hnot : ¬ d - x ≤ b := fun h2 => hx.2 ⟨h1, h2⟩
          rw [if_pos h1, if_neg hnot, mul_zero]
        · rw [if_neg h1, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      rw [revPoly_coeff, revPoly_coeff, if_pos hx.2.1, if_pos hx.2.2]
    rw [hcongr2]
    refine Finset.sum_bij (fun x _ => a - x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      omega
    · intro x1 h1 x2 h2 h
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨a - u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩,
        by omega⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      rw [show b - (d - (a - x)) = a + b - d - x by omega, show a - (a - x) = x by omega]
  · rw [if_neg hd]
    symm
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxd : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [revPoly_coeff, revPoly_coeff]
    by_cases h1 : x ≤ a
    · have hnot : ¬ d - x ≤ b := by omega
      rw [if_pos h1, if_neg hnot, mul_zero]
    · rw [if_neg h1, zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1358-L1489 (via LTS Wiki)
private lemma prod_one_add_X_eq (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    let t := (p - 1) / 2
    ∏ j ∈ Finset.range t, (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) =
      1 - C ((-1 : ZMod p) ^ t) * X ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  set t := (p - 1) / 2
  have hp_eq : p = 2 * t + 1 := by
    obtain ⟨t', ht'⟩ := hodd
    omega
  have ht1 : 1 ≤ t := by
    have := hp.two_le
    omega
  let r : ℕ → ZMod p := fun j => ((2 * j + 1 : ℕ) : ZMod p) ^ 2
  have hinj : Set.InjOn r ↑(Finset.range t) := by
    intro j hj k hk heq
    simp only [Finset.coe_range, Set.mem_Iio] at hj hk
    have hjt : j < t := hj
    have hkt : k < t := hk
    have hsq : ((2 * j + 1 : ℕ) : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) ∨
        ((2 * j + 1 : ℕ) : ZMod p) = -((2 * k + 1 : ℕ) : ZMod p) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp heq
    rcases hsq with h1 | h2
    · have hd : (p : ℤ) ∣ (2 * j + 1 : ℤ) - (2 * k + 1 : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [sub_eq_zero] using h1
      have hp_z : (p : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hp_eq
      obtain ⟨m, hm⟩ := hd
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos <;> nlinarith
    · have hd : (p : ℤ) ∣ (2 * j + 1 : ℤ) + (2 * k + 1 : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h2' : ((2 * j + 1 : ℕ) : ZMod p) + ((2 * k + 1 : ℕ) : ZMod p) = 0 := by
          rw [h2, neg_add_cancel]
        push_cast at h2' ⊢
        exact h2'
      have hpos : (0 : ℤ) < (2 * j + 1 : ℤ) + (2 * k + 1 : ℤ) := by positivity
      have hlt : (2 * j + 1 : ℤ) + (2 * k + 1 : ℤ) < 2 * (p : ℤ) := by omega
      obtain ⟨m, hm⟩ := hd
      have hm_eq : m = 1 := by nlinarith
      subst hm_eq
      omega
  set S := (Finset.range t).image r
  have hprod_S : ∏ x ∈ S, (X - C x) = ∏ j ∈ Finset.range t, (X - C (r j)) :=
    Finset.prod_image hinj
  have hroots : ∀ x ∈ S, ((X : Polynomial (ZMod p)) ^ t - 1).IsRoot x := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, rfl⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    have hne : ((2 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (by omega) h0
      omega
    rw [show r j ^ t = ((2 * j + 1 : ℕ) : ZMod p) ^ (p - 1) by
      dsimp [r]; rw [← pow_mul, show 2 * t = p - 1 by omega]]
    exact ZMod.pow_card_sub_one_eq_one hne
  have hdvd : (∏ j ∈ Finset.range t, (X - C (r j))) ∣ (X : Polynomial (ZMod p)) ^ t - 1 := by
    rw [← hprod_S]
    exact prod_X_sub_C_dvd_of_roots S _ hroots
  have hmon1 : (∏ j ∈ Finset.range t, (X - C (r j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hmon2 : ((X : Polynomial (ZMod p)) ^ t - 1).Monic :=
    monic_X_pow_sub_C 1 (by omega : t ≠ 0)
  have hdeg1 : (∏ j ∈ Finset.range t, (X - C (r j))).natDegree = t := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  have hdeg2 : ((X : Polynomial (ZMod p)) ^ t - 1).natDegree = t := by
    rw [← C_1]
    exact natDegree_X_pow_sub_C
  rcases hdvd with ⟨q, hq⟩
  have hq_mon : q.Monic := by
    have hlc := congrArg leadingCoeff hq
    rw [hmon2.leadingCoeff, leadingCoeff_mul, hmon1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq0 : q ≠ 0 := hq_mon.ne_zero
  have hprod_ne : (∏ j ∈ Finset.range t, (X - C (r j))) ≠ 0 := hmon1.ne_zero
  have hdeg_q : q.natDegree = 0 := by
    have hdeg := congrArg natDegree hq
    rw [hdeg2, natDegree_mul hprod_ne hq0, hdeg1] at hdeg
    omega
  have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_mon hdeg_q
  rw [hq1, mul_one] at hq
  have hrev_prod : ∀ k ≤ t,
      revPoly k (∏ j ∈ Finset.range k, (X - C (r j))) =
        ∏ j ∈ Finset.range k, (1 - C (r j) * X) := by
    intro k hk_le
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, revPoly, zero_add, Finset.sum_range_one,
        Nat.sub_zero, coeff_one_zero, C_1, pow_zero, mul_one]
    | succ k ihk =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ihk (by omega)]
      rw [revPoly_mul k 1 (∏ j ∈ Finset.range k, (X - C (r j))) (X - C (r k))]
      · congr 1
        have hc1 : (X - C (r k)).coeff 1 = 1 := by simp [coeff_sub, coeff_X]
        have hc0 : (X - C (r k)).coeff 0 = -r k := by simp [coeff_sub, coeff_X]
        rw [revPoly, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
          pow_zero, pow_one, mul_one, hc1, hc0, C_1, C_neg]
        ring
      · intro i hi
        apply coeff_eq_zero_of_natDegree_lt
        have hm' : (∏ j ∈ Finset.range k, (X - C (r j))).natDegree = k := by
          rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
          simp
        omega
      · intro j hj
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_X_sub_C]; omega
  have ht0 : t ≠ 0 := by omega
  have hrev_xt : revPoly t ((X : Polynomial (ZMod p)) ^ t - 1) = 1 - X ^ t := by
    ext d
    simp only [revPoly_coeff, coeff_sub, coeff_one, coeff_X_pow]
    by_cases hd0 : d = 0
    · subst hd0; simp [ht0, ht0.symm]
    · by_cases hdt : d = t
      · subst hdt; simp [ht0, ht0.symm]
      · by_cases hdle : d ≤ t
        · have h1 : t - d ≠ 0 := by omega
          have h2 : t - d ≠ t := by omega
          simp [hdle, hd0, hdt, h1, h2]
        · simp [hdle, hd0, hdt]
  have hmain := hrev_prod t le_rfl
  rw [← hq, hrev_xt] at hmain
  have hcomp := congrArg (fun f => f.comp (-X)) hmain
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp] at hcomp
  convert hcomp.symm using 1
  · refine Finset.prod_congr rfl fun j _ => by ring
  · have hnegX : ((-X : Polynomial (ZMod p))) ^ t = C ((-1 : ZMod p) ^ t) * X ^ t := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
    rw [hnegX]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1491-L1702 (via LTS Wiki)
private lemma U_mod_p_coeff (p n : ℕ) (hp : p.Prime) (hodd : Odd p) :
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2
    ((U p n).coeff n : ZMod p) =
      ∑ i ∈ Finset.range (n / t + 1), ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := (p - 1) / 2
  set Q : Polynomial (ZMod p) :=
    ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2
  set f : ℕ → Polynomial (ZMod p) := fun j => 1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X
  set g : ℕ → Polynomial (ZMod p) := fun j => (G n j).map (Int.castRingHom (ZMod p))
  have hPtot : ∏ j ∈ Finset.range t, f j = 1 - C ((-1 : ZMod p) ^ t) * X ^ t :=
    prod_one_add_X_eq p hp hodd
  have hUz : (U p n).map (Int.castRingHom (ZMod p)) = ∏ j ∈ Finset.range t, g j := by
    rw [U, Polynomial.map_prod]
  have hpair : ∀ j ∈ Finset.range t,
      ModX n (f j * g j) (if j % 2 = 1 then f j ^ 2 else 1) := by
    intro j _
    by_cases hj : j % 2 = 1
    · rw [if_pos hj]
      have hgj : g j = f j := by
        simp only [g, f, G, if_pos hj, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom]
        push_cast; rfl
      rw [hgj, pow_two]
      exact modX_refl n _
    · rw [if_neg hj]
      have hgj : g j = ∑ m ∈ Finset.range (n + 1),
          C ((-(((2 * j + 1 : ℕ) : ZMod p) ^ 2)) ^ m) * X ^ m := by
        simp only [g, G, if_neg hj, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; rfl
      rw [hgj]
      set rj : ZMod p := ((2 * j + 1 : ℕ) : ZMod p) ^ 2
      intro d hd
      rw [coeff_one]
      have hmul : (1 + C rj * X) * (∑ m ∈ Finset.range (n + 1), C ((-rj) ^ m) * X ^ m) =
          (∑ m ∈ Finset.range (n + 1), C ((-rj) ^ m) * X ^ m) -
          (∑ m ∈ Finset.range (n + 1), C ((-rj) ^ (m + 1)) * X ^ (m + 1)) := by
        rw [add_mul, one_mul]
        have heq : C rj * X * ∑ m ∈ Finset.range (n + 1), C ((-rj) ^ m) * X ^ m =
            - ∑ m ∈ Finset.range (n + 1), C ((-rj) ^ (m + 1)) * X ^ (m + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_succ, C_mul, C_neg]
          ring
        rw [heq, ← sub_eq_add_neg]
      rw [hmul, coeff_sub, finsetSum_coeff, finsetSum_coeff]
      cases d with
      | zero =>
        rw [if_pos rfl]
        have h1 : ∑ m ∈ Finset.range (n + 1), (C ((-rj) ^ m) * X ^ m).coeff 0 = 1 := by
          rw [Finset.sum_eq_single 0]
          · rw [coeff_C_mul_X_pow, if_pos rfl, pow_zero]
          · intro m _ hm0; rw [coeff_C_mul_X_pow, if_neg hm0.symm]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
        have h2 : ∑ m ∈ Finset.range (n + 1), (C ((-rj) ^ (m + 1)) * X ^ (m + 1)).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [h1, h2, sub_zero]
      | succ d' =>
        rw [if_neg (Nat.succ_ne_zero d')]
        have h1 : ∑ m ∈ Finset.range (n + 1), (C ((-rj) ^ m) * X ^ m).coeff (d' + 1) =
            (-rj) ^ (d' + 1) := by
          rw [Finset.sum_eq_single (d' + 1)]
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro m _ hm; rw [coeff_C_mul_X_pow, if_neg hm.symm]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        have h2 : ∑ m ∈ Finset.range (n + 1), (C ((-rj) ^ (m + 1)) * X ^ (m + 1)).coeff (d' + 1) =
            (-rj) ^ (d' + 1) := by
          rw [Finset.sum_eq_single d']
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro m _ hm; rw [coeff_C_mul_X_pow, if_neg (show d' + 1 ≠ m + 1 by omega)]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        rw [h1, h2, sub_self]
  have hprod_mod : ModX n ((∏ j ∈ Finset.range t, f j) * (∏ j ∈ Finset.range t, g j)) Q := by
    rw [← Finset.prod_mul_distrib]
    have hrec : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.range t) →
        ModX n (∏ j ∈ s, (f j * g j)) (∏ j ∈ s, if j % 2 = 1 then f j ^ 2 else 1) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [modX_refl]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact modX_mul (hpair a (hs a (Finset.mem_insert_self a s)))
          (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))
    have hq_eq : (∏ j ∈ Finset.range t, if j % 2 = 1 then f j ^ 2 else 1) = Q := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [← hq_eq]
    exact hrec (Finset.range t) (fun _ hj => hj)
  rw [hPtot, ← hUz] at hprod_mod
  set s := (-1 : ZMod p) ^ t
  set InvT : Polynomial (ZMod p) := ∑ i ∈ Finset.range (n / t + 1), C (s ^ i) * X ^ (i * t)
  have ht1 : 1 ≤ t := by
    have := hp.two_le; obtain ⟨t', ht'⟩ := hodd; omega
  have hInv : ModX n (InvT * (1 - C s * X ^ t)) 1 := by
    intro d hd
    have hmul : InvT * (1 - C s * X ^ t) =
        (∑ i ∈ Finset.range (n / t + 1), C (s ^ i) * X ^ (i * t)) -
        (∑ i ∈ Finset.range (n / t + 1), C (s ^ (i + 1)) * X ^ ((i + 1) * t)) := by
      rw [mul_sub, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, show (i + 1) * t = i * t + t by ring, pow_add, C_mul]
      ring
    rw [hmul, coeff_sub, finsetSum_coeff, finsetSum_coeff, coeff_one]
    by_cases hdiv : t ∣ d
    · rcases hdiv with ⟨q, rfl⟩
      have hqt : q ≤ n / t := (Nat.le_div_iff_mul_le ht1).mpr (by rw [mul_comm]; exact hd)
      cases q with
      | zero =>
        rw [mul_zero, if_pos rfl]
        have h1 : ∑ i ∈ Finset.range (n / t + 1), (C (s ^ i) * X ^ (i * t)).coeff 0 = 1 := by
          rw [Finset.sum_eq_single 0]
          · rw [coeff_C_mul_X_pow, if_pos (by simp), pow_zero]
          · intro i _ hi
            have hmul_pos := Nat.mul_pos (Nat.pos_of_ne_zero hi) ht1
            rw [coeff_C_mul_X_pow, if_neg (Ne.symm hmul_pos.ne')]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
        have h2 : ∑ i ∈ Finset.range (n / t + 1), (C (s ^ (i + 1)) * X ^ ((i + 1) * t)).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [coeff_C_mul_X_pow, if_neg (Ne.symm (Nat.mul_pos (Nat.succ_pos i) ht1).ne')]
        rw [h1, h2, sub_zero]
      | succ q' =>
        rw [if_neg (Nat.mul_pos ht1 (Nat.succ_pos q')).ne']
        have h1 : ∑ i ∈ Finset.range (n / t + 1), (C (s ^ i) * X ^ (i * t)).coeff (t * (q' + 1)) =
            s ^ (q' + 1) := by
          rw [Finset.sum_eq_single (q' + 1)]
          · rw [coeff_C_mul_X_pow, if_pos (mul_comm _ _)]
          · intro i _ hi
            rw [coeff_C_mul_X_pow, if_neg (fun h => hi (Nat.eq_of_mul_eq_mul_right ht1 (h.symm.trans (mul_comm _ _))))]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        have h2 : ∑ i ∈ Finset.range (n / t + 1),
              (C (s ^ (i + 1)) * X ^ ((i + 1) * t)).coeff (t * (q' + 1)) = s ^ (q' + 1) := by
          rw [Finset.sum_eq_single q']
          · rw [coeff_C_mul_X_pow, if_pos (mul_comm _ _)]
          · intro i _ hi
            rw [coeff_C_mul_X_pow, if_neg (fun h => hi (by have := Nat.eq_of_mul_eq_mul_right ht1 (h.symm.trans (mul_comm _ _)); omega))]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        rw [h1, h2, sub_self]
    · have hd0 : d ≠ 0 := fun h0 => hdiv (h0 ▸ dvd_zero t)
      rw [if_neg hd0]
      have h1 : ∑ i ∈ Finset.range (n / t + 1), (C (s ^ i) * X ^ (i * t)).coeff d = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (fun h => hdiv ⟨i, by rw [h, mul_comm]⟩)]
      have h2 : ∑ i ∈ Finset.range (n / t + 1), (C (s ^ (i + 1)) * X ^ ((i + 1) * t)).coeff d = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (fun h => hdiv ⟨i + 1, by rw [h, mul_comm]⟩)]
      rw [h1, h2, sub_self]
  have hU_eq_IQ : ModX n ((U p n).map (Int.castRingHom (ZMod p))) (InvT * Q) := by
    have h1 := modX_mul (modX_refl n InvT) hprod_mod
    have h2 := modX_mul hInv (modX_refl n ((U p n).map (Int.castRingHom (ZMod p))))
    rw [one_mul] at h2
    rw [← mul_assoc] at h1
    exact modX_trans (modX_symm h2) h1
  have hc_n : ((U p n).coeff n : ZMod p) = (InvT * Q).coeff n := by
    have h0 := hU_eq_IQ n le_rfl
    rw [coeff_map] at h0
    exact h0
  rw [hc_n, coeff_mul_range]
  have hfilter : ∑ x ∈ Finset.range (n + 1), InvT.coeff x * Q.coeff (n - x) =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => t ∣ x),
        InvT.coeff x * Q.coeff (n - x) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun x => t ∣ x)]
    have hz : ∑ x ∈ (Finset.range (n + 1)).filter (fun x => ¬ t ∣ x),
        InvT.coeff x * Q.coeff (n - x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      have hinv0 : InvT.coeff x = 0 := by
        unfold InvT
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul_X_pow, if_neg (fun h => hx.2 ⟨i, by rw [h, mul_comm]⟩)]
      rw [hinv0, zero_mul]
    rw [hz, add_zero]
  rw [hfilter]
  refine Finset.sum_bij (fun x _ => x / t) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx.2 with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left _ ht1]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht1).mpr (by rw [mul_comm]; omega))
  · intro x1 h1 x2 h2 h
    simp only [Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨q1, rfl⟩
    rcases h2.2 with ⟨q2, rfl⟩
    rw [Nat.mul_div_cancel_left _ ht1, Nat.mul_div_cancel_left _ ht1] at h
    rw [h]
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hit : i * t ≤ n := by
      have := (Nat.le_div_iff_mul_le ht1).mp (by omega : i ≤ n / t)
      simpa [mul_comm] using this
    refine ⟨i * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, mul_comm i t⟩⟩, ?_⟩
    exact Nat.mul_div_cancel _ ht1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx.2 with ⟨i, rfl⟩
    rw [Nat.mul_div_cancel_left _ ht1]
    have hile : i ≤ n / t := (Nat.le_div_iff_mul_le ht1).mpr (by rw [mul_comm]; omega)
    have hcoeff : InvT.coeff (t * i) = s ^ i := by
      unfold InvT
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · rw [coeff_C_mul_X_pow, if_pos (mul_comm _ _)]
      · intro j _ hj
        rw [coeff_C_mul_X_pow, if_neg (fun h => hj (Nat.eq_of_mul_eq_mul_right ht1 (h.symm.trans (mul_comm _ _))))]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    rw [hcoeff, mul_comm t i]

end OEIS_A280443_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a280443.R1.H1.lean#L1706-L1712 (via LTS Wiki)
theorem A280443.mod_characterization :
  ∀ E c : ℕ → ℚ, E 0 = 1 →
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0) →
    c 0 = 1 →
    (∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k)) →
    ∀ p n : ℕ, p.Prime → Odd p → 1 ≤ n →
    (((p : ℤ) ∣ (c n).num) ↔
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    (∑ i ∈ Finset.range (n / t + 1),
      ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t)) = 0) := by
  intro E c hE0 hE hc0 hc p n hp hodd _
  have hdvd := OEIS_A280443_H1.dvd_num_iff_dvd_int p hp (c n) ((OEIS_A280443_H1.U p n).coeff n)
    (OEIS_A280443_H1.c_sub_U_isPMulPInt E c hE0 hE hc0 hc p n hp hodd)
  have hmod := OEIS_A280443_H1.U_mod_p_coeff p n hp hodd
  dsimp only at hmod
  rw [hdvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hmod]


namespace A280443

def ratio (x : ℚ) (m : ℕ) : ℤ := x.num / (x / (m : ℚ)).num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a280443.R1.lean#L16-L43 (via LTS Wiki)
lemma ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) :
    ratio x m = (Nat.gcd x.num.natAbs m : ℤ) := by
  let g := (x.den * (m : ℤ)).gcd x.num
  have pos : (0 : ℤ) < x.den * (m : ℤ) := by positivity
  have hnum : (x / (m : ℚ)).num = x.num / (g : ℤ) := by
    rw [Rat.div_def', Rat.num_divInt]
    simp [g, Int.sign_eq_one_of_pos pos]
  have hg : (g : ℤ) ∣ x.num := Int.gcd_dvd_right _ _
  have cancel := Int.ediv_mul_cancel hg
  have hz : x.num / (g : ℤ) ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at cancel
    exact hx cancel.symm
  have geq : g = Nat.gcd x.num.natAbs m := by
    dsimp [g]
    rw [Int.gcd_eq_natAbs, Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rw [Nat.mul_comm, x.reduced.symm.gcd_mul_right_cancel, Nat.gcd_comm]
  unfold ratio
  rw [hnum]
  nth_rw 1 [← cancel]
  rw [Int.mul_ediv_cancel_left _ hz, geq]

lemma ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) :
    ratio x m ≠ 1 := by simp [ratio, hx]

lemma ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) :
    ratio x m = 1 ↔ x.num ≠ 0 ∧ Nat.Coprime x.num.natAbs m := by
  by_cases hx : x.num = 0
  · simp [ratio, hx]
  · rw [ratio_eq_gcd x m hm hx]
    simp [hx, Nat.Coprime]

lemma ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
    ratio x m.factorial ≠ 1 ↔ ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (p:ℤ) ∣ x.num := by
  change (¬ ratio x m.factorial = 1) ↔ _
  rw [ratio_eq_one_iff x m.factorial (Nat.factorial_pos _), and_iff_right hx,
    Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p,hp,hd,hf⟩
    exact ⟨p,hp,hp.dvd_factorial.mp hf,Int.natCast_dvd.mpr hd⟩
  · rintro ⟨p,hp,hle,hd⟩
    exact ⟨p,hp,Int.natCast_dvd.mp hd,hp.dvd_factorial.mpr hle⟩

end A280443

namespace A280443
open Polynomial

def geomCoeff {R : Type*} [CommRing R] (t : ℕ) (α : R) (Q : Polynomial R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n / t + 1), α ^ i * Q.coeff (n - i * t)

lemma geomCoeff_step {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (n : ℕ) :
    geomCoeff t α Q (n+t) = Q.coeff (n+t) + α * geomCoeff t α Q n := by
  unfold geomCoeff
  rw [Nat.add_div_right _ ht, Finset.sum_range_succ']
  simp only [pow_zero, zero_mul, Nat.sub_zero, one_mul]
  rw [Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have he : n+t-(i+1)*t = n-i*t := by rw [Nat.add_mul, one_mul, Nat.add_sub_add_right]
  rw [he, pow_succ]
  ring

lemma geomCoeff_period {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    geomCoeff t α Q (n+t) = α * geomCoeff t α Q n := by
  rw [geomCoeff_step t ht α Q n, coeff_eq_zero_of_natDegree_lt (by omega), zero_add]

lemma geomCoeff_one_add_mul {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (k : ℕ) :
    geomCoeff t α Q (1+k*t) = α^k * geomCoeff t α Q 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1+(k+1)*t = (1+k*t)+t by ring,
      geomCoeff_period t ht α Q hQ _ (by omega), ih, pow_succ]
    ring

lemma geomCoeff_add_mul {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (α : R) (Q : Polynomial R) (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    geomCoeff t α Q (n+k*t) = α^k * geomCoeff t α Q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1)*t = (n+k*t)+t by ring,
      geomCoeff_period t ht α Q hQ _ (by omega), ih, pow_succ]
    ring

lemma odd_filter_card (t : ℕ) :
    ((Finset.range t).filter (fun j => j % 2 = 1)).card = t/2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with ht
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

lemma Q_degree (p t : ℕ) :
    (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2).natDegree ≤ t := by
  calc
    _ ≤ ∑ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        ((1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X) ^ 2).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ (Finset.range t).filter (fun j => j % 2 = 1), 2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply (natDegree_pow_le_of_le 2 (show
        (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X).natDegree ≤ 1 from ?_)).trans
      · norm_num
      · compute_degree
    _ = (t/2)*2 := by simp [odd_filter_card]
    _ ≤ t := Nat.div_mul_le_self _ _
end A280443
namespace A280443
open OEIS_A280443_H1

def scaledInteger : ℕ → ℤ
  | 0 => 1
  | n+1 => ∑ k : Fin (n+1),
      (n.descFactorial k : ℤ) * 2^k.val * (-1)^(k.val+1) * ez (k.val+1) *
        scaledInteger (n-k.val)

lemma scaledInteger_zero : scaledInteger 0 = 1 := by rw [scaledInteger]

lemma scaledInteger_succ (n : ℕ) :
    scaledInteger (n+1) = ∑ k ∈ Finset.range (n+1),
      (n.descFactorial k : ℤ) * 2^k * (-1)^(k+1) * ez (k+1) * scaledInteger (n-k) := by
  rw [scaledInteger, Fin.sum_univ_eq_sum_range (fun k =>
    (n.descFactorial k : ℤ) * 2^k * (-1)^(k+1) * ez (k+1) * scaledInteger (n-k))]

lemma ez_one : ez 1 = -1 := by norm_num [ez_succ]

lemma scaledInteger_odd (n : ℕ) : Odd (scaledInteger n) := by
  induction n with
  | zero => simp [scaledInteger_zero]
  | succ n ih =>
    rw [scaledInteger_succ, Finset.sum_range_succ']
    have hev : Even (∑ k ∈ Finset.range n,
        (n.descFactorial (k+1) : ℤ) * 2^(k+1) * (-1)^(k+1+1) * ez (k+1+1) *
          scaledInteger (n-(k+1))) := by
      apply Finset.even_sum
      intro k hk
      exact (((even_two.pow_of_ne_zero (by omega)).mul_left _).mul_right _).mul_right _ |>.mul_right _
    simpa [ez_one] using hev.add_odd ih

section Sequences
variable (E c : ℕ → ℚ)
variable (hE0 : E 0 = 1)
variable (hE : ∀ n : ℕ, 1 ≤ n →
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
variable (hc0 : c 0 = 1)
variable (hc : ∀ n : ℕ, 1 ≤ n →
  (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
    (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
include hE0 hE hc0 hc

omit hE0 hE hc0 in
lemma c_recurrence (n : ℕ) :
    (2*(n+1) : ℚ) * c (n+1) =
      ∑ k ∈ Finset.range (n+1), (-1)^(k+1) * E (k+1) * c (n-k) := by
  have hh := hc (n+1) (by omega)
  have hi : Finset.Icc 1 (n+1) = Finset.Ico 1 (n+2) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hi, Finset.sum_Ico_eq_sum_range] at hh
  simp only [show n+2-1=n+1 by omega, Nat.add_comm 1, Nat.add_sub_add_right] at hh
  have hh2 := congrArg (fun x : ℚ => 2*x) hh
  simp only [Finset.mul_sum] at hh2
  convert hh2 using 1
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k hk
    have hkq : (k+1 : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp


lemma scaledInteger_eq (n : ℕ) :
    (scaledInteger n : ℚ) = (2:ℚ)^n * (n.factorial:ℚ) * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [scaledInteger_zero, hc0]
    | succ n =>
      rw [scaledInteger_succ]
      push_cast
      have hh := c_recurrence E c hc n
      have heq : (2:ℚ)^(n+1) * ((n+1).factorial:ℚ) * c (n+1) =
          (2:ℚ)^n * (n.factorial:ℚ) * ((2*(n+1):ℚ)*c (n+1)) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [heq, hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [ih (n-k) (by omega), ← E_eq_ez E hE0 hE (k+1)]
      have hf : ((n-k).factorial:ℚ) * (n.descFactorial k:ℚ) = (n.factorial:ℚ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hkn
      have hp : (2:ℚ)^k * (2:ℚ)^(n-k) = (2:ℚ)^n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      calc
        _ = ((2:ℚ)^k * 2^(n-k)) * (((n-k).factorial:ℚ) * (n.descFactorial k:ℚ)) *
              ((-1)^(k+1) * E (k+1) * c (n-k)) := by ring
        _ = _ := by rw [hf, hp]

lemma numerator_odd (n : ℕ) : Odd (c n).num := by
  have hscale : (2^n * (n.factorial:ℤ)) ≠ 0 := by positivity
  have heq : c n = Rat.divInt (scaledInteger n) (2^n * n.factorial) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [scaledInteger_eq E c hE0 hE hc0 hc n]
    field_simp
  have hd : (c n).num ∣ scaledInteger n := heq ▸ Rat.num_dvd _ hscale
  obtain ⟨z,hz⟩ := hd
  have ho := scaledInteger_odd n
  rw [hz] at ho
  exact Int.Odd.of_mul_left ho

lemma numerator_ne_zero (n : ℕ) : (c n).num ≠ 0 := by
  have ho := numerator_odd E c hE0 hE hc0 hc n
  intro hz
  simp [hz] at ho

end Sequences
end A280443
namespace A280443

section Sequences
variable (E c : ℕ → ℚ)
variable (hE0 : E 0 = 1)
variable (hE : ∀ n : ℕ, 1 ≤ n →
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
variable (hc0 : c 0 = 1)
variable (hc : ∀ n : ℕ, 1 ≤ n →
  (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
    (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))

include hE0 hE hc0 hc
lemma c_one : c 1 = 1/2 := by
  have he := hE 1 (by omega)
  norm_num [Finset.sum_range_succ, hE0] at he
  have h := hc 1 (by omega)
  norm_num [hc0] at h
  linarith

lemma c_two : c 2 = 11/8 := by
  have he1 := hE 1 (by omega)
  norm_num [Finset.sum_range_succ, hE0] at he1
  have he2 := hE 2 (by omega)
  norm_num [Finset.sum_range_succ, hE0, Nat.choose] at he2
  have h1 := c_one E c hE0 hE hc0 hc
  have h2 := c_recurrence E c hc 1
  norm_num [Finset.sum_range_succ, hc0, h1] at h2
  nlinarith

lemma prime_dvd_numerator_periodic (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (p:ℤ) ∣ (c (n+k*((p-1)/2))).num ↔ (p:ℤ) ∣ (c n).num := by
  let : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  let Q : Polynomial (ZMod p) :=
    ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + Polynomial.C (((2*j+1:ℕ):ZMod p)^2) * Polynomial.X)^2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hd : Q.natDegree ≤ t := Q_degree p t
  have h0 := mod_characterization E c hE0 hE hc0 hc p n hp ho hn
  have hk := mod_characterization E c hE0 hE hc0 hc p (n+k*t) hp ho (by omega)
  change ((p:ℤ) ∣ (c n).num ↔ geomCoeff t ((-1:ZMod p)^t) Q n = 0) at h0
  change ((p:ℤ) ∣ (c (n+k*t)).num ↔ geomCoeff t ((-1:ZMod p)^t) Q (n+k*t) = 0) at hk
  rw [hk, h0, geomCoeff_add_mul t ht _ Q hd n hn k]
  have hnonzero : (((-1:ZMod p)^t)^k) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  simp only [mul_eq_zero, hnonzero, false_or]

lemma prime_avoids_one_progression (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ¬ (p : ℤ) ∣ (c (1 + k*((p-1)/2))).num := by
  let : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  let Q : Polynomial (ZMod p) :=
    ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hd : Q.natDegree ≤ t := Q_degree p t
  have h1 := mod_characterization E c hE0 hE hc0 hc p 1 hp ho (by omega)
  have hn := mod_characterization E c hE0 hE hc0 hc p (1+k*t) hp ho (by omega)
  change ((p : ℤ) ∣ (c 1).num ↔ geomCoeff t ((-1 : ZMod p)^t) Q 1 = 0) at h1
  change ((p : ℤ) ∣ (c (1+k*t)).num ↔ geomCoeff t ((-1 : ZMod p)^t) Q (1+k*t) = 0) at hn
  have hnot : ¬ (p : ℤ) ∣ (c 1).num := by
    rw [c_one E c hE0 hE hc0 hc]
    norm_num
    exact_mod_cast hp.not_dvd_one
  rw [hn, geomCoeff_one_add_mul t ht _ Q hd k]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (mt h1.mpr hnot)

lemma avoids_finite_odd_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num := by
  let L := ∏ p ∈ P, (p-1)/2
  have hL : 0 < L := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨hprime, hodd⟩ := hP p hp
    have hp2 := hprime.two_le
    obtain ⟨j,hj⟩ := hodd
    omega
  refine ⟨1+B*L, ?_, ?_⟩
  · nlinarith
  · intro p hp
    obtain ⟨hprime, hodd⟩ := hP p hp
    have hdiv : (p-1)/2 ∣ L := Finset.dvd_prod_of_mem (fun p => (p-1)/2) hp
    obtain ⟨k,hk⟩ := hdiv
    have heq : 1+B*L = 1+(B*k)*((p-1)/2) := by rw [hk]; ring
    rw [heq]
    exact prime_avoids_one_progression E c hE0 hE hc0 hc p hprime hodd (B*k)

lemma avoids_finite_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num := by
  obtain ⟨n,hn,havoid⟩ := avoids_finite_odd_primes E c hE0 hE hc0 hc
    (P.filter Odd) (by
      intro p hp
      exact ⟨hP p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩) B
  refine ⟨n,hn,?_⟩
  intro p hp
  rcases (hP p hp).eq_two_or_odd with rfl | ho
  · intro hd
    have h0 := Int.emod_eq_zero_of_dvd hd
    have h1 := Int.odd_iff.mp (numerator_odd E c hE0 hE hc0 hc n)
    norm_num at h0
    omega
  · exact havoid p (Finset.mem_filter.mpr ⟨hp, Nat.odd_iff.mpr ho⟩)

lemma ratio_ne_one_iff_odd_prime (n : ℕ) :
    ratio (c n) (2*n).factorial ≠ 1 ↔
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2*n ∧ (p:ℤ) ∣ (c n).num := by
  rw [ratio_factorial_ne_one_iff _ _ (numerator_ne_zero E c hE0 hE hc0 hc n)]
  constructor
  · rintro ⟨p,hp,hle,hd⟩
    refine ⟨p,hp,?_,hle,hd⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · have h0 := Int.emod_eq_zero_of_dvd hd
      have h1 := Int.odd_iff.mp (numerator_odd E c hE0 hE hc0 hc n)
      norm_num at h0
      omega
    · exact Nat.odd_iff.mpr ho
  · rintro ⟨p,hp,ho,hle,hd⟩
    exact ⟨p,hp,hle,hd⟩

lemma ratio_eq_gcd_coeff (n : ℕ) :
    ratio (c n) (2*n).factorial = (Nat.gcd (c n).num.natAbs (2*n).factorial : ℤ) :=
  ratio_eq_gcd _ _ (Nat.factorial_pos _) (numerator_ne_zero E c hE0 hE hc0 hc n)

lemma tail_iff_polynomial_cover :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ratio (c n) (2*n).factorial ≠ 1) ↔
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ p ≤ 2*n ∧
      let t := (p-1)/2
      let Q : Polynomial (ZMod p) :=
        ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
          (1 + Polynomial.C (((2*j+1:ℕ):ZMod p)^2) * Polynomial.X)^2
      geomCoeff t ((-1:ZMod p)^t) Q n = 0) := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨p,hp,ho,hle,hd⟩ :=
      (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc n).mp (hN n hn)
    refine ⟨p,hp,ho,hle,?_⟩
    have hn1 : 1 ≤ n := by have := hp.two_le; omega
    exact (mod_characterization E c hE0 hE hc0 hc p n hp ho hn1).mp hd
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨p,hp,ho,hle,hzero⟩ := hN n hn
    apply (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc n).mpr
    refine ⟨p,hp,ho,hle,?_⟩
    have hn1 : 1 ≤ n := by have := hp.two_le; omega
    exact (mod_characterization E c hE0 hE hc0 hc p n hp ho hn1).mpr hzero

lemma progression_ne_one (k : ℕ) : ratio (c (7+5*k)) (2*(7+5*k)).factorial ≠ 1 := by
  apply (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc (7+5*k)).mpr
  refine ⟨11,by norm_num,by decide,by omega,?_⟩
  have hperiod := prime_dvd_numerator_periodic E c hE0 hE hc0 hc
    11 (by norm_num) (by decide) 2 (by omega) (k+1)
  have hnum : (11:ℤ) ∣ (c 2).num := by rw [c_two E c hE0 hE hc0 hc]; norm_num
  have hd := hperiod.mpr hnum
  have heq : 2+(k+1)*((11-1)/2) = 7+5*k := by omega
  simpa only [heq] using hd

lemma arbitrarily_large_nonones (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ratio (c n) (2*n).factorial ≠ 1 := by
  exact ⟨7+5*B, by omega, progression_ne_one E c hE0 hE hc0 hc B⟩

end Sequences
end A280443
namespace A280443
lemma first_drop (E c : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k):ℕ):ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n:ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k:ℚ) * ((-1)^k * E k / (2*k:ℚ)) * c (n-k)) :
    ratio (c 7) (2*7).factorial = 11 ∧ ratio (c 8) (2*8).factorial = 1 := by
  have he1 : E 1 = -1 := by
    have h := hE 1 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0] at h
    linarith
  have he2 : E 2 = 5 := by
    have h := hE 2 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1] at h
    linarith
  have he3 : E 3 = -61 := by
    have h := hE 3 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2] at h
    linarith
  have he4 : E 4 = 1385 := by
    have h := hE 4 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3] at h
    linarith
  have he5 : E 5 = -50521 := by
    have h := hE 5 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4] at h
    linarith
  have he6 : E 6 = 2702765 := by
    have h := hE 6 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5] at h
    linarith
  have he7 : E 7 = -199360981 := by
    have h := hE 7 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5, he6] at h
    linarith
  have he8 : E 8 = 19391512145 := by
    have h := hE 8 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5, he6, he7] at h
    linarith
  have hc1 : c 1 = 1/2 := by
    have h := c_recurrence E c hc 0
    norm_num [Finset.sum_range_succ, hc0, he1] at h
    linarith
  have hc2 : c 2 = 11/8 := by
    have h := c_recurrence E c hc 1
    norm_num [Finset.sum_range_succ, hc0, he1, he2, hc1] at h
    linarith
  have hc3 : c 3 = 173/16 := by
    have h := c_recurrence E c hc 2
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, hc1, hc2] at h
    linarith
  have hc4 : c 4 = 22931/128 := by
    have h := c_recurrence E c hc 3
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, hc1, hc2, hc3] at h
    linarith
  have hc5 : c 5 = 1319183/256 := by
    have h := c_recurrence E c hc 4
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, hc1, hc2, hc3, hc4] at h
    linarith
  have hc6 : c 6 = 233526463/1024 := by
    have h := c_recurrence E c hc 5
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, hc1, hc2, hc3, hc4, hc5] at h
    linarith
  have hc7 : c 7 = 29412432709/2048 := by
    have h := c_recurrence E c hc 6
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, he7, hc1, hc2, hc3, hc4, hc5, hc6] at h
    linarith
  have hc8 : c 8 = 39959591850371/32768 := by
    have h := c_recurrence E c hc 7
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, he7, he8, hc1, hc2, hc3, hc4, hc5, hc6, hc7] at h
    linarith
  norm_num [ratio, hc7, hc8, Nat.factorial]
end A280443
