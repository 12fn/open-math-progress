import Mathlib

/-!
# OEIS A070931: least nonnegative x^3 - k^2 equals least nonnegative x^2 - k^3

Source: https://oeis.org/A070931
Credit: Sudharsan Rajendiran

A070931 lists the numbers `k` such that the smallest integer value `≥ 0` of the form `x^3 - k^2`
equals the smallest integer value `≥ 0` of the form `x^2 - k^3` (equivalently
`⌈k^(2/3)⌉^3 - k^2 = ⌈k^(3/2)⌉^2 - k^3`), offset 1: `1, 64, 68, 120, 729, 4096, ...`.
Colin Barker conjectured (Jun 2017) the g.f.
`x(1 + 57x - 359x^2 + 953x^3 - 888x^4 + 1352x^5 - 895x^6 + 1001x^7 - 771x^8 + 325x^9 - 56x^10)/(1 - x)^7`
and the recurrence `a(n) = 7a(n-1) - 21a(n-2) + 35a(n-3) - 35a(n-4) + 21a(n-5) - 7a(n-6) + a(n-7)`
for `n > 11`. We state both, the g.f. as an identity of formal power series over `ℚ` with the
denominator multiplied across; since the offset is 1, the coefficient of `x^0` is taken to be `0`.

Conventions: the sequence consists of positive integers `k` (as in the PARI program, which starts
at `1`); `x` ranges over all integers; `a n` is the `n`-th such `k` in increasing order (`n ≥ 1`),
i.e. `Nat.nth P (n - 1)`.
-/

namespace OMA.S_oeis_a070931

/-- The smallest integer value `≥ 0` of the form `x^3 - k^2` with `x` an integer. -/
noncomputable def minCube (k : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ x : ℤ, x ^ 3 - (k : ℤ) ^ 2 = v}

/-- The smallest integer value `≥ 0` of the form `x^2 - k^3` with `x` an integer. -/
noncomputable def minSquare (k : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ x : ℤ, x ^ 2 - (k : ℤ) ^ 3 = v}

/-- The defining property of the terms of A070931. -/
def P (k : ℕ) : Prop := 1 ≤ k ∧ minCube k = minSquare k

/-- A070931(n), for `n ≥ 1`: the `n`-th positive integer `k` with `minCube k = minSquare k`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

end OMA.S_oeis_a070931


namespace OMA.A070931Work
open OMA.S_oeis_a070931

lemma minCube_eq_of_certificate (k c d : ℕ)
    (_hc : 0 < c) (hl : ((c : ℤ) - 1)^3 < (k : ℤ)^2)
    (he : (c : ℤ)^3 - (k : ℤ)^2 = (d : ℤ)) : minCube k = d := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(c : ℤ), he⟩, ?_⟩
  rintro v ⟨x, hx⟩
  have hcx : (c : ℤ) ≤ x := by
    by_contra h
    have hxle : x ≤ (c : ℤ) - 1 := by omega
    have hp : x^3 ≤ ((c : ℤ) - 1)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hxle
    have hv : (0 : ℤ) ≤ v := Int.natCast_nonneg _
    omega
  have hp : (c : ℤ)^3 ≤ x^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hcx
  exact_mod_cast (show (d : ℤ) ≤ v by omega)

lemma minSquare_eq_of_certificate (k s d : ℕ)
    (hs : 0 < s) (hl : ((s : ℤ) - 1)^2 < (k : ℤ)^3)
    (he : (s : ℤ)^2 - (k : ℤ)^3 = (d : ℤ)) : minSquare k = d := by
  apply IsLeast.csInf_eq
  refine ⟨⟨(s : ℤ), he⟩, ?_⟩
  rintro v ⟨x, hx⟩
  have hsa : (s : ℤ) ≤ |x| := by
    by_contra h
    have hle : |x| ≤ (s : ℤ) - 1 := by omega
    have h0 : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hp : |x|^2 ≤ ((s : ℤ) - 1)^2 := pow_le_pow_left₀ (abs_nonneg x) hle 2
    rw [sq_abs] at hp
    have hv : (0 : ℤ) ≤ v := Int.natCast_nonneg _
    omega
  have hp : (s : ℤ)^2 ≤ |x|^2 := pow_le_pow_left₀ (Int.natCast_nonneg _) hsa 2
  rw [sq_abs] at hp
  exact_mod_cast (show (d : ℤ) ≤ v by omega)

lemma sixth_power_mem (t : ℕ) (ht : 0 < t) : P (t^6) := by
  have hc : minCube (t^6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^3 - ((t^6 : ℕ) : ℤ)^2 = v})
    refine ⟨(t : ℤ)^4, ?_⟩
    push_cast
    ring
  have hs : minSquare (t^6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^2 - ((t^6 : ℕ) : ℤ)^3 = v})
    refine ⟨(t : ℤ)^9, ?_⟩
    push_cast
    ring
  exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 6 (Nat.ne_of_gt ht)), hc.trans hs.symm⟩

lemma mem_68 : P 68 := by
  refine ⟨by norm_num, ?_⟩
  rw [minCube_eq_of_certificate 68 17 289 (by norm_num) (by norm_num) (by norm_num),
      minSquare_eq_of_certificate 68 561 289 (by norm_num) (by norm_num) (by norm_num)]

lemma mem_120 : P 120 := by
  refine ⟨by norm_num, ?_⟩
  rw [minCube_eq_of_certificate 120 25 1225 (by norm_num) (by norm_num) (by norm_num),
      minSquare_eq_of_certificate 120 1315 1225 (by norm_num) (by norm_num) (by norm_num)]


def cubeRoot (k : ℕ) : ℕ := Nat.nthRoot 3 (k^2-1) + 1

def squareRoot (k : ℕ) : ℕ := Nat.nthRoot 2 (k^3-1) + 1

lemma cubeRoot_spec (k : ℕ) (hk : 0 < k) :
    (cubeRoot k - 1)^3 < k^2 ∧ k^2 ≤ (cubeRoot k)^3 := by
  have hpos : 0 < k^2 := pow_pos hk _
  have h₁ := Nat.pow_nthRoot_le (n := 3) (a := k^2-1) (Or.inl (by decide))
  have h₂ := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (k^2-1)
  simp only [cubeRoot, Nat.add_sub_cancel]
  omega

lemma squareRoot_spec (k : ℕ) (hk : 0 < k) :
    (squareRoot k - 1)^2 < k^3 ∧ k^3 ≤ (squareRoot k)^2 := by
  have hpos : 0 < k^3 := pow_pos hk _
  have h₁ := Nat.pow_nthRoot_le (n := 2) (a := k^3-1) (Or.inl (by decide))
  have h₂ := Nat.lt_pow_nthRoot_add_one (by decide : 2 ≠ 0) (k^3-1)
  simp only [squareRoot, Nat.add_sub_cancel]
  omega

lemma minCube_formula (k : ℕ) (hk : 0 < k) :
    minCube k = cubeRoot k ^ 3 - k ^ 2 := by
  have hc : 0 < cubeRoot k := by simp [cubeRoot]
  obtain ⟨hl, hu⟩ := cubeRoot_spec k hk
  apply minCube_eq_of_certificate k (cubeRoot k) _ hc
  · rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ _)]
    exact_mod_cast hl
  · rw [Nat.cast_sub hu]
    push_cast
    rfl

lemma minSquare_formula (k : ℕ) (hk : 0 < k) :
    minSquare k = squareRoot k ^ 2 - k ^ 3 := by
  have hs : 0 < squareRoot k := by simp [squareRoot]
  obtain ⟨hl, hu⟩ := squareRoot_spec k hk
  apply minSquare_eq_of_certificate k (squareRoot k) _ hs
  · rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ _)]
    exact_mod_cast hl
  · rw [Nat.cast_sub hu]
    push_cast
    rfl

def testP (k : ℕ) : Prop :=
  1 ≤ k ∧ cubeRoot k ^ 3 - k^2 = squareRoot k ^ 2 - k^3

instance (k : ℕ) : Decidable (testP k) := inferInstanceAs (Decidable (_ ∧ _))

lemma P_iff_testP (k : ℕ) : P k ↔ testP k := by
  by_cases hk : 0 < k
  · simp [P, testP, minCube_formula k hk, minSquare_formula k hk]
  · have : k = 0 := by omega
    simp [P, testP, this]

lemma initial_segment (k : ℕ) (hk : k ≤ 120) :
    P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120 := by
  rw [P_iff_testP]
  have h : ∀ k : Fin 121, testP k ↔
      k.val = 1 ∨ k.val = 64 ∨ k.val = 68 ∨ k.val = 120 := by
    decide +kernel
  exact h ⟨k, by omega⟩


lemma minCube_cube_zero (t : ℕ) : minCube (t^3) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^3 - ((t^3 : ℕ) : ℤ)^2 = v})
  refine ⟨(t : ℤ)^2, ?_⟩
  push_cast
  ring

lemma minSquare_square_zero (t : ℕ) : minSquare (t^2) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^2 - ((t^2 : ℕ) : ℤ)^3 = v})
  refine ⟨(t : ℤ)^3, ?_⟩
  push_cast
  ring

lemma zero_gaps_iff (k : ℕ) (hk : 0 < k) :
    (minCube k = 0 ∧ minSquare k = 0) ↔ ∃ t : ℕ, k = t^6 := by
  constructor
  · rintro ⟨hc, hs⟩
    rw [minCube_formula k hk] at hc
    rw [minSquare_formula k hk] at hs
    have hc' : k^2 = cubeRoot k ^ 3 := by
      have := (cubeRoot_spec k hk).2
      omega
    have hs' : k^3 = squareRoot k ^ 2 := by
      have := (squareRoot_spec k hk).2
      omega
    obtain ⟨u, hu, _⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
      (by decide : Nat.Coprime 2 3) hc'
    obtain ⟨v, hv, _⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
      (by decide : Nat.Coprime 3 2) hs'
    obtain ⟨t, ht, _⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow
      (by decide : Nat.Coprime 3 2) (hu.symm.trans hv)
    exact ⟨t, by rw [hu, ht, ← pow_mul]⟩
  · rintro ⟨t, rfl⟩
    constructor
    · have h := minCube_cube_zero (t^2)
      rw [← pow_mul] at h
      exact h
    · have h := minSquare_square_zero (t^3)
      rw [← pow_mul] at h
      exact h

lemma square_or_cube_mem_iff (k : ℕ) (hk : 0 < k)
    (hpow : (∃ t : ℕ, k = t^2) ∨ ∃ t : ℕ, k = t^3) :
    P k ↔ ∃ t : ℕ, k = t^6 := by
  constructor
  · intro h
    apply (zero_gaps_iff k hk).mp
    rcases hpow with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hs := minSquare_square_zero t
      exact ⟨h.2.trans hs, hs⟩
    · have hc := minCube_cube_zero t
      exact ⟨hc, h.2.symm.trans hc⟩
  · rintro ⟨t, rfl⟩
    apply sixth_power_mem
    by_contra h
    have : t = 0 := by omega
    simp [this] at hk


def enumerator (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 64 else if n = 2 then 68
  else if n = 3 then 120 else (n-1)^6

lemma enumerator_strictMono : StrictMono enumerator := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [enumerator]
  · have hn : 4 ≤ n := by omega
    simp only [enumerator, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n+1 ≠ 0 by omega), if_neg (show n+1 ≠ 1 by omega),
      if_neg (show n+1 ≠ 2 by omega), if_neg (show n+1 ≠ 3 by omega)]
    exact Nat.pow_lt_pow_left (by omega) (by decide)

lemma enumerator_mem (n : ℕ) : P (enumerator n) := by
  by_cases hn : n ≤ 3
  · interval_cases n
    · simpa [enumerator] using sixth_power_mem 1 (by decide)
    · simpa [enumerator] using sixth_power_mem 2 (by decide)
    · simpa [enumerator] using mem_68
    · simpa [enumerator] using mem_120
  · simp only [enumerator, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega)]
    exact sixth_power_mem (n-1) (by omega)

lemma P_infinite : (Set.ofPred P).Infinite := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective enumerator_strictMono.injective)
  rintro k ⟨n, rfl⟩
  exact enumerator_mem n

lemma enumerator_surjective_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) :
    ∀ k, P k → ∃ n, enumerator n = k := by
  intro k hk
  rcases h k hk with rfl | rfl | ⟨t, rfl⟩
  · exact ⟨2, by norm_num [enumerator]⟩
  · exact ⟨3, by norm_num [enumerator]⟩
  · have ht : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      simp [P, ht0] at hk
    by_cases hsmall : t ≤ 2
    · interval_cases t
      · exact ⟨0, by norm_num [enumerator]⟩
      · exact ⟨1, by norm_num [enumerator]⟩
    · refine ⟨t+1, ?_⟩
      simp only [enumerator, if_neg (show t+1 ≠ 0 by omega),
        if_neg (show t+1 ≠ 1 by omega), if_neg (show t+1 ≠ 2 by omega),
        if_neg (show t+1 ≠ 3 by omega), Nat.add_sub_cancel]

lemma a_eq_enumerator_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) (n : ℕ) :
    a (n+1) = enumerator n := by
  simp only [a, Nat.add_sub_cancel]
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn enumerator
  · intro k hk
    obtain ⟨m, hm⟩ := enumerator_surjective_of_classification h k hk
    exact ⟨m, fun hf => (P_infinite hf).elim, hm⟩
  · intro m _
    exact enumerator_mem m
  · exact enumerator_strictMono.strictMonoOn _
  · intro hf
    exact (P_infinite hf).elim

def expected (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 64
  else if n = 3 then 68 else if n = 4 then 120 else (n-2)^6

lemma expected_eq (n : ℕ) (hn : 5 ≤ n) : expected n = (n-2)^6 := by
  simp only [expected, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
    if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
    if_neg (show n ≠ 4 by omega)]

lemma expected_recurrence (n : ℕ) (hn : 11 < n) :
    (expected n : ℤ) = 7 * expected (n-1) - 21 * expected (n-2) +
      35 * expected (n-3) - 35 * expected (n-4) + 21 * expected (n-5) -
      7 * expected (n-6) + expected (n-7) := by
  rw [expected_eq n (by omega), expected_eq (n-1) (by omega),
      expected_eq (n-2) (by omega), expected_eq (n-3) (by omega),
      expected_eq (n-4) (by omega), expected_eq (n-5) (by omega),
      expected_eq (n-6) (by omega), expected_eq (n-7) (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
    Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
    Nat.cast_sub (by omega : 7 ≤ n), Nat.cast_sub (by omega : 8 ≤ n),
    Nat.cast_sub (by omega : 9 ≤ n)]
  ring

open PowerSeries

lemma expected_generating_function :
    (mk fun n => (expected n : ℚ)) * (1-X)^7 =
      X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10) := by
  let S : PowerSeries ℚ := mk fun n => (expected n : ℚ)
  change S * (1-X)^7 = _
  have hleft : S*(1-X)^7 = S-C 7*(S*X^1)+C 21*(S*X^2)-C 35*(S*X^3)+
      C 35*(S*X^4)-C 21*(S*X^5)+C 7*(S*X^6)-S*X^7 := by
    simp only [map_ofNat]
    ring
  have hright : (X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10) : PowerSeries ℚ) =
        C 1*X^1+C 57*X^2-C 359*X^3+C 953*X^4-C 888*X^5+C 1352*X^6-
        C 895*X^7+C 1001*X^8-C 771*X^9+C 325*X^10-C 56*X^11 := by
    simp only [map_ofNat, map_one]
    ring
  rw [hleft, hright]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, S, coeff_mk]
  by_cases hn : n ≤ 11
  · interval_cases n <;> norm_num [expected]
  · simp (disch := omega) only [expected, if_pos, if_neg, Nat.cast_pow,
      Nat.cast_sub, Nat.cast_ofNat]
    ring

def Claim : Prop :=
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
        X * (1 + 57 * X - 359 * X ^ 2 + 953 * X ^ 3 - 888 * X ^ 4 + 1352 * X ^ 5 - 895 * X ^ 6 +
          1001 * X ^ 7 - 771 * X ^ 8 + 325 * X ^ 9 - 56 * X ^ 10) ∧
      ∀ n > 11, (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)

lemma expected_succ_eq_enumerator (n : ℕ) : expected (n+1) = enumerator n := by
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [expected, enumerator]
  · simp (disch := omega) only [expected, enumerator, if_neg]
    congr 1

lemma a_eq_expected_of_classification
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6)
    (n : ℕ) (hn : 0 < n) : a n = expected n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [a_eq_enumerator_of_classification h, expected_succ_eq_enumerator]

lemma classification_implies_claim
    (h : ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6) : Claim := by
  constructor
  · have hs : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
        (fun n => (expected n : ℚ)) := by
      funext n
      by_cases hn : n = 0
      · simp [hn, expected]
      · rw [if_neg hn, a_eq_expected_of_classification h n (by omega)]
    rw [hs]
    exact expected_generating_function
  · intro n hn
    rw [a_eq_expected_of_classification h n (by omega),
        a_eq_expected_of_classification h (n-1) (by omega),
        a_eq_expected_of_classification h (n-2) (by omega),
        a_eq_expected_of_classification h (n-3) (by omega),
        a_eq_expected_of_classification h (n-4) (by omega),
        a_eq_expected_of_classification h (n-5) (by omega),
        a_eq_expected_of_classification h (n-6) (by omega),
        a_eq_expected_of_classification h (n-7) (by omega)]
    exact expected_recurrence n hn

lemma claim_implies_a_eq_expected (h : Claim) (n : ℕ) (hn : 0 < n) :
    a n = expected n := by
  have hne : (1 - (X : PowerSeries ℚ))^7 ≠ 0 := by
    intro he
    have hc := congrArg constantCoeff he
    norm_num at hc
  have hs : (mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      (mk fun n => (expected n : ℚ)) := by
    apply mul_right_cancel₀ hne
    exact h.1.trans expected_generating_function.symm
  have hc := congrArg (coeff n) hs
  simp only [coeff_mk, if_neg (show n ≠ 0 by omega)] at hc
  exact_mod_cast hc

lemma claim_implies_classification (h : Claim) :
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6 := by
  intro k hk
  obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := P) (show k ∈ Set.ofPred P from hk)
  have he : expected (n+1) = k := by
    rw [← claim_implies_a_eq_expected h (n+1) (by omega)]
    simpa only [a, Nat.add_sub_cancel] using hn
  rw [expected_succ_eq_enumerator] at he
  rw [← he]
  by_cases hs : n ≤ 3
  · interval_cases n
    · exact Or.inr (Or.inr ⟨1, by norm_num [enumerator]⟩)
    · exact Or.inr (Or.inr ⟨2, by norm_num [enumerator]⟩)
    · exact Or.inl (by norm_num [enumerator])
    · exact Or.inr (Or.inl (by norm_num [enumerator]))
  · right; right
    exact ⟨n-1, by simp (disch := omega) only [enumerator, if_neg]⟩

lemma claim_iff_classification : Claim ↔
    ∀ k, P k → k = 68 ∨ k = 120 ∨ ∃ t : ℕ, k = t^6 :=
  ⟨claim_implies_classification, classification_implies_claim⟩


lemma root_equation (k : ℕ) (hk : P k) :
    squareRoot k ^ 2 + k^2 = cubeRoot k ^ 3 + k^3 := by
  have hp : 0 < k := hk.1
  have hc := (cubeRoot_spec k hp).2
  have hs := (squareRoot_spec k hp).2
  have he := hk.2
  rw [minCube_formula k hp, minSquare_formula k hp] at he
  omega

lemma common_divisor_squareRoot (k g : ℕ) (hk : P k)
    (hgk : g ∣ k) (hgc : g ∣ cubeRoot k) : g ∣ squareRoot k := by
  have hk2 : g^2 ∣ k^2 := pow_dvd_pow_of_dvd hgk 2
  have hk3 : g^2 ∣ k^3 := hk2.trans (pow_dvd_pow k (by decide : 2 ≤ 3))
  have hc2 : g^2 ∣ cubeRoot k ^ 2 := pow_dvd_pow_of_dvd hgc 2
  have hc3 : g^2 ∣ cubeRoot k ^ 3 := hc2.trans (pow_dvd_pow _ (by decide : 2 ≤ 3))
  have hs2 : g^2 ∣ squareRoot k ^ 2 := by
    apply (Nat.dvd_add_iff_left hk2).mpr
    rw [root_equation k hk]
    exact dvd_add hc3 hk3
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hs2

lemma reduced_parameters (k : ℕ) (hk : P k) :
    ∃ g n m p : ℕ, 0 < g ∧ k = g*n ∧ cubeRoot k = g*m ∧ squareRoot k = g*p ∧
      Nat.Coprime n m ∧ p^2+n^2 = g*(n^3+m^3) ∧ n^2 ≤ g*m^3 ∧
      (g : ℤ)*m^3 - n^2 < 3*(m : ℤ)^2 := by
  let g := Nat.gcd k (cubeRoot k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk.1
  have hgk : g ∣ k := Nat.gcd_dvd_left _ _
  have hgc : g ∣ cubeRoot k := Nat.gcd_dvd_right _ _
  have hgs := common_divisor_squareRoot k g hk hgk hgc
  obtain ⟨n, hn⟩ := hgk
  obtain ⟨m, hm⟩ := hgc
  obtain ⟨p, hp⟩ := hgs
  refine ⟨g, n, m, p, hg, hn, hm, hp, ?_, ?_, ?_, ?_⟩
  · change Nat.gcd n m = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * n.gcd m = (g*n).gcd (g*m) := (Nat.gcd_mul_left g n m).symm
      _ = g := by rw [← hn, ← hm]
      _ = g*1 := by simp
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    have he := root_equation k hk
    rw [hm, hp, hn] at he
    nlinarith only [he]
  · apply Nat.le_of_mul_le_mul_left (c := g^2) _ (pow_pos hg 2)
    have he := (cubeRoot_spec k hk.1).2
    rw [hm, hn] at he
    nlinarith only [he]
  · have hcpos : 0 < cubeRoot k := by simp [cubeRoot]
    have hlo := (cubeRoot_spec k hk.1).1
    have hloZ : ((cubeRoot k : ℤ)-1)^3 < (k : ℤ)^2 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ cubeRoot k)]
      exact_mod_cast hlo
    rw [hm, hn] at hloZ
    push_cast at hloZ
    have hgm : (1 : ℤ) ≤ (g : ℤ)*m := by exact_mod_cast (show 1 ≤ g*m by omega)
    by_contra h
    have hbad : (0 : ℤ) ≤ (g : ℤ)*m^3 - n^2 - 3*(m : ℤ)^2 := by omega
    have hmul := mul_nonneg (sq_nonneg (g : ℤ)) hbad
    nlinarith only [hloZ, hmul, hgm]


lemma quintic_solution_mem (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : P (n*(n^2+1)) := by
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have heZ : (p : ℤ)^2 = (n : ℤ)^5+(n : ℤ)^3+1 := by exact_mod_cast he
  have hp : n^2 ≤ p := by
    have hpow : n^4 ≤ n^5 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hpZ : (n : ℤ)^2 ≤ p := by exact_mod_cast hp
  have hc : minCube (n*(n^2+1)) = (n^2+1)^2 := by
    apply minCube_eq_of_certificate _ (n^2+1) _ (by positivity)
    · push_cast
      nlinarith [sq_nonneg ((n : ℤ)^2)]
    · push_cast
      ring
  have hs : minSquare (n*(n^2+1)) = (n^2+1)^2 := by
    apply minSquare_eq_of_certificate _ ((n^2+1)*p) _ (by nlinarith)
    · push_cast
      have hmul : ((n : ℤ)^2+1)^2 * (p : ℤ)^2 =
          ((n : ℤ)^2+1)^2 * ((n : ℤ)^5+(n : ℤ)^3+1) := by rw [heZ]
      have hpos := mul_nonneg (show (0 : ℤ) ≤ (n : ℤ)^2+1 by positivity)
        (show (0 : ℤ) ≤ (p : ℤ) - (n : ℤ)^2 by omega)
      have hn4 : (16 : ℤ) ≤ (n : ℤ)^4 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hnZ 4
      nlinarith only [hmul, hpos, hn4]
    · push_cast
      calc
        (((n : ℤ)^2+1)*p)^2 - ((n : ℤ)*((n : ℤ)^2+1))^3 =
          ((n : ℤ)^2+1)^2 * ((p : ℤ)^2 - (n : ℤ)^3*((n : ℤ)^2+1)) := by ring
        _ = ((n : ℤ)^2+1)^2 := by rw [heZ]; ring
  exact ⟨by nlinarith, hc.trans hs.symm⟩


lemma quintic_two_not_square (n p : ℕ) : p^2 ≠ n^5+2*n^3+2 := by
  intro he
  have hm := congrArg (fun x : ℕ => x % 3) he
  have hn : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  have hp : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases hn with hn | hn | hn <;> rcases hp with hp | hp | hp <;>
    norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hn, hp] at hm

lemma claim_implies_quintic_classification (h : Claim) (n p : ℕ) (hn : 2 ≤ n)
    (he : p^2 = n^5+n^3+1) : n = 4 := by
  have hk := quintic_solution_mem n p hn he
  rcases claim_implies_classification h _ hk with h68 | h120 | ⟨t, ht⟩
  · have hlo : 4 ≤ n := by
      by_contra h
      have hc := Nat.pow_le_pow_left (show n ≤ 3 by omega) 3
      nlinarith
    have hhi : n ≤ 4 := by
      by_contra h
      have hc := Nat.pow_le_pow_left (show 5 ≤ n by omega) 3
      nlinarith
    omega
  · by_cases hsmall : n ≤ 4
    · have hc := Nat.pow_le_pow_left hsmall 3
      nlinarith
    · have hc := Nat.pow_le_pow_left (show 5 ≤ n by omega) 3
      nlinarith
  · have hlow : n^3 < (t^2)^3 := by rw [← pow_mul, ← ht]; nlinarith
    have hhigh : (t^2)^3 < (n+1)^3 := by rw [← pow_mul, ← ht]; nlinarith
    have hnt : n < t^2 := by
      by_contra h
      have hc := Nat.pow_le_pow_left (show t^2 ≤ n by omega) 3
      omega
    have htn : t^2 < n+1 := by
      by_contra h
      have hc := Nat.pow_le_pow_left (show n+1 ≤ t^2 by omega) 3
      omega
    omega


lemma near_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-15*t^8+8*t^6-12*t^4+2*t^3-4*t^2-3 := by
  have hu : 0 ≤ t-4 := by omega
  have he : 4*t^9-15*t^8+8*t^6-12*t^4+2*t^3-4*t^2-3 =
      4*(t-4)^9+129*(t-4)^8+1824*(t-4)^7+14792*(t-4)^6+75456*(t-4)^5+
      249204*(t-4)^4+526146*(t-4)^3+668564*(t-4)^2+439360*(t-4)+95293 := by ring
  rw [he]
  positivity

lemma near_cube_bound (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    (t^6+r)^2 ≤ (t^4+1)^3 := by
  have ht0 : 0 ≤ t := by omega
  have hr0 : 0 ≤ r := by omega
  have h2 := pow_le_pow_left₀ hr0 hrt 2
  have h6 := mul_le_mul_of_nonneg_left hrt (show 0 ≤ t^6 by positivity)
  have h78 := pow_le_pow_right₀ (show 1 ≤ t by omega) (show 7 ≤ 8 by decide)
  have h24 := pow_le_pow_right₀ (show 1 ≤ t by omega) (show 2 ≤ 4 by decide)
  nlinarith only [h2, h6, h78, h24]

lemma near_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    4*((t^6+r)^3+(t^4+1)^3-(t^6+r)^2) < (2*t^9+3*t^3*r+1)^2 := by
  have ht0 : 0 ≤ t := by omega
  have hr0 : 0 ≤ r := by omega
  have h2 := pow_le_pow_left₀ hr0 hrt 2
  have h3 := pow_le_pow_left₀ hr0 hrt 3
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*t^6+4 by positivity)
  have h6 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8*t^6 by positivity)
  have h3' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 6*t^3 by positivity)
  have hq := near_polynomial_positive t ht
  nlinarith only [hm, h3, h6, h3', hq]

lemma not_mem_near_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    ¬ P (t^6+r) := by
  intro hk
  let k := t^6+r
  let c := cubeRoot k
  let s := squareRoot k
  have htZ : (4 : ℤ) ≤ t := by exact_mod_cast ht
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hrtZ : (r : ℤ) ≤ t := by exact_mod_cast hrt
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hu : k^2 ≤ (t^4+1)^3 := by
    exact_mod_cast near_cube_bound t r htZ hrZ hrtZ
  have hc : c ≤ t^4+1 := by
    have hlo := (cubeRoot_spec k hkpos).1
    by_contra h
    have hle : t^4+1 ≤ cubeRoot k - 1 := by dsimp [c] at h; omega
    have hpow := Nat.pow_le_pow_left hle 3
    omega
  have hs : (k : ℤ)^3 ≤ (s : ℤ)^2 := by exact_mod_cast (squareRoot_spec k hkpos).2
  have he : (s : ℤ)^2+(k : ℤ)^2 = (c : ℤ)^3+(k : ℤ)^3 := by
    exact_mod_cast root_equation k hk
  have hcpow : (c : ℤ)^3 ≤ ((t : ℤ)^4+1)^3 := by
    exact_mod_cast Nat.pow_le_pow_left hc 3
  let B : ℤ := 2*(t : ℤ)^9+3*(t : ℤ)^3*r
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB : B^2 < 4*(k : ℤ)^3 := by
    have hd : (0 : ℤ) < 3*(t : ℤ)^6*(r : ℤ)^2+4*(r : ℤ)^3 := by positivity
    dsimp [B, k]
    nlinarith only [hd]
  have hBs : B < 2*(s : ℤ) := by
    by_contra h
    have hle : 2*(s : ℤ) ≤ B := by omega
    have hpow := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2*s by positivity) hle 2
    nlinarith only [hpow, hB, hs]
  have hp := pow_le_pow_left₀ (show 0 ≤ B+1 by omega)
    (show B+1 ≤ 2*(s : ℤ) by omega) 2
  have hsep := near_separation t r htZ hrZ hrtZ
  change 4*(((t : ℤ)^6+r)^3+((t : ℤ)^4+1)^3-((t : ℤ)^6+r)^2) < (B+1)^2 at hsep
  have hkZ : (k : ℤ) = (t : ℤ)^6+r := by simp [k]
  rw [← hkZ] at hsep
  nlinarith only [hp, hsep, he, hcpow]


lemma before_polynomial_positive (t : ℤ) (ht : 4 ≤ t) :
    0 < 4*t^9-3*t^8-8*t^7-6*t^4+1 := by
  have hu : 0 ≤ t-4 := by omega
  have he : 4*t^9-3*t^8-8*t^7-6*t^4+1 =
      4*(t-4)^9+141*(t-4)^8+2200*(t-4)^7+19936*(t-4)^6+115584*(t-4)^5+
      444410*(t-4)^4+1132448*(t-4)^3+1842624*(t-4)^2+1735168*(t-4)+719361 := by ring
  rw [he]
  positivity

lemma before_separation (t r : ℤ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    4*((t^6-r)^3+(t^4)^3-(t^6-r)^2) < (2*t^9-3*t^3*r+1)^2 := by
  have ht0 : 0 ≤ t := by omega
  have hr0 : 0 ≤ r := by omega
  have h2 := pow_le_pow_left₀ hr0 hrt 2
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*t^6 by positivity)
  have h6 := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 8*t^6 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 6*t^3 by positivity)
  have hq := before_polynomial_positive t ht
  have hr3 : 0 ≤ r^3 := by positivity
  nlinarith only [hm, h6, h3, hq, hr3, sq_nonneg r]

lemma not_mem_before_sixth_power (t r : ℕ) (ht : 4 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) :
    ¬ P (t^6-r) := by
  intro hk
  let k := t^6-r
  let c := cubeRoot k
  let s := squareRoot k
  have htZ : (4 : ℤ) ≤ t := by exact_mod_cast ht
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hrtZ : (r : ℤ) ≤ t := by exact_mod_cast hrt
  have ht1 : 1 ≤ t := by omega
  have ht26 : t^2 ≤ t^6 := Nat.pow_le_pow_right ht1 (by decide)
  have htlt : t < t^2 := by nlinarith
  have hrt6 : r ≤ t^6 := by omega
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkZ : (k : ℤ) = (t : ℤ)^6-r := by simp [k, Nat.cast_sub hrt6]
  have hu : k^2 ≤ (t^4)^3 := by
    have hle : k ≤ t^6 := Nat.sub_le _ _
    have hpow := Nat.pow_le_pow_left hle 2
    nlinarith only [hpow]
  have hc : c ≤ t^4 := by
    have hlo := (cubeRoot_spec k hkpos).1
    by_contra h
    have hle : t^4 ≤ cubeRoot k - 1 := by dsimp [c] at h; omega
    have hpow := Nat.pow_le_pow_left hle 3
    omega
  have hs : (k : ℤ)^3 ≤ (s : ℤ)^2 := by exact_mod_cast (squareRoot_spec k hkpos).2
  have he : (s : ℤ)^2+(k : ℤ)^2 = (c : ℤ)^3+(k : ℤ)^3 := by
    exact_mod_cast root_equation k hk
  have hcpow : (c : ℤ)^3 ≤ ((t : ℤ)^4)^3 := by
    exact_mod_cast Nat.pow_le_pow_left hc 3
  let B : ℤ := 2*(t : ℤ)^9-3*(t : ℤ)^3*r
  have ht26Z : (t : ℤ)^2 ≤ (t : ℤ)^6 := by exact_mod_cast ht26
  have hinner : (0 : ℤ) ≤ 2*(t : ℤ)^6-3*r := by nlinarith
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hp := mul_nonneg (show (0 : ℤ) ≤ (t : ℤ)^3 by positivity) hinner
    nlinarith only [hp]
  have hB : B^2 < 4*(k : ℤ)^3 := by
    have hi : (0 : ℤ) < 3*(t : ℤ)^6-4*r := by nlinarith
    have hrp : (0 : ℤ) < (r : ℤ)^2 := by positivity
    have hd := mul_pos hrp hi
    rw [hkZ]
    dsimp [B]
    nlinarith only [hd]
  have hBs : B < 2*(s : ℤ) := by
    by_contra h
    have hle : 2*(s : ℤ) ≤ B := by omega
    have hpow := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2*s by positivity) hle 2
    nlinarith only [hpow, hB, hs]
  have hp := pow_le_pow_left₀ (show 0 ≤ B+1 by omega)
    (show B+1 ≤ 2*(s : ℤ) by omega) 2
  have hsep := before_separation t r htZ hrZ hrtZ
  change 4*(((t : ℤ)^6-r)^3+((t : ℤ)^4)^3-((t : ℤ)^6-r)^2) < (B+1)^2 at hsep
  rw [← hkZ] at hsep
  nlinarith only [hp, hsep, he, hcpow]


set_option maxRecDepth 10000 in
lemma quartic_not_cube (t c : ℕ) :
    c^3 ≠ (4*t^4+8*t)^2+64*t^3+144 := by
  intro he
  have hm := congrArg (fun n : ℕ => n%64) he
  have htest : ∀ c t : Fin 64,
      c.val^3 % 64 ≠ ((4*t.val^4+8*t.val)^2+64*t.val^3+144)%64 := by
    decide +kernel
  apply htest ⟨c%64, by omega⟩ ⟨t%64, by omega⟩
  simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hm

lemma quartic_family_not_mem (t : ℕ) (ht : 0 < t) : ¬ P (4*t^4+8*t) := by
  by_cases ht1 : t = 1
  · subst t
    norm_num
    rw [initial_segment 12 (by omega)]
    norm_num
  · have ht2 : 2 ≤ t := by omega
    have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht2
    have hpos : (0 : ℤ) < 16*(t : ℤ)^6-16*(t : ℤ)^3-121 := by
      have hu : (0 : ℤ) ≤ (t : ℤ)-2 := by omega
      have hid : 16*(t : ℤ)^6-16*(t : ℤ)^3-121 =
          16*((t : ℤ)-2)^6+192*((t : ℤ)-2)^5+960*((t : ℤ)-2)^4+
          2544*((t : ℤ)-2)^3+3744*((t : ℤ)-2)^2+2880*((t : ℤ)-2)+775 := by ring
      rw [hid]
      positivity
    have hs : minSquare (4*t^4+8*t) = 64*t^3+144 := by
      apply minSquare_eq_of_certificate _ (8*t^6+24*t^3+12) _ (by positivity)
      · push_cast
        nlinarith only [hpos]
      · push_cast
        ring
    intro hk
    have hkpos : 0 < 4*t^4+8*t := by positivity
    have he := hk.2.trans hs
    rw [minCube_formula _ hkpos] at he
    have hu := (cubeRoot_spec _ hkpos).2
    apply quartic_not_cube t (cubeRoot (4*t^4+8*t))
    omega


lemma nthRoot_two_eq_sqrt (a : ℕ) : Nat.nthRoot 2 a = Nat.sqrt a :=
  Nat.nthRoot_eq_of_le_of_lt (Nat.sqrt_le' a) (Nat.lt_succ_sqrt' a)

lemma P_iff_certified_cube (k c : ℕ) (hk : 0 < k) (hc : 0 < c)
    (hlo : (c-1)^3 < k^2) (hhi : k^2 ≤ c^3) :
    P k ↔ c^3-k^2 = (Nat.sqrt (k^3-1)+1)^2-k^3 := by
  have hm : minCube k = c^3-k^2 := by
    apply minCube_eq_of_certificate k c _ hc
    · rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ c)]
      exact_mod_cast hlo
    · rw [Nat.cast_sub hhi]
      push_cast
      rfl
  simp only [P, hm, minSquare_formula k hk, squareRoot, nthRoot_two_eq_sqrt,
    show 1 ≤ k from hk, true_and]

def InitialKnown (k : ℕ) : Prop := k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120 ∨
  k = 729 ∨ k = 4096 ∨ k = 15625 ∨ k = 46656 ∨ k = 117649 ∨ k = 262144 ∨ k = 531441
instance (k : ℕ) : Decidable (InitialKnown k) := inferInstanceAs (Decidable (_ ∨ _))

lemma certified_block (base len c : ℕ) (hb : 0 < base) (hc : 0 < c)
    (h : ∀ i : Fin len, (c-1)^3 < (base+i.val)^2 ∧ (base+i.val)^2 ≤ c^3 ∧
      (c^3-(base+i.val)^2 = (Nat.sqrt ((base+i.val)^3-1)+1)^2-(base+i.val)^3 ↔
        InitialKnown (base+i.val))) :
    ∀ i : Fin len, P (base+i.val) ↔ InitialKnown (base+i.val) := by
  intro i
  rw [P_iff_certified_cube _ c (by omega) hc (h i).1 (h i).2.1]
  exact (h i).2.2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private lemma certified_1 : ∀ i : Fin 1, P (1+i.val) ↔ InitialKnown (1+i.val) := by
  apply certified_block 1 1 1 (by decide) (by decide)
  decide +kernel

private lemma certified_2 : ∀ i : Fin 1, P (2+i.val) ↔ InitialKnown (2+i.val) := by
  apply certified_block 2 1 2 (by decide) (by decide)
  decide +kernel

private lemma certified_3 : ∀ i : Fin 3, P (3+i.val) ↔ InitialKnown (3+i.val) := by
  apply certified_block 3 3 3 (by decide) (by decide)
  decide +kernel

private lemma certified_4 : ∀ i : Fin 3, P (6+i.val) ↔ InitialKnown (6+i.val) := by
  apply certified_block 6 3 4 (by decide) (by decide)
  decide +kernel

private lemma certified_5 : ∀ i : Fin 3, P (9+i.val) ↔ InitialKnown (9+i.val) := by
  apply certified_block 9 3 5 (by decide) (by decide)
  decide +kernel

private lemma certified_6 : ∀ i : Fin 3, P (12+i.val) ↔ InitialKnown (12+i.val) := by
  apply certified_block 12 3 6 (by decide) (by decide)
  decide +kernel

private lemma certified_7 : ∀ i : Fin 4, P (15+i.val) ↔ InitialKnown (15+i.val) := by
  apply certified_block 15 4 7 (by decide) (by decide)
  decide +kernel

private lemma certified_8 : ∀ i : Fin 4, P (19+i.val) ↔ InitialKnown (19+i.val) := by
  apply certified_block 19 4 8 (by decide) (by decide)
  decide +kernel

private lemma certified_9 : ∀ i : Fin 5, P (23+i.val) ↔ InitialKnown (23+i.val) := by
  apply certified_block 23 5 9 (by decide) (by decide)
  decide +kernel

private lemma certified_10 : ∀ i : Fin 4, P (28+i.val) ↔ InitialKnown (28+i.val) := by
  apply certified_block 28 4 10 (by decide) (by decide)
  decide +kernel

private lemma certified_11 : ∀ i : Fin 5, P (32+i.val) ↔ InitialKnown (32+i.val) := by
  apply certified_block 32 5 11 (by decide) (by decide)
  decide +kernel

private lemma certified_12 : ∀ i : Fin 5, P (37+i.val) ↔ InitialKnown (37+i.val) := by
  apply certified_block 37 5 12 (by decide) (by decide)
  decide +kernel

private lemma certified_13 : ∀ i : Fin 5, P (42+i.val) ↔ InitialKnown (42+i.val) := by
  apply certified_block 42 5 13 (by decide) (by decide)
  decide +kernel

private lemma certified_14 : ∀ i : Fin 6, P (47+i.val) ↔ InitialKnown (47+i.val) := by
  apply certified_block 47 6 14 (by decide) (by decide)
  decide +kernel

private lemma certified_15 : ∀ i : Fin 6, P (53+i.val) ↔ InitialKnown (53+i.val) := by
  apply certified_block 53 6 15 (by decide) (by decide)
  decide +kernel

private lemma certified_16 : ∀ i : Fin 6, P (59+i.val) ↔ InitialKnown (59+i.val) := by
  apply certified_block 59 6 16 (by decide) (by decide)
  decide +kernel

private lemma certified_17 : ∀ i : Fin 6, P (65+i.val) ↔ InitialKnown (65+i.val) := by
  apply certified_block 65 6 17 (by decide) (by decide)
  decide +kernel

private lemma certified_18 : ∀ i : Fin 6, P (71+i.val) ↔ InitialKnown (71+i.val) := by
  apply certified_block 71 6 18 (by decide) (by decide)
  decide +kernel

private lemma certified_19 : ∀ i : Fin 6, P (77+i.val) ↔ InitialKnown (77+i.val) := by
  apply certified_block 77 6 19 (by decide) (by decide)
  decide +kernel

private lemma certified_20 : ∀ i : Fin 7, P (83+i.val) ↔ InitialKnown (83+i.val) := by
  apply certified_block 83 7 20 (by decide) (by decide)
  decide +kernel

private lemma certified_21 : ∀ i : Fin 7, P (90+i.val) ↔ InitialKnown (90+i.val) := by
  apply certified_block 90 7 21 (by decide) (by decide)
  decide +kernel

private lemma certified_22 : ∀ i : Fin 7, P (97+i.val) ↔ InitialKnown (97+i.val) := by
  apply certified_block 97 7 22 (by decide) (by decide)
  decide +kernel

private lemma certified_23 : ∀ i : Fin 7, P (104+i.val) ↔ InitialKnown (104+i.val) := by
  apply certified_block 104 7 23 (by decide) (by decide)
  decide +kernel

private lemma certified_24 : ∀ i : Fin 7, P (111+i.val) ↔ InitialKnown (111+i.val) := by
  apply certified_block 111 7 24 (by decide) (by decide)
  decide +kernel

private lemma certified_25 : ∀ i : Fin 8, P (118+i.val) ↔ InitialKnown (118+i.val) := by
  apply certified_block 118 8 25 (by decide) (by decide)
  decide +kernel

private lemma certified_26 : ∀ i : Fin 7, P (126+i.val) ↔ InitialKnown (126+i.val) := by
  apply certified_block 126 7 26 (by decide) (by decide)
  decide +kernel

private lemma certified_27 : ∀ i : Fin 8, P (133+i.val) ↔ InitialKnown (133+i.val) := by
  apply certified_block 133 8 27 (by decide) (by decide)
  decide +kernel

private lemma certified_28 : ∀ i : Fin 8, P (141+i.val) ↔ InitialKnown (141+i.val) := by
  apply certified_block 141 8 28 (by decide) (by decide)
  decide +kernel

private lemma certified_29 : ∀ i : Fin 8, P (149+i.val) ↔ InitialKnown (149+i.val) := by
  apply certified_block 149 8 29 (by decide) (by decide)
  decide +kernel

private lemma certified_30 : ∀ i : Fin 8, P (157+i.val) ↔ InitialKnown (157+i.val) := by
  apply certified_block 157 8 30 (by decide) (by decide)
  decide +kernel

private lemma certified_31 : ∀ i : Fin 8, P (165+i.val) ↔ InitialKnown (165+i.val) := by
  apply certified_block 165 8 31 (by decide) (by decide)
  decide +kernel

private lemma certified_32 : ∀ i : Fin 9, P (173+i.val) ↔ InitialKnown (173+i.val) := by
  apply certified_block 173 9 32 (by decide) (by decide)
  decide +kernel

private lemma certified_33 : ∀ i : Fin 8, P (182+i.val) ↔ InitialKnown (182+i.val) := by
  apply certified_block 182 8 33 (by decide) (by decide)
  decide +kernel

private lemma certified_34 : ∀ i : Fin 9, P (190+i.val) ↔ InitialKnown (190+i.val) := by
  apply certified_block 190 9 34 (by decide) (by decide)
  decide +kernel

private lemma certified_35 : ∀ i : Fin 9, P (199+i.val) ↔ InitialKnown (199+i.val) := by
  apply certified_block 199 9 35 (by decide) (by decide)
  decide +kernel

private lemma certified_36 : ∀ i : Fin 9, P (208+i.val) ↔ InitialKnown (208+i.val) := by
  apply certified_block 208 9 36 (by decide) (by decide)
  decide +kernel

private lemma certified_37 : ∀ i : Fin 9, P (217+i.val) ↔ InitialKnown (217+i.val) := by
  apply certified_block 217 9 37 (by decide) (by decide)
  decide +kernel

private lemma certified_38 : ∀ i : Fin 9, P (226+i.val) ↔ InitialKnown (226+i.val) := by
  apply certified_block 226 9 38 (by decide) (by decide)
  decide +kernel

private lemma certified_39 : ∀ i : Fin 9, P (235+i.val) ↔ InitialKnown (235+i.val) := by
  apply certified_block 235 9 39 (by decide) (by decide)
  decide +kernel

private lemma certified_40 : ∀ i : Fin 9, P (244+i.val) ↔ InitialKnown (244+i.val) := by
  apply certified_block 244 9 40 (by decide) (by decide)
  decide +kernel

private lemma certified_41 : ∀ i : Fin 10, P (253+i.val) ↔ InitialKnown (253+i.val) := by
  apply certified_block 253 10 41 (by decide) (by decide)
  decide +kernel

private lemma certified_42 : ∀ i : Fin 10, P (263+i.val) ↔ InitialKnown (263+i.val) := by
  apply certified_block 263 10 42 (by decide) (by decide)
  decide +kernel

private lemma certified_43 : ∀ i : Fin 9, P (273+i.val) ↔ InitialKnown (273+i.val) := by
  apply certified_block 273 9 43 (by decide) (by decide)
  decide +kernel

private lemma certified_44 : ∀ i : Fin 10, P (282+i.val) ↔ InitialKnown (282+i.val) := by
  apply certified_block 282 10 44 (by decide) (by decide)
  decide +kernel

private lemma certified_45 : ∀ i : Fin 10, P (292+i.val) ↔ InitialKnown (292+i.val) := by
  apply certified_block 292 10 45 (by decide) (by decide)
  decide +kernel

private lemma certified_46 : ∀ i : Fin 10, P (302+i.val) ↔ InitialKnown (302+i.val) := by
  apply certified_block 302 10 46 (by decide) (by decide)
  decide +kernel

private lemma certified_47 : ∀ i : Fin 11, P (312+i.val) ↔ InitialKnown (312+i.val) := by
  apply certified_block 312 11 47 (by decide) (by decide)
  decide +kernel

private lemma certified_48 : ∀ i : Fin 10, P (323+i.val) ↔ InitialKnown (323+i.val) := by
  apply certified_block 323 10 48 (by decide) (by decide)
  decide +kernel

private lemma certified_49 : ∀ i : Fin 11, P (333+i.val) ↔ InitialKnown (333+i.val) := by
  apply certified_block 333 11 49 (by decide) (by decide)
  decide +kernel

private lemma certified_50 : ∀ i : Fin 10, P (344+i.val) ↔ InitialKnown (344+i.val) := by
  apply certified_block 344 10 50 (by decide) (by decide)
  decide +kernel

private lemma certified_51 : ∀ i : Fin 11, P (354+i.val) ↔ InitialKnown (354+i.val) := by
  apply certified_block 354 11 51 (by decide) (by decide)
  decide +kernel

private lemma certified_52 : ∀ i : Fin 10, P (365+i.val) ↔ InitialKnown (365+i.val) := by
  apply certified_block 365 10 52 (by decide) (by decide)
  decide +kernel

private lemma certified_53 : ∀ i : Fin 11, P (375+i.val) ↔ InitialKnown (375+i.val) := by
  apply certified_block 375 11 53 (by decide) (by decide)
  decide +kernel

private lemma certified_54 : ∀ i : Fin 11, P (386+i.val) ↔ InitialKnown (386+i.val) := by
  apply certified_block 386 11 54 (by decide) (by decide)
  decide +kernel

private lemma certified_55 : ∀ i : Fin 11, P (397+i.val) ↔ InitialKnown (397+i.val) := by
  apply certified_block 397 11 55 (by decide) (by decide)
  decide +kernel

private lemma certified_56 : ∀ i : Fin 12, P (408+i.val) ↔ InitialKnown (408+i.val) := by
  apply certified_block 408 12 56 (by decide) (by decide)
  decide +kernel

private lemma certified_57 : ∀ i : Fin 11, P (420+i.val) ↔ InitialKnown (420+i.val) := by
  apply certified_block 420 11 57 (by decide) (by decide)
  decide +kernel

private lemma certified_58 : ∀ i : Fin 11, P (431+i.val) ↔ InitialKnown (431+i.val) := by
  apply certified_block 431 11 58 (by decide) (by decide)
  decide +kernel

private lemma certified_59 : ∀ i : Fin 12, P (442+i.val) ↔ InitialKnown (442+i.val) := by
  apply certified_block 442 12 59 (by decide) (by decide)
  decide +kernel

private lemma certified_60 : ∀ i : Fin 11, P (454+i.val) ↔ InitialKnown (454+i.val) := by
  apply certified_block 454 11 60 (by decide) (by decide)
  decide +kernel

private lemma certified_61 : ∀ i : Fin 12, P (465+i.val) ↔ InitialKnown (465+i.val) := by
  apply certified_block 465 12 61 (by decide) (by decide)
  decide +kernel

private lemma certified_62 : ∀ i : Fin 12, P (477+i.val) ↔ InitialKnown (477+i.val) := by
  apply certified_block 477 12 62 (by decide) (by decide)
  decide +kernel

private lemma certified_63 : ∀ i : Fin 12, P (489+i.val) ↔ InitialKnown (489+i.val) := by
  apply certified_block 489 12 63 (by decide) (by decide)
  decide +kernel

private lemma certified_64 : ∀ i : Fin 12, P (501+i.val) ↔ InitialKnown (501+i.val) := by
  apply certified_block 501 12 64 (by decide) (by decide)
  decide +kernel

private lemma certified_65 : ∀ i : Fin 12, P (513+i.val) ↔ InitialKnown (513+i.val) := by
  apply certified_block 513 12 65 (by decide) (by decide)
  decide +kernel

private lemma certified_66 : ∀ i : Fin 12, P (525+i.val) ↔ InitialKnown (525+i.val) := by
  apply certified_block 525 12 66 (by decide) (by decide)
  decide +kernel

private lemma certified_67 : ∀ i : Fin 12, P (537+i.val) ↔ InitialKnown (537+i.val) := by
  apply certified_block 537 12 67 (by decide) (by decide)
  decide +kernel

private lemma certified_68 : ∀ i : Fin 12, P (549+i.val) ↔ InitialKnown (549+i.val) := by
  apply certified_block 549 12 68 (by decide) (by decide)
  decide +kernel

private lemma certified_69 : ∀ i : Fin 13, P (561+i.val) ↔ InitialKnown (561+i.val) := by
  apply certified_block 561 13 69 (by decide) (by decide)
  decide +kernel

private lemma certified_70 : ∀ i : Fin 12, P (574+i.val) ↔ InitialKnown (574+i.val) := by
  apply certified_block 574 12 70 (by decide) (by decide)
  decide +kernel

private lemma certified_71 : ∀ i : Fin 13, P (586+i.val) ↔ InitialKnown (586+i.val) := by
  apply certified_block 586 13 71 (by decide) (by decide)
  decide +kernel

private lemma certified_72 : ∀ i : Fin 12, P (599+i.val) ↔ InitialKnown (599+i.val) := by
  apply certified_block 599 12 72 (by decide) (by decide)
  decide +kernel

private lemma certified_73 : ∀ i : Fin 13, P (611+i.val) ↔ InitialKnown (611+i.val) := by
  apply certified_block 611 13 73 (by decide) (by decide)
  decide +kernel

private lemma certified_74 : ∀ i : Fin 13, P (624+i.val) ↔ InitialKnown (624+i.val) := by
  apply certified_block 624 13 74 (by decide) (by decide)
  decide +kernel

private lemma certified_75 : ∀ i : Fin 13, P (637+i.val) ↔ InitialKnown (637+i.val) := by
  apply certified_block 637 13 75 (by decide) (by decide)
  decide +kernel

private lemma certified_76 : ∀ i : Fin 13, P (650+i.val) ↔ InitialKnown (650+i.val) := by
  apply certified_block 650 13 76 (by decide) (by decide)
  decide +kernel

private lemma certified_77 : ∀ i : Fin 13, P (663+i.val) ↔ InitialKnown (663+i.val) := by
  apply certified_block 663 13 77 (by decide) (by decide)
  decide +kernel

private lemma certified_78 : ∀ i : Fin 13, P (676+i.val) ↔ InitialKnown (676+i.val) := by
  apply certified_block 676 13 78 (by decide) (by decide)
  decide +kernel

private lemma certified_79 : ∀ i : Fin 14, P (689+i.val) ↔ InitialKnown (689+i.val) := by
  apply certified_block 689 14 79 (by decide) (by decide)
  decide +kernel

private lemma certified_80 : ∀ i : Fin 13, P (703+i.val) ↔ InitialKnown (703+i.val) := by
  apply certified_block 703 13 80 (by decide) (by decide)
  decide +kernel

private lemma certified_81 : ∀ i : Fin 14, P (716+i.val) ↔ InitialKnown (716+i.val) := by
  apply certified_block 716 14 81 (by decide) (by decide)
  decide +kernel

private lemma certified_82 : ∀ i : Fin 13, P (730+i.val) ↔ InitialKnown (730+i.val) := by
  apply certified_block 730 13 82 (by decide) (by decide)
  decide +kernel

private lemma certified_83 : ∀ i : Fin 14, P (743+i.val) ↔ InitialKnown (743+i.val) := by
  apply certified_block 743 14 83 (by decide) (by decide)
  decide +kernel

private lemma certified_84 : ∀ i : Fin 13, P (757+i.val) ↔ InitialKnown (757+i.val) := by
  apply certified_block 757 13 84 (by decide) (by decide)
  decide +kernel

private lemma certified_85 : ∀ i : Fin 14, P (770+i.val) ↔ InitialKnown (770+i.val) := by
  apply certified_block 770 14 85 (by decide) (by decide)
  decide +kernel

private lemma certified_86 : ∀ i : Fin 14, P (784+i.val) ↔ InitialKnown (784+i.val) := by
  apply certified_block 784 14 86 (by decide) (by decide)
  decide +kernel

private lemma certified_87 : ∀ i : Fin 14, P (798+i.val) ↔ InitialKnown (798+i.val) := by
  apply certified_block 798 14 87 (by decide) (by decide)
  decide +kernel

private lemma certified_88 : ∀ i : Fin 14, P (812+i.val) ↔ InitialKnown (812+i.val) := by
  apply certified_block 812 14 88 (by decide) (by decide)
  decide +kernel

private lemma certified_89 : ∀ i : Fin 14, P (826+i.val) ↔ InitialKnown (826+i.val) := by
  apply certified_block 826 14 89 (by decide) (by decide)
  decide +kernel

private lemma certified_90 : ∀ i : Fin 14, P (840+i.val) ↔ InitialKnown (840+i.val) := by
  apply certified_block 840 14 90 (by decide) (by decide)
  decide +kernel

private lemma certified_91 : ∀ i : Fin 15, P (854+i.val) ↔ InitialKnown (854+i.val) := by
  apply certified_block 854 15 91 (by decide) (by decide)
  decide +kernel

private lemma certified_92 : ∀ i : Fin 14, P (869+i.val) ↔ InitialKnown (869+i.val) := by
  apply certified_block 869 14 92 (by decide) (by decide)
  decide +kernel

private lemma certified_93 : ∀ i : Fin 14, P (883+i.val) ↔ InitialKnown (883+i.val) := by
  apply certified_block 883 14 93 (by decide) (by decide)
  decide +kernel

private lemma certified_94 : ∀ i : Fin 15, P (897+i.val) ↔ InitialKnown (897+i.val) := by
  apply certified_block 897 15 94 (by decide) (by decide)
  decide +kernel

private lemma certified_95 : ∀ i : Fin 14, P (912+i.val) ↔ InitialKnown (912+i.val) := by
  apply certified_block 912 14 95 (by decide) (by decide)
  decide +kernel

private lemma certified_96 : ∀ i : Fin 15, P (926+i.val) ↔ InitialKnown (926+i.val) := by
  apply certified_block 926 15 96 (by decide) (by decide)
  decide +kernel

private lemma certified_97 : ∀ i : Fin 15, P (941+i.val) ↔ InitialKnown (941+i.val) := by
  apply certified_block 941 15 97 (by decide) (by decide)
  decide +kernel

private lemma certified_98 : ∀ i : Fin 15, P (956+i.val) ↔ InitialKnown (956+i.val) := by
  apply certified_block 956 15 98 (by decide) (by decide)
  decide +kernel

private lemma certified_99 : ∀ i : Fin 15, P (971+i.val) ↔ InitialKnown (971+i.val) := by
  apply certified_block 971 15 99 (by decide) (by decide)
  decide +kernel

private lemma certified_100 : ∀ i : Fin 15, P (986+i.val) ↔ InitialKnown (986+i.val) := by
  apply certified_block 986 15 100 (by decide) (by decide)
  decide +kernel
#eval do
  IO.println "Certified integers below 1001"
  (← IO.getStdout).flush


end OMA.A070931Work
