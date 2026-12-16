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



set_option maxRecDepth 10000
set_option maxHeartbeats 0

private lemma check_0 : ∀ k : Fin 100, testP (k.val+0) ↔
    (k.val+0) = 1 ∨ (k.val+0) = 64 ∨ (k.val+0) = 68 ∨ (k.val+0) = 120 ∨ (k.val+0) = 729 ∨ (k.val+0) = 4096 := by decide +kernel

private lemma check_100 : ∀ k : Fin 100, testP (k.val+100) ↔
    (k.val+100) = 1 ∨ (k.val+100) = 64 ∨ (k.val+100) = 68 ∨ (k.val+100) = 120 ∨ (k.val+100) = 729 ∨ (k.val+100) = 4096 := by decide +kernel

private lemma check_200 : ∀ k : Fin 100, testP (k.val+200) ↔
    (k.val+200) = 1 ∨ (k.val+200) = 64 ∨ (k.val+200) = 68 ∨ (k.val+200) = 120 ∨ (k.val+200) = 729 ∨ (k.val+200) = 4096 := by decide +kernel

private lemma check_300 : ∀ k : Fin 100, testP (k.val+300) ↔
    (k.val+300) = 1 ∨ (k.val+300) = 64 ∨ (k.val+300) = 68 ∨ (k.val+300) = 120 ∨ (k.val+300) = 729 ∨ (k.val+300) = 4096 := by decide +kernel

private lemma check_400 : ∀ k : Fin 100, testP (k.val+400) ↔
    (k.val+400) = 1 ∨ (k.val+400) = 64 ∨ (k.val+400) = 68 ∨ (k.val+400) = 120 ∨ (k.val+400) = 729 ∨ (k.val+400) = 4096 := by decide +kernel

private lemma check_500 : ∀ k : Fin 100, testP (k.val+500) ↔
    (k.val+500) = 1 ∨ (k.val+500) = 64 ∨ (k.val+500) = 68 ∨ (k.val+500) = 120 ∨ (k.val+500) = 729 ∨ (k.val+500) = 4096 := by decide +kernel

private lemma check_600 : ∀ k : Fin 100, testP (k.val+600) ↔
    (k.val+600) = 1 ∨ (k.val+600) = 64 ∨ (k.val+600) = 68 ∨ (k.val+600) = 120 ∨ (k.val+600) = 729 ∨ (k.val+600) = 4096 := by decide +kernel

private lemma check_700 : ∀ k : Fin 100, testP (k.val+700) ↔
    (k.val+700) = 1 ∨ (k.val+700) = 64 ∨ (k.val+700) = 68 ∨ (k.val+700) = 120 ∨ (k.val+700) = 729 ∨ (k.val+700) = 4096 := by decide +kernel

private lemma check_800 : ∀ k : Fin 100, testP (k.val+800) ↔
    (k.val+800) = 1 ∨ (k.val+800) = 64 ∨ (k.val+800) = 68 ∨ (k.val+800) = 120 ∨ (k.val+800) = 729 ∨ (k.val+800) = 4096 := by decide +kernel

private lemma check_900 : ∀ k : Fin 100, testP (k.val+900) ↔
    (k.val+900) = 1 ∨ (k.val+900) = 64 ∨ (k.val+900) = 68 ∨ (k.val+900) = 120 ∨ (k.val+900) = 729 ∨ (k.val+900) = 4096 := by decide +kernel

private lemma check_1000 : ∀ k : Fin 100, testP (k.val+1000) ↔
    (k.val+1000) = 1 ∨ (k.val+1000) = 64 ∨ (k.val+1000) = 68 ∨ (k.val+1000) = 120 ∨ (k.val+1000) = 729 ∨ (k.val+1000) = 4096 := by decide +kernel

private lemma check_1100 : ∀ k : Fin 100, testP (k.val+1100) ↔
    (k.val+1100) = 1 ∨ (k.val+1100) = 64 ∨ (k.val+1100) = 68 ∨ (k.val+1100) = 120 ∨ (k.val+1100) = 729 ∨ (k.val+1100) = 4096 := by decide +kernel

private lemma check_1200 : ∀ k : Fin 100, testP (k.val+1200) ↔
    (k.val+1200) = 1 ∨ (k.val+1200) = 64 ∨ (k.val+1200) = 68 ∨ (k.val+1200) = 120 ∨ (k.val+1200) = 729 ∨ (k.val+1200) = 4096 := by decide +kernel

private lemma check_1300 : ∀ k : Fin 100, testP (k.val+1300) ↔
    (k.val+1300) = 1 ∨ (k.val+1300) = 64 ∨ (k.val+1300) = 68 ∨ (k.val+1300) = 120 ∨ (k.val+1300) = 729 ∨ (k.val+1300) = 4096 := by decide +kernel

private lemma check_1400 : ∀ k : Fin 100, testP (k.val+1400) ↔
    (k.val+1400) = 1 ∨ (k.val+1400) = 64 ∨ (k.val+1400) = 68 ∨ (k.val+1400) = 120 ∨ (k.val+1400) = 729 ∨ (k.val+1400) = 4096 := by decide +kernel

private lemma check_1500 : ∀ k : Fin 100, testP (k.val+1500) ↔
    (k.val+1500) = 1 ∨ (k.val+1500) = 64 ∨ (k.val+1500) = 68 ∨ (k.val+1500) = 120 ∨ (k.val+1500) = 729 ∨ (k.val+1500) = 4096 := by decide +kernel

private lemma check_1600 : ∀ k : Fin 100, testP (k.val+1600) ↔
    (k.val+1600) = 1 ∨ (k.val+1600) = 64 ∨ (k.val+1600) = 68 ∨ (k.val+1600) = 120 ∨ (k.val+1600) = 729 ∨ (k.val+1600) = 4096 := by decide +kernel

private lemma check_1700 : ∀ k : Fin 100, testP (k.val+1700) ↔
    (k.val+1700) = 1 ∨ (k.val+1700) = 64 ∨ (k.val+1700) = 68 ∨ (k.val+1700) = 120 ∨ (k.val+1700) = 729 ∨ (k.val+1700) = 4096 := by decide +kernel

private lemma check_1800 : ∀ k : Fin 100, testP (k.val+1800) ↔
    (k.val+1800) = 1 ∨ (k.val+1800) = 64 ∨ (k.val+1800) = 68 ∨ (k.val+1800) = 120 ∨ (k.val+1800) = 729 ∨ (k.val+1800) = 4096 := by decide +kernel

private lemma check_1900 : ∀ k : Fin 100, testP (k.val+1900) ↔
    (k.val+1900) = 1 ∨ (k.val+1900) = 64 ∨ (k.val+1900) = 68 ∨ (k.val+1900) = 120 ∨ (k.val+1900) = 729 ∨ (k.val+1900) = 4096 := by decide +kernel

private lemma check_2000 : ∀ k : Fin 100, testP (k.val+2000) ↔
    (k.val+2000) = 1 ∨ (k.val+2000) = 64 ∨ (k.val+2000) = 68 ∨ (k.val+2000) = 120 ∨ (k.val+2000) = 729 ∨ (k.val+2000) = 4096 := by decide +kernel

private lemma check_2100 : ∀ k : Fin 100, testP (k.val+2100) ↔
    (k.val+2100) = 1 ∨ (k.val+2100) = 64 ∨ (k.val+2100) = 68 ∨ (k.val+2100) = 120 ∨ (k.val+2100) = 729 ∨ (k.val+2100) = 4096 := by decide +kernel

private lemma check_2200 : ∀ k : Fin 100, testP (k.val+2200) ↔
    (k.val+2200) = 1 ∨ (k.val+2200) = 64 ∨ (k.val+2200) = 68 ∨ (k.val+2200) = 120 ∨ (k.val+2200) = 729 ∨ (k.val+2200) = 4096 := by decide +kernel

private lemma check_2300 : ∀ k : Fin 100, testP (k.val+2300) ↔
    (k.val+2300) = 1 ∨ (k.val+2300) = 64 ∨ (k.val+2300) = 68 ∨ (k.val+2300) = 120 ∨ (k.val+2300) = 729 ∨ (k.val+2300) = 4096 := by decide +kernel

private lemma check_2400 : ∀ k : Fin 100, testP (k.val+2400) ↔
    (k.val+2400) = 1 ∨ (k.val+2400) = 64 ∨ (k.val+2400) = 68 ∨ (k.val+2400) = 120 ∨ (k.val+2400) = 729 ∨ (k.val+2400) = 4096 := by decide +kernel

private lemma check_2500 : ∀ k : Fin 100, testP (k.val+2500) ↔
    (k.val+2500) = 1 ∨ (k.val+2500) = 64 ∨ (k.val+2500) = 68 ∨ (k.val+2500) = 120 ∨ (k.val+2500) = 729 ∨ (k.val+2500) = 4096 := by decide +kernel

private lemma check_2600 : ∀ k : Fin 100, testP (k.val+2600) ↔
    (k.val+2600) = 1 ∨ (k.val+2600) = 64 ∨ (k.val+2600) = 68 ∨ (k.val+2600) = 120 ∨ (k.val+2600) = 729 ∨ (k.val+2600) = 4096 := by decide +kernel

private lemma check_2700 : ∀ k : Fin 100, testP (k.val+2700) ↔
    (k.val+2700) = 1 ∨ (k.val+2700) = 64 ∨ (k.val+2700) = 68 ∨ (k.val+2700) = 120 ∨ (k.val+2700) = 729 ∨ (k.val+2700) = 4096 := by decide +kernel

private lemma check_2800 : ∀ k : Fin 100, testP (k.val+2800) ↔
    (k.val+2800) = 1 ∨ (k.val+2800) = 64 ∨ (k.val+2800) = 68 ∨ (k.val+2800) = 120 ∨ (k.val+2800) = 729 ∨ (k.val+2800) = 4096 := by decide +kernel

private lemma check_2900 : ∀ k : Fin 100, testP (k.val+2900) ↔
    (k.val+2900) = 1 ∨ (k.val+2900) = 64 ∨ (k.val+2900) = 68 ∨ (k.val+2900) = 120 ∨ (k.val+2900) = 729 ∨ (k.val+2900) = 4096 := by decide +kernel

private lemma check_3000 : ∀ k : Fin 100, testP (k.val+3000) ↔
    (k.val+3000) = 1 ∨ (k.val+3000) = 64 ∨ (k.val+3000) = 68 ∨ (k.val+3000) = 120 ∨ (k.val+3000) = 729 ∨ (k.val+3000) = 4096 := by decide +kernel

private lemma check_3100 : ∀ k : Fin 100, testP (k.val+3100) ↔
    (k.val+3100) = 1 ∨ (k.val+3100) = 64 ∨ (k.val+3100) = 68 ∨ (k.val+3100) = 120 ∨ (k.val+3100) = 729 ∨ (k.val+3100) = 4096 := by decide +kernel

private lemma check_3200 : ∀ k : Fin 100, testP (k.val+3200) ↔
    (k.val+3200) = 1 ∨ (k.val+3200) = 64 ∨ (k.val+3200) = 68 ∨ (k.val+3200) = 120 ∨ (k.val+3200) = 729 ∨ (k.val+3200) = 4096 := by decide +kernel

private lemma check_3300 : ∀ k : Fin 100, testP (k.val+3300) ↔
    (k.val+3300) = 1 ∨ (k.val+3300) = 64 ∨ (k.val+3300) = 68 ∨ (k.val+3300) = 120 ∨ (k.val+3300) = 729 ∨ (k.val+3300) = 4096 := by decide +kernel

private lemma check_3400 : ∀ k : Fin 100, testP (k.val+3400) ↔
    (k.val+3400) = 1 ∨ (k.val+3400) = 64 ∨ (k.val+3400) = 68 ∨ (k.val+3400) = 120 ∨ (k.val+3400) = 729 ∨ (k.val+3400) = 4096 := by decide +kernel

private lemma check_3500 : ∀ k : Fin 100, testP (k.val+3500) ↔
    (k.val+3500) = 1 ∨ (k.val+3500) = 64 ∨ (k.val+3500) = 68 ∨ (k.val+3500) = 120 ∨ (k.val+3500) = 729 ∨ (k.val+3500) = 4096 := by decide +kernel

private lemma check_3600 : ∀ k : Fin 100, testP (k.val+3600) ↔
    (k.val+3600) = 1 ∨ (k.val+3600) = 64 ∨ (k.val+3600) = 68 ∨ (k.val+3600) = 120 ∨ (k.val+3600) = 729 ∨ (k.val+3600) = 4096 := by decide +kernel

private lemma check_3700 : ∀ k : Fin 100, testP (k.val+3700) ↔
    (k.val+3700) = 1 ∨ (k.val+3700) = 64 ∨ (k.val+3700) = 68 ∨ (k.val+3700) = 120 ∨ (k.val+3700) = 729 ∨ (k.val+3700) = 4096 := by decide +kernel

private lemma check_3800 : ∀ k : Fin 100, testP (k.val+3800) ↔
    (k.val+3800) = 1 ∨ (k.val+3800) = 64 ∨ (k.val+3800) = 68 ∨ (k.val+3800) = 120 ∨ (k.val+3800) = 729 ∨ (k.val+3800) = 4096 := by decide +kernel

private lemma check_3900 : ∀ k : Fin 100, testP (k.val+3900) ↔
    (k.val+3900) = 1 ∨ (k.val+3900) = 64 ∨ (k.val+3900) = 68 ∨ (k.val+3900) = 120 ∨ (k.val+3900) = 729 ∨ (k.val+3900) = 4096 := by decide +kernel

private lemma check_4000 : ∀ k : Fin 100, testP (k.val+4000) ↔
    (k.val+4000) = 1 ∨ (k.val+4000) = 64 ∨ (k.val+4000) = 68 ∨ (k.val+4000) = 120 ∨ (k.val+4000) = 729 ∨ (k.val+4000) = 4096 := by decide +kernel

private lemma check_4100 : ∀ k : Fin 100, testP (k.val+4100) ↔
    (k.val+4100) = 1 ∨ (k.val+4100) = 64 ∨ (k.val+4100) = 68 ∨ (k.val+4100) = 120 ∨ (k.val+4100) = 729 ∨ (k.val+4100) = 4096 := by decide +kernel

private lemma check_4200 : ∀ k : Fin 100, testP (k.val+4200) ↔
    (k.val+4200) = 1 ∨ (k.val+4200) = 64 ∨ (k.val+4200) = 68 ∨ (k.val+4200) = 120 ∨ (k.val+4200) = 729 ∨ (k.val+4200) = 4096 := by decide +kernel

private lemma check_4300 : ∀ k : Fin 100, testP (k.val+4300) ↔
    (k.val+4300) = 1 ∨ (k.val+4300) = 64 ∨ (k.val+4300) = 68 ∨ (k.val+4300) = 120 ∨ (k.val+4300) = 729 ∨ (k.val+4300) = 4096 := by decide +kernel

private lemma check_4400 : ∀ k : Fin 100, testP (k.val+4400) ↔
    (k.val+4400) = 1 ∨ (k.val+4400) = 64 ∨ (k.val+4400) = 68 ∨ (k.val+4400) = 120 ∨ (k.val+4400) = 729 ∨ (k.val+4400) = 4096 := by decide +kernel

private lemma check_4500 : ∀ k : Fin 100, testP (k.val+4500) ↔
    (k.val+4500) = 1 ∨ (k.val+4500) = 64 ∨ (k.val+4500) = 68 ∨ (k.val+4500) = 120 ∨ (k.val+4500) = 729 ∨ (k.val+4500) = 4096 := by decide +kernel

private lemma check_4600 : ∀ k : Fin 100, testP (k.val+4600) ↔
    (k.val+4600) = 1 ∨ (k.val+4600) = 64 ∨ (k.val+4600) = 68 ∨ (k.val+4600) = 120 ∨ (k.val+4600) = 729 ∨ (k.val+4600) = 4096 := by decide +kernel

private lemma check_4700 : ∀ k : Fin 100, testP (k.val+4700) ↔
    (k.val+4700) = 1 ∨ (k.val+4700) = 64 ∨ (k.val+4700) = 68 ∨ (k.val+4700) = 120 ∨ (k.val+4700) = 729 ∨ (k.val+4700) = 4096 := by decide +kernel

private lemma check_4800 : ∀ k : Fin 100, testP (k.val+4800) ↔
    (k.val+4800) = 1 ∨ (k.val+4800) = 64 ∨ (k.val+4800) = 68 ∨ (k.val+4800) = 120 ∨ (k.val+4800) = 729 ∨ (k.val+4800) = 4096 := by decide +kernel

private lemma check_4900 : ∀ k : Fin 100, testP (k.val+4900) ↔
    (k.val+4900) = 1 ∨ (k.val+4900) = 64 ∨ (k.val+4900) = 68 ∨ (k.val+4900) = 120 ∨ (k.val+4900) = 729 ∨ (k.val+4900) = 4096 := by decide +kernel

private lemma check_5000 : ∀ k : Fin 100, testP (k.val+5000) ↔
    (k.val+5000) = 1 ∨ (k.val+5000) = 64 ∨ (k.val+5000) = 68 ∨ (k.val+5000) = 120 ∨ (k.val+5000) = 729 ∨ (k.val+5000) = 4096 := by decide +kernel

private lemma check_5100 : ∀ k : Fin 100, testP (k.val+5100) ↔
    (k.val+5100) = 1 ∨ (k.val+5100) = 64 ∨ (k.val+5100) = 68 ∨ (k.val+5100) = 120 ∨ (k.val+5100) = 729 ∨ (k.val+5100) = 4096 := by decide +kernel

private lemma check_5200 : ∀ k : Fin 100, testP (k.val+5200) ↔
    (k.val+5200) = 1 ∨ (k.val+5200) = 64 ∨ (k.val+5200) = 68 ∨ (k.val+5200) = 120 ∨ (k.val+5200) = 729 ∨ (k.val+5200) = 4096 := by decide +kernel

private lemma check_5300 : ∀ k : Fin 100, testP (k.val+5300) ↔
    (k.val+5300) = 1 ∨ (k.val+5300) = 64 ∨ (k.val+5300) = 68 ∨ (k.val+5300) = 120 ∨ (k.val+5300) = 729 ∨ (k.val+5300) = 4096 := by decide +kernel

private lemma check_5400 : ∀ k : Fin 100, testP (k.val+5400) ↔
    (k.val+5400) = 1 ∨ (k.val+5400) = 64 ∨ (k.val+5400) = 68 ∨ (k.val+5400) = 120 ∨ (k.val+5400) = 729 ∨ (k.val+5400) = 4096 := by decide +kernel

private lemma check_5500 : ∀ k : Fin 100, testP (k.val+5500) ↔
    (k.val+5500) = 1 ∨ (k.val+5500) = 64 ∨ (k.val+5500) = 68 ∨ (k.val+5500) = 120 ∨ (k.val+5500) = 729 ∨ (k.val+5500) = 4096 := by decide +kernel

private lemma check_5600 : ∀ k : Fin 100, testP (k.val+5600) ↔
    (k.val+5600) = 1 ∨ (k.val+5600) = 64 ∨ (k.val+5600) = 68 ∨ (k.val+5600) = 120 ∨ (k.val+5600) = 729 ∨ (k.val+5600) = 4096 := by decide +kernel

private lemma check_5700 : ∀ k : Fin 100, testP (k.val+5700) ↔
    (k.val+5700) = 1 ∨ (k.val+5700) = 64 ∨ (k.val+5700) = 68 ∨ (k.val+5700) = 120 ∨ (k.val+5700) = 729 ∨ (k.val+5700) = 4096 := by decide +kernel

private lemma check_5800 : ∀ k : Fin 100, testP (k.val+5800) ↔
    (k.val+5800) = 1 ∨ (k.val+5800) = 64 ∨ (k.val+5800) = 68 ∨ (k.val+5800) = 120 ∨ (k.val+5800) = 729 ∨ (k.val+5800) = 4096 := by decide +kernel

private lemma check_5900 : ∀ k : Fin 100, testP (k.val+5900) ↔
    (k.val+5900) = 1 ∨ (k.val+5900) = 64 ∨ (k.val+5900) = 68 ∨ (k.val+5900) = 120 ∨ (k.val+5900) = 729 ∨ (k.val+5900) = 4096 := by decide +kernel

private lemma check_6000 : ∀ k : Fin 100, testP (k.val+6000) ↔
    (k.val+6000) = 1 ∨ (k.val+6000) = 64 ∨ (k.val+6000) = 68 ∨ (k.val+6000) = 120 ∨ (k.val+6000) = 729 ∨ (k.val+6000) = 4096 := by decide +kernel

private lemma check_6100 : ∀ k : Fin 100, testP (k.val+6100) ↔
    (k.val+6100) = 1 ∨ (k.val+6100) = 64 ∨ (k.val+6100) = 68 ∨ (k.val+6100) = 120 ∨ (k.val+6100) = 729 ∨ (k.val+6100) = 4096 := by decide +kernel

private lemma check_6200 : ∀ k : Fin 100, testP (k.val+6200) ↔
    (k.val+6200) = 1 ∨ (k.val+6200) = 64 ∨ (k.val+6200) = 68 ∨ (k.val+6200) = 120 ∨ (k.val+6200) = 729 ∨ (k.val+6200) = 4096 := by decide +kernel

private lemma check_6300 : ∀ k : Fin 100, testP (k.val+6300) ↔
    (k.val+6300) = 1 ∨ (k.val+6300) = 64 ∨ (k.val+6300) = 68 ∨ (k.val+6300) = 120 ∨ (k.val+6300) = 729 ∨ (k.val+6300) = 4096 := by decide +kernel

private lemma check_6400 : ∀ k : Fin 100, testP (k.val+6400) ↔
    (k.val+6400) = 1 ∨ (k.val+6400) = 64 ∨ (k.val+6400) = 68 ∨ (k.val+6400) = 120 ∨ (k.val+6400) = 729 ∨ (k.val+6400) = 4096 := by decide +kernel

private lemma check_6500 : ∀ k : Fin 100, testP (k.val+6500) ↔
    (k.val+6500) = 1 ∨ (k.val+6500) = 64 ∨ (k.val+6500) = 68 ∨ (k.val+6500) = 120 ∨ (k.val+6500) = 729 ∨ (k.val+6500) = 4096 := by decide +kernel

private lemma check_6600 : ∀ k : Fin 100, testP (k.val+6600) ↔
    (k.val+6600) = 1 ∨ (k.val+6600) = 64 ∨ (k.val+6600) = 68 ∨ (k.val+6600) = 120 ∨ (k.val+6600) = 729 ∨ (k.val+6600) = 4096 := by decide +kernel

private lemma check_6700 : ∀ k : Fin 100, testP (k.val+6700) ↔
    (k.val+6700) = 1 ∨ (k.val+6700) = 64 ∨ (k.val+6700) = 68 ∨ (k.val+6700) = 120 ∨ (k.val+6700) = 729 ∨ (k.val+6700) = 4096 := by decide +kernel

private lemma check_6800 : ∀ k : Fin 100, testP (k.val+6800) ↔
    (k.val+6800) = 1 ∨ (k.val+6800) = 64 ∨ (k.val+6800) = 68 ∨ (k.val+6800) = 120 ∨ (k.val+6800) = 729 ∨ (k.val+6800) = 4096 := by decide +kernel

private lemma check_6900 : ∀ k : Fin 100, testP (k.val+6900) ↔
    (k.val+6900) = 1 ∨ (k.val+6900) = 64 ∨ (k.val+6900) = 68 ∨ (k.val+6900) = 120 ∨ (k.val+6900) = 729 ∨ (k.val+6900) = 4096 := by decide +kernel

private lemma check_7000 : ∀ k : Fin 100, testP (k.val+7000) ↔
    (k.val+7000) = 1 ∨ (k.val+7000) = 64 ∨ (k.val+7000) = 68 ∨ (k.val+7000) = 120 ∨ (k.val+7000) = 729 ∨ (k.val+7000) = 4096 := by decide +kernel

private lemma check_7100 : ∀ k : Fin 100, testP (k.val+7100) ↔
    (k.val+7100) = 1 ∨ (k.val+7100) = 64 ∨ (k.val+7100) = 68 ∨ (k.val+7100) = 120 ∨ (k.val+7100) = 729 ∨ (k.val+7100) = 4096 := by decide +kernel

private lemma check_7200 : ∀ k : Fin 100, testP (k.val+7200) ↔
    (k.val+7200) = 1 ∨ (k.val+7200) = 64 ∨ (k.val+7200) = 68 ∨ (k.val+7200) = 120 ∨ (k.val+7200) = 729 ∨ (k.val+7200) = 4096 := by decide +kernel

private lemma check_7300 : ∀ k : Fin 100, testP (k.val+7300) ↔
    (k.val+7300) = 1 ∨ (k.val+7300) = 64 ∨ (k.val+7300) = 68 ∨ (k.val+7300) = 120 ∨ (k.val+7300) = 729 ∨ (k.val+7300) = 4096 := by decide +kernel

private lemma check_7400 : ∀ k : Fin 100, testP (k.val+7400) ↔
    (k.val+7400) = 1 ∨ (k.val+7400) = 64 ∨ (k.val+7400) = 68 ∨ (k.val+7400) = 120 ∨ (k.val+7400) = 729 ∨ (k.val+7400) = 4096 := by decide +kernel

private lemma check_7500 : ∀ k : Fin 100, testP (k.val+7500) ↔
    (k.val+7500) = 1 ∨ (k.val+7500) = 64 ∨ (k.val+7500) = 68 ∨ (k.val+7500) = 120 ∨ (k.val+7500) = 729 ∨ (k.val+7500) = 4096 := by decide +kernel

private lemma check_7600 : ∀ k : Fin 100, testP (k.val+7600) ↔
    (k.val+7600) = 1 ∨ (k.val+7600) = 64 ∨ (k.val+7600) = 68 ∨ (k.val+7600) = 120 ∨ (k.val+7600) = 729 ∨ (k.val+7600) = 4096 := by decide +kernel

private lemma check_7700 : ∀ k : Fin 100, testP (k.val+7700) ↔
    (k.val+7700) = 1 ∨ (k.val+7700) = 64 ∨ (k.val+7700) = 68 ∨ (k.val+7700) = 120 ∨ (k.val+7700) = 729 ∨ (k.val+7700) = 4096 := by decide +kernel

private lemma check_7800 : ∀ k : Fin 100, testP (k.val+7800) ↔
    (k.val+7800) = 1 ∨ (k.val+7800) = 64 ∨ (k.val+7800) = 68 ∨ (k.val+7800) = 120 ∨ (k.val+7800) = 729 ∨ (k.val+7800) = 4096 := by decide +kernel

private lemma check_7900 : ∀ k : Fin 100, testP (k.val+7900) ↔
    (k.val+7900) = 1 ∨ (k.val+7900) = 64 ∨ (k.val+7900) = 68 ∨ (k.val+7900) = 120 ∨ (k.val+7900) = 729 ∨ (k.val+7900) = 4096 := by decide +kernel

private lemma check_8000 : ∀ k : Fin 100, testP (k.val+8000) ↔
    (k.val+8000) = 1 ∨ (k.val+8000) = 64 ∨ (k.val+8000) = 68 ∨ (k.val+8000) = 120 ∨ (k.val+8000) = 729 ∨ (k.val+8000) = 4096 := by decide +kernel

private lemma check_8100 : ∀ k : Fin 100, testP (k.val+8100) ↔
    (k.val+8100) = 1 ∨ (k.val+8100) = 64 ∨ (k.val+8100) = 68 ∨ (k.val+8100) = 120 ∨ (k.val+8100) = 729 ∨ (k.val+8100) = 4096 := by decide +kernel

private lemma check_8200 : ∀ k : Fin 100, testP (k.val+8200) ↔
    (k.val+8200) = 1 ∨ (k.val+8200) = 64 ∨ (k.val+8200) = 68 ∨ (k.val+8200) = 120 ∨ (k.val+8200) = 729 ∨ (k.val+8200) = 4096 := by decide +kernel

private lemma check_8300 : ∀ k : Fin 100, testP (k.val+8300) ↔
    (k.val+8300) = 1 ∨ (k.val+8300) = 64 ∨ (k.val+8300) = 68 ∨ (k.val+8300) = 120 ∨ (k.val+8300) = 729 ∨ (k.val+8300) = 4096 := by decide +kernel

private lemma check_8400 : ∀ k : Fin 100, testP (k.val+8400) ↔
    (k.val+8400) = 1 ∨ (k.val+8400) = 64 ∨ (k.val+8400) = 68 ∨ (k.val+8400) = 120 ∨ (k.val+8400) = 729 ∨ (k.val+8400) = 4096 := by decide +kernel

private lemma check_8500 : ∀ k : Fin 100, testP (k.val+8500) ↔
    (k.val+8500) = 1 ∨ (k.val+8500) = 64 ∨ (k.val+8500) = 68 ∨ (k.val+8500) = 120 ∨ (k.val+8500) = 729 ∨ (k.val+8500) = 4096 := by decide +kernel

private lemma check_8600 : ∀ k : Fin 100, testP (k.val+8600) ↔
    (k.val+8600) = 1 ∨ (k.val+8600) = 64 ∨ (k.val+8600) = 68 ∨ (k.val+8600) = 120 ∨ (k.val+8600) = 729 ∨ (k.val+8600) = 4096 := by decide +kernel

private lemma check_8700 : ∀ k : Fin 100, testP (k.val+8700) ↔
    (k.val+8700) = 1 ∨ (k.val+8700) = 64 ∨ (k.val+8700) = 68 ∨ (k.val+8700) = 120 ∨ (k.val+8700) = 729 ∨ (k.val+8700) = 4096 := by decide +kernel

private lemma check_8800 : ∀ k : Fin 100, testP (k.val+8800) ↔
    (k.val+8800) = 1 ∨ (k.val+8800) = 64 ∨ (k.val+8800) = 68 ∨ (k.val+8800) = 120 ∨ (k.val+8800) = 729 ∨ (k.val+8800) = 4096 := by decide +kernel

private lemma check_8900 : ∀ k : Fin 100, testP (k.val+8900) ↔
    (k.val+8900) = 1 ∨ (k.val+8900) = 64 ∨ (k.val+8900) = 68 ∨ (k.val+8900) = 120 ∨ (k.val+8900) = 729 ∨ (k.val+8900) = 4096 := by decide +kernel

private lemma check_9000 : ∀ k : Fin 100, testP (k.val+9000) ↔
    (k.val+9000) = 1 ∨ (k.val+9000) = 64 ∨ (k.val+9000) = 68 ∨ (k.val+9000) = 120 ∨ (k.val+9000) = 729 ∨ (k.val+9000) = 4096 := by decide +kernel

private lemma check_9100 : ∀ k : Fin 100, testP (k.val+9100) ↔
    (k.val+9100) = 1 ∨ (k.val+9100) = 64 ∨ (k.val+9100) = 68 ∨ (k.val+9100) = 120 ∨ (k.val+9100) = 729 ∨ (k.val+9100) = 4096 := by decide +kernel

private lemma check_9200 : ∀ k : Fin 100, testP (k.val+9200) ↔
    (k.val+9200) = 1 ∨ (k.val+9200) = 64 ∨ (k.val+9200) = 68 ∨ (k.val+9200) = 120 ∨ (k.val+9200) = 729 ∨ (k.val+9200) = 4096 := by decide +kernel

private lemma check_9300 : ∀ k : Fin 100, testP (k.val+9300) ↔
    (k.val+9300) = 1 ∨ (k.val+9300) = 64 ∨ (k.val+9300) = 68 ∨ (k.val+9300) = 120 ∨ (k.val+9300) = 729 ∨ (k.val+9300) = 4096 := by decide +kernel

private lemma check_9400 : ∀ k : Fin 100, testP (k.val+9400) ↔
    (k.val+9400) = 1 ∨ (k.val+9400) = 64 ∨ (k.val+9400) = 68 ∨ (k.val+9400) = 120 ∨ (k.val+9400) = 729 ∨ (k.val+9400) = 4096 := by decide +kernel

private lemma check_9500 : ∀ k : Fin 100, testP (k.val+9500) ↔
    (k.val+9500) = 1 ∨ (k.val+9500) = 64 ∨ (k.val+9500) = 68 ∨ (k.val+9500) = 120 ∨ (k.val+9500) = 729 ∨ (k.val+9500) = 4096 := by decide +kernel

private lemma check_9600 : ∀ k : Fin 100, testP (k.val+9600) ↔
    (k.val+9600) = 1 ∨ (k.val+9600) = 64 ∨ (k.val+9600) = 68 ∨ (k.val+9600) = 120 ∨ (k.val+9600) = 729 ∨ (k.val+9600) = 4096 := by decide +kernel

private lemma check_9700 : ∀ k : Fin 100, testP (k.val+9700) ↔
    (k.val+9700) = 1 ∨ (k.val+9700) = 64 ∨ (k.val+9700) = 68 ∨ (k.val+9700) = 120 ∨ (k.val+9700) = 729 ∨ (k.val+9700) = 4096 := by decide +kernel

private lemma check_9800 : ∀ k : Fin 100, testP (k.val+9800) ↔
    (k.val+9800) = 1 ∨ (k.val+9800) = 64 ∨ (k.val+9800) = 68 ∨ (k.val+9800) = 120 ∨ (k.val+9800) = 729 ∨ (k.val+9800) = 4096 := by decide +kernel

private lemma check_9900 : ∀ k : Fin 100, testP (k.val+9900) ↔
    (k.val+9900) = 1 ∨ (k.val+9900) = 64 ∨ (k.val+9900) = 68 ∨ (k.val+9900) = 120 ∨ (k.val+9900) = 729 ∨ (k.val+9900) = 4096 := by decide +kernel

lemma initial_segment_10000 (k : ℕ) (hk : k < 10000) :
    P k ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120 ∨ k = 729 ∨ k = 4096 := by
  rw [P_iff_testP]
  by_cases hb : k < 100
  · have h := check_0 ⟨k-0, by omega⟩
    have he : k-0+0 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 200
  · have h := check_100 ⟨k-100, by omega⟩
    have he : k-100+100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 300
  · have h := check_200 ⟨k-200, by omega⟩
    have he : k-200+200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 400
  · have h := check_300 ⟨k-300, by omega⟩
    have he : k-300+300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 500
  · have h := check_400 ⟨k-400, by omega⟩
    have he : k-400+400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 600
  · have h := check_500 ⟨k-500, by omega⟩
    have he : k-500+500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 700
  · have h := check_600 ⟨k-600, by omega⟩
    have he : k-600+600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 800
  · have h := check_700 ⟨k-700, by omega⟩
    have he : k-700+700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 900
  · have h := check_800 ⟨k-800, by omega⟩
    have he : k-800+800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1000
  · have h := check_900 ⟨k-900, by omega⟩
    have he : k-900+900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1100
  · have h := check_1000 ⟨k-1000, by omega⟩
    have he : k-1000+1000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1200
  · have h := check_1100 ⟨k-1100, by omega⟩
    have he : k-1100+1100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1300
  · have h := check_1200 ⟨k-1200, by omega⟩
    have he : k-1200+1200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1400
  · have h := check_1300 ⟨k-1300, by omega⟩
    have he : k-1300+1300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1500
  · have h := check_1400 ⟨k-1400, by omega⟩
    have he : k-1400+1400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1600
  · have h := check_1500 ⟨k-1500, by omega⟩
    have he : k-1500+1500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1700
  · have h := check_1600 ⟨k-1600, by omega⟩
    have he : k-1600+1600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1800
  · have h := check_1700 ⟨k-1700, by omega⟩
    have he : k-1700+1700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 1900
  · have h := check_1800 ⟨k-1800, by omega⟩
    have he : k-1800+1800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2000
  · have h := check_1900 ⟨k-1900, by omega⟩
    have he : k-1900+1900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2100
  · have h := check_2000 ⟨k-2000, by omega⟩
    have he : k-2000+2000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2200
  · have h := check_2100 ⟨k-2100, by omega⟩
    have he : k-2100+2100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2300
  · have h := check_2200 ⟨k-2200, by omega⟩
    have he : k-2200+2200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2400
  · have h := check_2300 ⟨k-2300, by omega⟩
    have he : k-2300+2300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2500
  · have h := check_2400 ⟨k-2400, by omega⟩
    have he : k-2400+2400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2600
  · have h := check_2500 ⟨k-2500, by omega⟩
    have he : k-2500+2500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2700
  · have h := check_2600 ⟨k-2600, by omega⟩
    have he : k-2600+2600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2800
  · have h := check_2700 ⟨k-2700, by omega⟩
    have he : k-2700+2700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 2900
  · have h := check_2800 ⟨k-2800, by omega⟩
    have he : k-2800+2800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3000
  · have h := check_2900 ⟨k-2900, by omega⟩
    have he : k-2900+2900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3100
  · have h := check_3000 ⟨k-3000, by omega⟩
    have he : k-3000+3000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3200
  · have h := check_3100 ⟨k-3100, by omega⟩
    have he : k-3100+3100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3300
  · have h := check_3200 ⟨k-3200, by omega⟩
    have he : k-3200+3200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3400
  · have h := check_3300 ⟨k-3300, by omega⟩
    have he : k-3300+3300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3500
  · have h := check_3400 ⟨k-3400, by omega⟩
    have he : k-3400+3400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3600
  · have h := check_3500 ⟨k-3500, by omega⟩
    have he : k-3500+3500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3700
  · have h := check_3600 ⟨k-3600, by omega⟩
    have he : k-3600+3600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3800
  · have h := check_3700 ⟨k-3700, by omega⟩
    have he : k-3700+3700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 3900
  · have h := check_3800 ⟨k-3800, by omega⟩
    have he : k-3800+3800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4000
  · have h := check_3900 ⟨k-3900, by omega⟩
    have he : k-3900+3900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4100
  · have h := check_4000 ⟨k-4000, by omega⟩
    have he : k-4000+4000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4200
  · have h := check_4100 ⟨k-4100, by omega⟩
    have he : k-4100+4100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4300
  · have h := check_4200 ⟨k-4200, by omega⟩
    have he : k-4200+4200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4400
  · have h := check_4300 ⟨k-4300, by omega⟩
    have he : k-4300+4300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4500
  · have h := check_4400 ⟨k-4400, by omega⟩
    have he : k-4400+4400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4600
  · have h := check_4500 ⟨k-4500, by omega⟩
    have he : k-4500+4500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4700
  · have h := check_4600 ⟨k-4600, by omega⟩
    have he : k-4600+4600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4800
  · have h := check_4700 ⟨k-4700, by omega⟩
    have he : k-4700+4700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 4900
  · have h := check_4800 ⟨k-4800, by omega⟩
    have he : k-4800+4800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5000
  · have h := check_4900 ⟨k-4900, by omega⟩
    have he : k-4900+4900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5100
  · have h := check_5000 ⟨k-5000, by omega⟩
    have he : k-5000+5000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5200
  · have h := check_5100 ⟨k-5100, by omega⟩
    have he : k-5100+5100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5300
  · have h := check_5200 ⟨k-5200, by omega⟩
    have he : k-5200+5200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5400
  · have h := check_5300 ⟨k-5300, by omega⟩
    have he : k-5300+5300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5500
  · have h := check_5400 ⟨k-5400, by omega⟩
    have he : k-5400+5400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5600
  · have h := check_5500 ⟨k-5500, by omega⟩
    have he : k-5500+5500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5700
  · have h := check_5600 ⟨k-5600, by omega⟩
    have he : k-5600+5600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5800
  · have h := check_5700 ⟨k-5700, by omega⟩
    have he : k-5700+5700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 5900
  · have h := check_5800 ⟨k-5800, by omega⟩
    have he : k-5800+5800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6000
  · have h := check_5900 ⟨k-5900, by omega⟩
    have he : k-5900+5900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6100
  · have h := check_6000 ⟨k-6000, by omega⟩
    have he : k-6000+6000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6200
  · have h := check_6100 ⟨k-6100, by omega⟩
    have he : k-6100+6100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6300
  · have h := check_6200 ⟨k-6200, by omega⟩
    have he : k-6200+6200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6400
  · have h := check_6300 ⟨k-6300, by omega⟩
    have he : k-6300+6300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6500
  · have h := check_6400 ⟨k-6400, by omega⟩
    have he : k-6400+6400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6600
  · have h := check_6500 ⟨k-6500, by omega⟩
    have he : k-6500+6500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6700
  · have h := check_6600 ⟨k-6600, by omega⟩
    have he : k-6600+6600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6800
  · have h := check_6700 ⟨k-6700, by omega⟩
    have he : k-6700+6700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 6900
  · have h := check_6800 ⟨k-6800, by omega⟩
    have he : k-6800+6800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7000
  · have h := check_6900 ⟨k-6900, by omega⟩
    have he : k-6900+6900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7100
  · have h := check_7000 ⟨k-7000, by omega⟩
    have he : k-7000+7000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7200
  · have h := check_7100 ⟨k-7100, by omega⟩
    have he : k-7100+7100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7300
  · have h := check_7200 ⟨k-7200, by omega⟩
    have he : k-7200+7200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7400
  · have h := check_7300 ⟨k-7300, by omega⟩
    have he : k-7300+7300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7500
  · have h := check_7400 ⟨k-7400, by omega⟩
    have he : k-7400+7400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7600
  · have h := check_7500 ⟨k-7500, by omega⟩
    have he : k-7500+7500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7700
  · have h := check_7600 ⟨k-7600, by omega⟩
    have he : k-7600+7600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7800
  · have h := check_7700 ⟨k-7700, by omega⟩
    have he : k-7700+7700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 7900
  · have h := check_7800 ⟨k-7800, by omega⟩
    have he : k-7800+7800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8000
  · have h := check_7900 ⟨k-7900, by omega⟩
    have he : k-7900+7900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8100
  · have h := check_8000 ⟨k-8000, by omega⟩
    have he : k-8000+8000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8200
  · have h := check_8100 ⟨k-8100, by omega⟩
    have he : k-8100+8100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8300
  · have h := check_8200 ⟨k-8200, by omega⟩
    have he : k-8200+8200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8400
  · have h := check_8300 ⟨k-8300, by omega⟩
    have he : k-8300+8300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8500
  · have h := check_8400 ⟨k-8400, by omega⟩
    have he : k-8400+8400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8600
  · have h := check_8500 ⟨k-8500, by omega⟩
    have he : k-8500+8500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8700
  · have h := check_8600 ⟨k-8600, by omega⟩
    have he : k-8600+8600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8800
  · have h := check_8700 ⟨k-8700, by omega⟩
    have he : k-8700+8700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 8900
  · have h := check_8800 ⟨k-8800, by omega⟩
    have he : k-8800+8800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9000
  · have h := check_8900 ⟨k-8900, by omega⟩
    have he : k-8900+8900 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9100
  · have h := check_9000 ⟨k-9000, by omega⟩
    have he : k-9000+9000 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9200
  · have h := check_9100 ⟨k-9100, by omega⟩
    have he : k-9100+9100 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9300
  · have h := check_9200 ⟨k-9200, by omega⟩
    have he : k-9200+9200 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9400
  · have h := check_9300 ⟨k-9300, by omega⟩
    have he : k-9300+9300 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9500
  · have h := check_9400 ⟨k-9400, by omega⟩
    have he : k-9400+9400 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9600
  · have h := check_9500 ⟨k-9500, by omega⟩
    have he : k-9500+9500 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9700
  · have h := check_9600 ⟨k-9600, by omega⟩
    have he : k-9600+9600 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9800
  · have h := check_9700 ⟨k-9700, by omega⟩
    have he : k-9700+9700 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 9900
  · have h := check_9800 ⟨k-9800, by omega⟩
    have he : k-9800+9800 = k := by omega
    simpa only [he] using h
  by_cases hb : k < 10000
  · have h := check_9900 ⟨k-9900, by omega⟩
    have he : k-9900+9900 = k := by omega
    simpa only [he] using h
  omega

end OMA.A070931Work
