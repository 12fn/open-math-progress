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


lemma nth_le_enumerator (n : ℕ) : Nat.nth P n ≤ enumerator n := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo enumerator
  · intro m _
    exact enumerator_mem m
  · exact enumerator_strictMono.strictMonoOn _

lemma first_eleven_of_prefix
    (h : ∀ k < 531442, P k ↔ InitialKnown k) :
    ∀ n ≤ 10, a (n+1) = enumerator n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    change Nat.nth P n = enumerator n
    have hu := nth_le_enumerator n
    have hm := Nat.nth_mem_of_infinite P_infinite n
    have hub : Nat.nth P n < 531442 := by
      have he : enumerator n ≤ 531441 := calc
        enumerator n ≤ enumerator 10 := enumerator_strictMono.monotone hn
        _ = 531441 := by norm_num [enumerator]
      omega
    have hk := (h _ hub).mp hm
    unfold InitialKnown at hk
    cases n with
    | zero =>
      norm_num [enumerator] at hu ⊢
      have hp := hm.1
      omega
    | succ m =>
      have hp : Nat.nth P m = enumerator m := by
        simpa only [a, Nat.add_sub_cancel] using ih m (by omega) (by omega)
      have hs := Nat.nth_strictMono P_infinite (Nat.lt_succ_self m)
      rw [hp] at hs
      have hm9 : m ≤ 9 := by omega
      interval_cases m <;> norm_num [enumerator] at hu hs hk ⊢ <;> omega

lemma reduced_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n+m)) := by
  have hnm : (n : ZMod (n+m))+(m : ZMod (n+m))=0 := by
    rw [← Nat.cast_add, ZMod.natCast_self]
  have hez : (p : ZMod (n+m))^2+(n : ZMod (n+m))^2 = 0 := by
    have hh : (p : ZMod (n+m))^2+(n : ZMod (n+m))^2 =
        (g : ZMod (n+m))*((n : ZMod (n+m))^3+(m : ZMod (n+m))^3) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
        congrArg (fun x : ℕ => (x : ZMod (n+m))) he
    linear_combination hh + (g : ZMod (n+m)) *
      ((n : ZMod (n+m))^2-(n : ZMod (n+m))*m+(m : ZMod (n+m))^2) * hnm
  have hunit : IsUnit (n : ZMod (n+m)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (by simpa using hc)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(p : ZMod (n+m)) * ↑(u⁻¹), ?_⟩
  have hi : (n : ZMod (n+m)) * ↑(u⁻¹) = 1 := by rw [← hu]; simp
  linear_combination -(↑(u⁻¹) : ZMod (n+m))^2 * hez +
    ((n : ZMod (n+m))*↑(u⁻¹)+1)*hi

lemma reduced_sum_two_squares (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : ∃ x y : ℕ, n+m=x^2+y^2 :=
  Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (reduced_sum_square_neg_one g n m p hc he)

lemma reduced_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n+m).primeFactors) : q%4 ≠ 3 :=
  Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq
    (reduced_sum_square_neg_one g n m p hc he)

lemma reduced_cubic_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n^3+m^3)) := by
  have hez : (p : ZMod (n^3+m^3))^2+(n : ZMod (n^3+m^3))^2 = 0 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod (n^3+m^3))) he
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, Nat.cast_add,
      Nat.cast_pow, Nat.cast_pow] at hh
    exact hh
  have hcop : n.Coprime (n^3+m^3) := by
    rw [Nat.coprime_add_iff_right (dvd_pow_self n (by decide : 3 ≠ 0))]
    exact hc.pow_right 3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  refine ⟨(p : ZMod (n^3+m^3)) * ↑(u⁻¹), ?_⟩
  have hi : (n : ZMod (n^3+m^3)) * ↑(u⁻¹) = 1 := by rw [← hu]; simp
  linear_combination -(↑(u⁻¹) : ZMod (n^3+m^3))^2 * hez +
    ((n : ZMod (n^3+m^3))*↑(u⁻¹)+1)*hi

lemma reduced_cubic_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n^3+m^3).primeFactors) : q%4 ≠ 3 :=
  Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq
    (reduced_cubic_sum_square_neg_one g n m p hc he)

lemma quintic_solution_four_dvd (n p : ℕ) (he : p^2=n^5+n^3+1) : 4 ∣ n := by
  have hn : n%2=0 := by
    have hm := congrArg (fun x : ℕ => x%8) he
    have hn8 : n%8 < 8 := Nat.mod_lt _ (by decide)
    have hp8 : p%8 < 8 := Nat.mod_lt _ (by decide)
    have hn2 : n%8%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)
    interval_cases hnval : n%8 <;> interval_cases hpval : p%8 <;>
      norm_num [Nat.add_mod, Nat.pow_mod, hnval, hpval] at hm <;> omega
  have hred : p^2+n^2=(n^2+1)*(n^3+1^3) := by rw [he]; ring
  obtain ⟨x,y,hxy⟩ := reduced_sum_two_squares (n^2+1) n 1 p (by simp) hred
  have hm := congrArg (fun x : ℕ => x%4) hxy
  have hx : x%4 < 4 := Nat.mod_lt _ (by decide)
  have hy : y%4 < 4 := Nat.mod_lt _ (by decide)
  have hn4 : n%4 < 4 := Nat.mod_lt _ (by decide)
  have hn2 : n%4%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hnval : n%4 <;> interval_cases hxval : x%4 <;>
    interval_cases hyval : y%4 <;>
    norm_num [Nat.add_mod, Nat.pow_mod, hnval, hxval, hyval] at hm <;> omega

lemma cube_double_previous (c : ℕ) (hc : 5 ≤ c) : c^3 ≤ 2*(c-1)^3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [show 5+u-1=4+u by omega]
  nlinarith [Nat.zero_le (u^3)]

lemma large_square_polynomial (t : ℕ) (ht : 1000 ≤ t) : 864*(t^2+1)^4 < t^9 := by
  have h : 0 < (t : ℤ)^9-864*((t : ℤ)^2+1)^4 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    push_cast
    ring_nf
    positivity
  exact_mod_cast (by linarith : 864*((t : ℤ)^2+1)^4 < (t : ℤ)^9)

set_option maxHeartbeats 1000000 in
lemma not_mem_square_succ_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2+1) := by
  intro hp
  let k := t^2+1
  let c := cubeRoot k
  let s := squareRoot k
  have hk : 0 < k := by dsimp [k]; positivity
  have hc := cubeRoot_spec k hk
  have hs := squareRoot_spec k hk
  change (c-1)^3 < k^2 ∧ k^2 ≤ c^3 at hc
  change (s-1)^2 < k^3 ∧ k^3 ≤ s^2 at hs
  have he := root_equation k hp
  change s^2+k^2=c^3+k^3 at he
  have hc5 : 5 ≤ c := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show c ≤ 4 by omega) 3
    dsimp [k] at hc
    nlinarith [sq_nonneg (t : ℤ)]
  have hcub : c^3 < 2*k^2 := lt_of_le_of_lt (cube_double_previous c hc5) (by omega)
  have hcub2 : c^6 < 4*k^4 := by nlinarith [sq_nonneg (2*(k : ℤ)^2-(c : ℤ)^3)]
  have hbig := large_square_polynomial t ht
  have hsmall : 6*c^2 < t^3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show t^3 ≤ 6*c^2 by omega) 3
    dsimp [k] at hcub2
    nlinarith
  have hB : (2*t^3+3*t)^2 < 4*k^3 := by dsimp [k]; nlinarith
  have hsB : 2*t^3+3*t+1 ≤ 2*s := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show 2*s ≤ 2*t^3+3*t by omega) 2
    nlinarith [hs.2]
  have hsB2 := Nat.pow_le_pow_left hsB 2
  have htaux : 3*t^2 ≤ 2*t^3 := by
    have hh := Nat.mul_le_mul_right (t^2) (show 3 ≤ 2*t by omega)
    nlinarith
  have hg : t^3 ≤ 2*(s^2-k^3) := by
    have hh : s^2-k^3+k^3=s^2 := Nat.sub_add_cancel hs.2
    dsimp [k] at hsB2 hh ⊢
    nlinarith
  have hgap : c^3-k^2 < 3*c^2 := by
    have hh : c-1+1=c := by omega
    have hd := Nat.sub_add_cancel hc.2
    have hl := hc.1
    rw [← hh] at hl hd ⊢
    simp only [Nat.add_sub_cancel] at hl hd ⊢
    nlinarith only [hl, hd, Nat.zero_le (c-1)]
  have hsame : s^2-k^3=c^3-k^2 := by omega
  rw [hsame] at hg
  omega



set_option maxHeartbeats 0
set_option maxRecDepth 10000

private lemma square_succ_small_0 : ∀ i : Fin 100, 0 < 0+i.val → ¬testP ((0+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_1 : ∀ i : Fin 100, 0 < 100+i.val → ¬testP ((100+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_2 : ∀ i : Fin 100, 0 < 200+i.val → ¬testP ((200+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_3 : ∀ i : Fin 100, 0 < 300+i.val → ¬testP ((300+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_4 : ∀ i : Fin 100, 0 < 400+i.val → ¬testP ((400+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_5 : ∀ i : Fin 100, 0 < 500+i.val → ¬testP ((500+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_6 : ∀ i : Fin 100, 0 < 600+i.val → ¬testP ((600+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_7 : ∀ i : Fin 100, 0 < 700+i.val → ¬testP ((700+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_8 : ∀ i : Fin 100, 0 < 800+i.val → ¬testP ((800+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_9 : ∀ i : Fin 100, 0 < 900+i.val → ¬testP ((900+i.val)^2+1) := by
  decide +kernel

lemma not_mem_square_succ (t : ℕ) (ht : 0 < t) : ¬P (t^2+1) := by
  by_cases hlarge : 1000 ≤ t
  · exact not_mem_square_succ_large t hlarge
  rw [P_iff_testP]
  by_cases h0 : t < 100
  · have h := square_succ_small_0 ⟨t-0, by omega⟩
    have he : 0+(t-0)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h1 : t < 200
  · have h := square_succ_small_1 ⟨t-100, by omega⟩
    have he : 100+(t-100)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h2 : t < 300
  · have h := square_succ_small_2 ⟨t-200, by omega⟩
    have he : 200+(t-200)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h3 : t < 400
  · have h := square_succ_small_3 ⟨t-300, by omega⟩
    have he : 300+(t-300)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h4 : t < 500
  · have h := square_succ_small_4 ⟨t-400, by omega⟩
    have he : 400+(t-400)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h5 : t < 600
  · have h := square_succ_small_5 ⟨t-500, by omega⟩
    have he : 500+(t-500)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h6 : t < 700
  · have h := square_succ_small_6 ⟨t-600, by omega⟩
    have he : 600+(t-600)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h7 : t < 800
  · have h := square_succ_small_7 ⟨t-700, by omega⟩
    have he : 700+(t-700)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h8 : t < 900
  · have h := square_succ_small_8 ⟨t-800, by omega⟩
    have he : 800+(t-800)=t := by omega
    simp only [he] at h
    exact h ht
  have h := square_succ_small_9 ⟨t-900, by omega⟩
  have he : 900+(t-900)=t := by omega
  simp only [he] at h
  exact h ht


lemma square_pred_gap (t s : ℤ) (ht : 1000 ≤ t) (hs0 : 0 ≤ s)
    (hs : (t^2-1)^3 ≤ s^2) : t^3 ≤ 2*(s^2-(t^2-1)^3) := by
  let B := 2*t^3-3*t
  have ht0 : 0 ≤ t := by omega
  have ht2 : 0 ≤ t-2 := by omega
  have hb0 : 0 ≤ B := by
    have hh : 0 ≤ t*(t-2)*(t+2) := by positivity
    dsimp [B]
    nlinarith only [hh, ht]
  have hb : B^2 < 4*(t^2-1)^3 := by
    dsimp [B]
    nlinarith [sq_nonneg (t-2)]
  have hbs : B < 2*s := by
    by_contra h
    have hp := pow_le_pow_left₀ (show 0 ≤ 2*s by omega) (show 2*s ≤ B by omega) 2
    nlinarith only [hp, hb, hs]
  have hp := pow_le_pow_left₀ (show 0 ≤ B+1 by omega) (show B+1 ≤ 2*s by omega) 2
  have hpoly : 0 ≤ 2*t^3-3*t^2-6*t+5 := by
    have ht3 : 0 ≤ t-3 := by omega
    rw [show 2*t^3-3*t^2-6*t+5=2*(t-3)^3+15*(t-3)^2+30*(t-3)+14 by ring]
    positivity
  dsimp [B] at hp
  nlinarith only [hp, hpoly]

lemma not_mem_square_pred_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2-1) := by
  intro hp
  let k := t^2-1
  let c := cubeRoot k
  let s := squareRoot k
  have ht2 : 1 ≤ t^2 := by nlinarith
  have hkdef : k+1=t^2 := Nat.sub_add_cancel ht2
  have hk : 0 < k := by nlinarith
  have hc := cubeRoot_spec k hk
  have hs := squareRoot_spec k hk
  change (c-1)^3 < k^2 ∧ k^2 ≤ c^3 at hc
  change (s-1)^2 < k^3 ∧ k^3 ≤ s^2 at hs
  have he := root_equation k hp
  change s^2+k^2=c^3+k^3 at he
  have hc5 : 5 ≤ c := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show c ≤ 4 by omega) 3
    nlinarith
  have hcub : c^3 < 2*k^2 := lt_of_le_of_lt (cube_double_previous c hc5) (by omega)
  have hcub2 : c^6 < 4*k^4 := by nlinarith [sq_nonneg (2*(k : ℤ)^2-(c : ℤ)^3)]
  have hkpow : k^4 ≤ t^8 := by
    have hh := Nat.pow_le_pow_left (show k ≤ t^2 by omega) 4
    convert hh using 1 <;> ring
  have hbig : 864*t^8 < t^9 := by
    have hh := Nat.mul_lt_mul_of_pos_right (show 864 < t by omega) (pow_pos (show 0<t by omega) 8)
    nlinarith only [hh]
  have hsmall : 6*c^2 < t^3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show t^3 ≤ 6*c^2 by omega) 3
    nlinarith only [hh, hcub2, hkpow, hbig]
  have hgap : c^3-k^2 < 3*c^2 := by
    have hh : c-1+1=c := by omega
    have hd := Nat.sub_add_cancel hc.2
    have hl := hc.1
    rw [← hh] at hl hd ⊢
    simp only [Nat.add_sub_cancel] at hl hd ⊢
    nlinarith only [hl, hd, Nat.zero_le (c-1)]
  have hkZ : (k : ℤ)=(t : ℤ)^2-1 := by
    dsimp [k]
    rw [Nat.cast_sub ht2]
    push_cast
    rfl
  have hsZ : ((t : ℤ)^2-1)^3 ≤ (s : ℤ)^2 := by
    rw [← hkZ]
    exact_mod_cast hs.2
  have hg := square_pred_gap t s (by exact_mod_cast ht) (by positivity) hsZ
  rw [← hkZ] at hg
  have hgapZ : (c : ℤ)^3-(k : ℤ)^2 < 3*(c : ℤ)^2 := by
    have hz : ((c^3-k^2 : ℕ) : ℤ) < (3 : ℤ)*(c : ℤ)^2 := by exact_mod_cast hgap
    rw [Nat.cast_sub hc.2] at hz
    simpa only [Nat.cast_pow] using hz
  have hsmallZ : 6*(c : ℤ)^2 < (t : ℤ)^3 := by exact_mod_cast hsmall
  have heZ : (s : ℤ)^2+(k : ℤ)^2=(c : ℤ)^3+(k : ℤ)^3 := by exact_mod_cast he
  nlinarith only [hg, hgapZ, hsmallZ, heZ]



private lemma square_pred_small_0 : ∀ i : Fin 100, testP ((0+i.val)^2-1) ↔ 0+i.val=11 := by
  decide +kernel

private lemma square_pred_small_1 : ∀ i : Fin 100, testP ((100+i.val)^2-1) ↔ 100+i.val=11 := by
  decide +kernel

private lemma square_pred_small_2 : ∀ i : Fin 100, testP ((200+i.val)^2-1) ↔ 200+i.val=11 := by
  decide +kernel

private lemma square_pred_small_3 : ∀ i : Fin 100, testP ((300+i.val)^2-1) ↔ 300+i.val=11 := by
  decide +kernel

private lemma square_pred_small_4 : ∀ i : Fin 100, testP ((400+i.val)^2-1) ↔ 400+i.val=11 := by
  decide +kernel

private lemma square_pred_small_5 : ∀ i : Fin 100, testP ((500+i.val)^2-1) ↔ 500+i.val=11 := by
  decide +kernel

private lemma square_pred_small_6 : ∀ i : Fin 100, testP ((600+i.val)^2-1) ↔ 600+i.val=11 := by
  decide +kernel

private lemma square_pred_small_7 : ∀ i : Fin 100, testP ((700+i.val)^2-1) ↔ 700+i.val=11 := by
  decide +kernel

private lemma square_pred_small_8 : ∀ i : Fin 100, testP ((800+i.val)^2-1) ↔ 800+i.val=11 := by
  decide +kernel

private lemma square_pred_small_9 : ∀ i : Fin 100, testP ((900+i.val)^2-1) ↔ 900+i.val=11 := by
  decide +kernel

lemma mem_square_pred_iff (t : ℕ) : P (t^2-1) ↔ t=11 := by
  by_cases hlarge : 1000 ≤ t
  · have hn := not_mem_square_pred_large t hlarge
    simp only [hn, false_iff]
    omega
  rw [P_iff_testP]
  by_cases h0 : t < 100
  · have h := square_pred_small_0 ⟨t-0, by omega⟩
    have he : 0+(t-0)=t := by omega
    simpa only [he] using h
  by_cases h1 : t < 200
  · have h := square_pred_small_1 ⟨t-100, by omega⟩
    have he : 100+(t-100)=t := by omega
    simpa only [he] using h
  by_cases h2 : t < 300
  · have h := square_pred_small_2 ⟨t-200, by omega⟩
    have he : 200+(t-200)=t := by omega
    simpa only [he] using h
  by_cases h3 : t < 400
  · have h := square_pred_small_3 ⟨t-300, by omega⟩
    have he : 300+(t-300)=t := by omega
    simpa only [he] using h
  by_cases h4 : t < 500
  · have h := square_pred_small_4 ⟨t-400, by omega⟩
    have he : 400+(t-400)=t := by omega
    simpa only [he] using h
  by_cases h5 : t < 600
  · have h := square_pred_small_5 ⟨t-500, by omega⟩
    have he : 500+(t-500)=t := by omega
    simpa only [he] using h
  by_cases h6 : t < 700
  · have h := square_pred_small_6 ⟨t-600, by omega⟩
    have he : 600+(t-600)=t := by omega
    simpa only [he] using h
  by_cases h7 : t < 800
  · have h := square_pred_small_7 ⟨t-700, by omega⟩
    have he : 700+(t-700)=t := by omega
    simpa only [he] using h
  by_cases h8 : t < 900
  · have h := square_pred_small_8 ⟨t-800, by omega⟩
    have he : 800+(t-800)=t := by omega
    simpa only [he] using h
  have h := square_pred_small_9 ⟨t-900, by omega⟩
  have he : 900+(t-900)=t := by omega
  simpa only [he] using h

end OMA.A070931Work
#print axioms OMA.A070931Work.mem_square_pred_iff
#print axioms OMA.A070931Work.not_mem_square_succ
