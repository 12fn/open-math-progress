import Mathlib

namespace FourBitCubes

/-- The target after unfolding `a272342`. -/
def Classification : Prop :=
  ∀ N : ℕ,
    (∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
      N ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) →
    ∃ n : ℕ, N ^ 3 = 27 * 8 ^ n

/-- The cubic case of the conjecture following equation (1.3) in
Bennett--Bugeaud--Mignotte, Perfect powers with few binary digits and related
Diophantine problems, II, Math. Proc. Cambridge Philos. Soc. 153 (2012), 525--540.
https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf -/
def BBMCubicConjecture : Prop :=
  ∀ y a b c : ℕ, 0 < c → c < b → b < a →
    y ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 1 →
    y = 3 ∧ a = 4 ∧ b = 3 ∧ c = 1

lemma odd_scaled_cube (y n : ℕ) (ho : Odd (y ^ 3))
    (he : y ^ 3 = 27 * 8 ^ n) : y = 3 := by
  have hm : y ^ 3 % 2 = 1 := Nat.odd_iff.mp ho
  cases n with
  | zero =>
      norm_num at he
      exact (pow_left_injective (by decide : (3 : ℕ) ≠ 0)) he
  | succ n =>
      have h := congrArg (fun z : ℕ => z % 2) he
      rw [hm] at h
      simp [pow_succ, Nat.mul_mod] at h

lemma exponents_of_twenty_seven (a b c : ℕ)
    (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (he : (27 : ℕ) = 2 ^ a + 2 ^ b + 2 ^ c + 1) :
    a = 4 ∧ b = 3 ∧ c = 1 := by
  have ha : a ≤ 4 := by
    by_contra hh
    have hp : (32 : ℕ) ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 5 ≤ a)
    nlinarith [Nat.zero_le (2 ^ b), Nat.zero_le (2 ^ c)]
  have hb : b ≤ 3 := by omega
  have hc' : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

lemma classification_implies_BBM : Classification → BBMCubicConjecture := by
  intro h y a b c hc hcb hba he
  have hnorm : y ^ 3 = 2 ^ 0 + 2 ^ c + 2 ^ b + 2 ^ a := by
    simpa only [pow_zero] using he.trans (by omega)
  obtain ⟨n, hn⟩ := h y ⟨0, c, b, a, hc, hcb, hba, hnorm⟩
  have ho : Odd (y ^ 3) := by
    rw [hnorm]
    norm_num only [pow_zero]
    exact ((odd_one.add_even ((even_two : Even (2 : ℕ)).pow_of_ne_zero
      (by omega : c ≠ 0))).add_even (even_two.pow_of_ne_zero
      (by omega : b ≠ 0))).add_even (even_two.pow_of_ne_zero (by omega : a ≠ 0))
  have hy := odd_scaled_cube y n ho hn
  refine ⟨hy, exponents_of_twenty_seven a b c hc hcb hba ?_⟩
  simpa [hy] using he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a272342.R1.lean#L64-L118 (via LTS Wiki)
lemma normalize (N a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : N ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) :
    ∃ k y b' c' d' : ℕ,
      Odd y ∧ 0 < b' ∧ b' < c' ∧ c' < d' ∧
      y ^ 3 = 1 + 2 ^ b' + 2 ^ c' + 2 ^ d' ∧ N ^ 3 = y ^ 3 * 8 ^ k := by
  have hN0 : N ≠ 0 := by
    have hpos : 0 < N ^ 3 := by rw [heq]; positivity
    intro h
    simp [h] at hpos
  obtain ⟨k, y, hy, hN⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hy0 : y ≠ 0 := by
    intro h
    exact hy.not_two_dvd_nat (by simp [h])
  let R := 1 + 2 ^ (b - a) + 2 ^ (c - a) + 2 ^ (d - a)
  have hRodd : Odd R := by
    exact ((odd_one.add_even (even_two.pow_of_ne_zero (by omega : b - a ≠ 0))).add_even
      (even_two.pow_of_ne_zero (by omega : c - a ≠ 0))).add_even
      (even_two.pow_of_ne_zero (by omega : d - a ≠ 0))
  have hba : (2 : ℕ) ^ b = 2 ^ a * 2 ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hca : (2 : ℕ) ^ c = 2 ^ a * 2 ^ (c - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hda : (2 : ℕ) ^ d = 2 ^ a * 2 ^ (d - a) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : N ^ 3 = 2 ^ a * R := by
    rw [heq, hba, hca, hda]
    dsimp [R]
    ring
  have hk : padicValNat 2 N = k := by
    rw [hN, padicValNat.mul (by positivity) hy0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hy.not_two_dvd_nat, Nat.add_zero]
  have hva := congrArg (padicValNat 2) hfactor
  rw [padicValNat.pow, hk, padicValNat.mul (by positivity) (by dsimp [R]; positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hRodd.not_two_dvd_nat,
    Nat.add_zero] at hva
  have hnorm : y ^ 3 = R := by
    apply mul_left_cancel₀ (by positivity : (2 : ℕ) ^ a ≠ 0)
    calc
      2 ^ a * y ^ 3 = N ^ 3 := by
        rw [hN, mul_pow, ← pow_mul]
        congr 2
        omega
      _ = 2 ^ a * R := hfactor
  have hscale : N ^ 3 = y ^ 3 * 8 ^ k := by
    have hpow : ((2 : ℕ) ^ k) ^ 3 = 8 ^ k := by
      rw [← pow_mul, mul_comm k 3, pow_mul]
      norm_num
    rw [hN, mul_pow, hpow, mul_comm]
  exact ⟨k, y, b - a, c - a, d - a, hy, by omega, by omega, by omega, hnorm, hscale⟩

lemma BBM_implies_classification : BBMCubicConjecture → Classification := by
  intro h N hN
  obtain ⟨a, b, c, d, hab, hbc, hcd, he⟩ := hN
  obtain ⟨k, y, b', c', d', _, hb', hbc', hcd', he', hscale⟩ :=
    normalize N a b c d hab hbc hcd he
  have hrev : y ^ 3 = 2 ^ d' + 2 ^ c' + 2 ^ b' + 1 := by omega
  have hy := (h y d' c' b' hb' hbc' hcd' hrev).1
  exact ⟨k, by simpa [hy] using hscale⟩

lemma classification_iff_BBM : Classification ↔ BBMCubicConjecture :=
  ⟨classification_implies_BBM, BBM_implies_classification⟩

end FourBitCubes

#print axioms FourBitCubes.classification_implies_BBM
#print axioms FourBitCubes.classification_iff_BBM
