import Conjectures
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic

namespace AndrewsUncu
open PowerSeries Finset

noncomputable section

/-- Products of (1-X^s) and (1+X^s), up to part size t. -/
def minus : ℕ → ℤ⟦X⟧
  | 0 => 1
  | t+1 => minus t * (1-X^(t+1))

def plus : ℕ → ℤ⟦X⟧
  | 0 => 1
  | t+1 => plus t * (1+X^(t+1))

lemma plus_const (t : ℕ) : constantCoeff (plus t) = 1 := by
  induction t with
  | zero => simp [plus]
  | succ t ih => simp [plus, ih]

/-- After factoring out q^(j/12), P_j equals
    E(q)^32 times the (2j-32)-th power of the distinct-part product. -/
def unitPart (j t : ℕ) : ℤ⟦X⟧ :=
  ((minus t)^32 * (invOfUnit (plus t) 1)^32) * (plus t)^(2*j)

def P (j n : ℕ) : ℤ :=
  if j ≤ n ∧ n % 12 = j % 12 then
    let t := (n-j)/12
    coeff t (unitPart j t)
  else 0

lemma diagonal (j : ℕ) : P j j = 1 := by
  simp [P, unitPart, minus, plus, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_invOfUnit]

lemma square_lift {R : Type} [CommRing R] (x y : R) (n : ℕ) :
    ∃ z : R, (x+2*y)^(2^n) = x^(2^n) + 2^(n+1)*z := by
  induction n with
  | zero => exact ⟨y, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    use x^(2^n)*z + 2^n*z^2
    rw [pow_succ (2 : ℕ) n, pow_mul, pow_mul, hz]
    ring

abbrev R64 := ZMod 64
def red := PowerSeries.map (Int.castRingHom R64)

lemma red_coeff (t : ℕ) (f : ℤ⟦X⟧) : coeff t (red f) = ((coeff t f : ℤ) : R64) :=
  coeff_map _ _ _

lemma same_power (x : R64⟦X⟧) : (1-x)^32 = (1+x)^32 := by
  obtain ⟨z, h⟩ := square_lift (1+x) (-x) 5
  have zero : (2:R64⟦X⟧)^(5+1) = 0 := by
    have e : (2:R64)^(5+1) = 0 := by decide +kernel
    simpa [map_ofNat] using congrArg (PowerSeries.C (R := R64)) e
  rw [zero, zero_mul, add_zero, show 1+x+2*(-x) = 1-x by ring] at h
  exact h

lemma red_power (t : ℕ) : red (minus t)^32 = red (plus t)^32 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [minus, plus, map_mul, map_mul, mul_pow, mul_pow, ih,
        map_sub, map_add, map_one, same_power]

lemma red_unit (j t : ℕ) : red (unitPart j t) = red (plus t)^(2*j) := by
  have inv : plus t * invOfUnit (plus t) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [plus_const])
  rw [unitPart, map_mul, map_mul, map_pow, red_power, map_pow, ← mul_pow, ← map_mul,
      inv, map_one, one_pow, one_mul, map_pow]

lemma product_eq (t : ℕ) :
    plus t ^ 2 = PowerSeries.map (Nat.castRingHom ℤ) (series t : ℕ⟦X⟧) := by
  induction t with
  | zero => simp [plus, series]
  | succ t ih =>
    rw [plus, mul_pow, ih, series, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
        map_mul, map_pow, map_add, map_one, map_pow, map_X]

theorem lift_congruence (s : ℕ) : (P 1 s : R64) = (a s : R64) := by
  by_cases h : s % 12 = 1
  · have pos : 1 ≤ s := by omega
    simp only [P, if_pos (show 1 ≤ s ∧ s % 12 = 1 % 12 from ⟨pos,h⟩),
               show (s-1)/12 = s/12 by omega, a, if_pos h]
    rw [← red_coeff, red_unit, show 2*1 = 2 by rfl, ← map_pow, product_eq, red_coeff,
        coeff_map, Polynomial.coeff_coe]
    simp [A]
  · simp [P, a, h]

/-- Integral Hecke coefficients of H = P₁ before reduction. -/
def D (m n : ℕ) : ℤ :=
  ∑ i ∈ range (m+n),
    if i+1 ∣ m ∧ i+1 ∣ n then ((i+1 : ℕ) : ℤ)^15 * P 1 (m*n/(i+1)^2) else 0

lemma reduce_D (m n : ℕ) : (D m n : R64) = (C m n : R64) := by
  rw [D, C, Int.cast_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold term
  split <;> simp only [Int.cast_zero, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, lift_congruence]

/-- The exact integer expansion in §3. We allow all 48 leading indices
    since the coefficients outside m mod 12 can be taken to be zero. -/
def EtaExpansion : Prop :=
  ∀ m : ℕ, relevant m → ∃ c : ℕ → ℤ, ∀ n : ℕ, 0 < n →
    D m n = ∑ i ∈ range 48, c (i+1) * P (i+1) n

theorem rowBound_of_expansion (hex : EtaExpansion) : RowBound := by
  intro m hm hb
  obtain ⟨c, hc⟩ := hex m hm
  have eq (n : ℕ) (hn : 0 < n) :
      (C m n : R64) = ∑ i ∈ range 48, (c (i+1) : R64) * (P (i+1) n : R64) := by
    rw [← reduce_D, hc _ hn, Int.cast_sum]
    simp only [Int.cast_mul]
  have vanish_c (i : ℕ) (hi : i < 48) : (c (i+1) : R64) = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have e := eq (i+1) (by omega)
      have zero : (C m (i+1) : R64) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (hb _ (by omega) hi))
      rw [zero, sum_eq_single_of_mem i (mem_range.mpr hi), diagonal, Int.cast_one, mul_one] at e
      · exact e.symm
      · intro j hj hne
        rcases lt_or_gt_of_ne hne with h | h
        · rw [ih j h (by omega), zero_mul]
        · rw [P, if_neg (by omega), Int.cast_zero, mul_zero]
  intro n hn
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [eq _ hn]
  apply sum_eq_zero
  intro i hi
  rw [vanish_c i (mem_range.mp hi), zero_mul]

#print axioms lift_congruence
#print axioms rowBound_of_expansion
end
end AndrewsUncu
