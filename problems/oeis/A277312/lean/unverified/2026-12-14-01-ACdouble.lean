import ACtail
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def largeSquares (X B : ℕ) := (abovePrimes X B).biUnion (fun q => divisiblePart X (q^2))

lemma largeSquares_mass (X : ℕ) {B : ℕ} (hb : 0 < B) :
    mass (largeSquares X B) ≤ mass (Icc 1 X) * (1 / (B:ℝ)) := by
  refine (mass_biUnion_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (abovePrimes_sum X hb) (mass_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have h := (abovePrimes_spec.mp hq).2.1
  have hq0 := h.pos
  have hq1 := h.one_lt
  have h1 : 0 < q-1 := by omega
  refine (divisiblePart_mass _ (pow_pos hq0 2)).trans ?_
  rw [←mul_div_assoc,mul_one,Nat.cast_pow,sq]
  exact div_le_div_of_nonneg_left (mass_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le q 1)) (by positivity))

def chainAt (X r : ℕ) :=
  (apPrimes X r).biUnion (fun s => divisiblePart X (r*s))
def largeChains (X B : ℕ) := (abovePrimes X B).biUnion (chainAt X)

lemma chainAt_mass (X : ℕ) {r : ℕ} (hr : 0 < r) :
    mass (chainAt X r) ≤ mass (Icc 1 X) / r * mass (apPrimes X r) := by
  refine (mass_biUnion_le _ _).trans ?_
  rw [show mass (apPrimes X r) = ∑ s ∈ apPrimes X r, 1 / (s:ℝ) from rfl,mul_sum]
  apply sum_le_sum
  intro s hs
  have hs0 := (Nat.mem_primesLE.mp (mem_filter.mp hs).1).2.pos
  refine (divisiblePart_mass _ (Nat.mul_pos hr hs0)).trans_eq ?_
  rw [Nat.cast_mul,←mul_div_assoc,mul_one,div_div]

lemma largeChains_mass {X B : ℕ} (hb : 0 < B) {A : ℝ} (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1 / (q:ℝ))) :
    mass (largeChains X B) ≤ mass (Icc 1 X) * A * (1 / (B:ℝ)) := by
  refine (mass_biUnion_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (abovePrimes_sum X hb) (mul_nonneg (mass_nonneg _) ha)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have hp := (abovePrimes_spec.mp hr).2.1
  have hu : mass (apPrimes X r) ≤ A / (r.totient:ℝ) :=
    h r hp.pos (Nat.coprime_one_right _)
  rw [Nat.totient_prime hp] at hu
  refine (chainAt_mass X hp.pos).trans ((mul_le_mul_of_nonneg_left hu
    (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_)
  simp only [div_eq_mul_inv,mul_inv]
  ring
#print axioms largeChains_mass

end OMA.A277312
