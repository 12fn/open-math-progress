import Degree

namespace External
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Count the actual fiber cardinalities times their local lengths.
The one-infinity term includes both orientations. -/
theorem boundary_total (J : Finset ι) (p q l h : ι → ℚ) (Q L d : ℚ) (hL : L ≠ 0)
    (hq : ∀ i ∈ J, q i ≠ 0) :
    let s := fun i => p i / q i - 1
    (∑ i ∈ J, ∑ j ∈ J.erase i, (Q/q i)*(Q/q j)*((p i-q i)*(p j-q j))) +
      (∑ i ∈ J, (Q/L)*(Q/q i)*
        (2*(d*L + (L/q i)*(p i-q i))*(p i-q i) +
         ((d-h i)+(d-l i))*L*p i)) +
      (Q/L)^2 * (d*L)^2 =
    Q^2 * (((∑ i ∈ J, s i)^2 - ∑ i ∈ J, (s i)^2) +
      (2*d*(∑ i ∈ J, s i) + 2*(∑ i ∈ J, (s i)^2) +
       2*d*(∑ i ∈ J, p i/q i) - ∑ i ∈ J, p i/q i*(l i+h i)) + d^2) := by
  intro s
  rw [← Mixed.off_diagonal J s, mul_add (Q^2), mul_add (Q^2)]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      dsimp [s]
      have hi' := hq i hi
      have hj' := hq j (mem_erase.mp hj).2
      field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [s]
      have hi' := hq i hi
      field_simp
      ring
  · field_simp

omit [DecidableEq ι] in
theorem bundle_degrees (J : Finset ι) (p q : ι → ℚ) (Q L d : ℚ) (hL : L ≠ 0)
    (hq : ∀ i ∈ J, q i ≠ 0) :
    (Q/L*(d*L) + ∑ i ∈ J, Q/q i*(p i-q i)) = Q*(d + ∑ i ∈ J, (p i/q i-1)) ∧
    (Q/L*(d*L) + ∑ i ∈ J, Q/q i*p i) = Q*(d + ∑ i ∈ J, p i/q i) := by
  have id : Q/L*(d*L) = Q*d := by field_simp
  rw [id, mul_add Q, mul_add Q d (∑ i ∈ J, p i/q i), Finset.mul_sum, Finset.mul_sum]
  constructor
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by
      have := hq i hi
      field_simp
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- From the geometric partition of the intersection to the downstairs formula. -/
theorem length_formula (J : Finset ι) (p q l h : ι → ℚ) (Q L d N : ℚ)
    (hQ : Q ≠ 0) (hL : L ≠ 0) (hq : ∀ i ∈ J, q i ≠ 0)
    (partition :
      (Q/L*(d*L) + ∑ i ∈ J, Q/q i*(p i-q i))^2 +
      (Q/L*(d*L) + ∑ i ∈ J, Q/q i*p i)^2 =
      Q*N + ((∑ i ∈ J, ∑ j ∈ J.erase i, (Q/q i)*(Q/q j)*((p i-q i)*(p j-q j))) +
        (∑ i ∈ J, (Q/L)*(Q/q i)*
          (2*(d*L + (L/q i)*(p i-q i))*(p i-q i) +
           ((d-h i)+(d-l i))*L*p i)) + (Q/L)^2 * (d*L)^2)) :
    N = Q*(d^2 + (∑ i ∈ J, p i/q i)^2 - (∑ i ∈ J, (p i/q i-1)^2) +
      ∑ i ∈ J, p i/q i*(l i+h i)) := by
  obtain ⟨hD,hH⟩ := bundle_degrees J p q Q L d hL hq
  rw [hD, hH, boundary_total J p q l h Q L d hL hq] at partition
  apply mul_left_cancel₀ hQ
  linear_combination -partition

theorem path_count (J : Finset ι) (p q l h : ι → ℚ) (Q d : ℚ)
    (hq : ∀ i ∈ J, q i ≠ 0) :
    Q*d^2 + (∑ i ∈ J, (2*p i-q i)*(Q/q i)) +
      (∑ i ∈ J, ∑ j ∈ J.erase i, (p i*p j)*(Q/(q i*q j))) +
      (∑ i ∈ J, (l i+h i)*p i*(Q/q i)) =
    Q*(d^2 + (∑ i ∈ J, p i/q i)^2 - (∑ i ∈ J, (p i/q i-1)^2) +
      ∑ i ∈ J, p i/q i*(l i+h i)) := by
  have H : (∑ i ∈ J, (l i+h i)*p i*(Q/q i)) =
      Q*(∑ i ∈ J, p i/q i*(l i+h i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [H]
  linear_combination Mixed.path_count J p q Q hq

#print axioms boundary_total
#print axioms bundle_degrees
#print axioms length_formula
#print axioms path_count
end External
