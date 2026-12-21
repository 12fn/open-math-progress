import Mathlib

namespace Mixed
open Finset

/-- E i j represents Euler characteristic after subtracting i and j fibers. -/
def koszul (E : ℕ → ℕ → ℤ) (h k l d : ℕ) : ℤ :=
  E 0 0 - E h k - E l d + E (h+l) (k+d)

theorem product_intersection (E : ℕ → ℕ → ℤ) (p q : ℤ)
    (hA : ∀ i j, E (i+1) j = E i j - (q - j))
    (hB : ∀ j, E 0 (j+1) = E 0 j - p) (h k l d : ℕ) :
    koszul E h k l d = ((h : ℤ)*d + (k : ℤ)*l) := by
  have edge (j : ℕ) : E 0 j = E 0 0 - p*j := by
    induction j with
    | zero => simp
    | succ j ih => rw [hB, ih, Nat.cast_succ]; ring
  have grid (i j : ℕ) : E i j = E 0 0 - p*j - (q - j)*i := by
    induction i with
    | zero => simp [edge j]
    | succ i ih => rw [hA, ih, Nat.cast_succ]; ring
  unfold koszul
  rw [grid h, grid l, grid (h+l)]
  push_cast
  ring

variable {ι : Type*} [DecidableEq ι]

theorem off_diagonal (J : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ J, ∑ j ∈ J.erase i, f i * f j) =
    (∑ i ∈ J, f i)^2 - ∑ i ∈ J, (f i)^2 := by
  rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.mul_sum, ← J.add_sum_erase f hi]
  ring

theorem boundary_total (J : Finset ι) (p q : ι → ℚ) (Q L : ℚ) (hL : L ≠ 0)
    (hq : ∀ i ∈ J, q i ≠ 0) :
    let s := fun i => p i / q i - 1
    (∑ i ∈ J, ∑ j ∈ J.erase i, (Q/q i)*(Q/q j)*((p i-q i)*(p j-q j))) +
      2 * (∑ i ∈ J, (Q/L)*(Q/q i)*((L*(p i/q i))*(p i-q i))) =
    Q^2 * (((∑ i ∈ J, s i)^2 - ∑ i ∈ J, (s i)^2) +
      2*((∑ i ∈ J, s i) + ∑ i ∈ J, (s i)^2)) := by
  intro s
  rw [← off_diagonal J s, mul_add (Q^2), mul_left_comm (Q^2) 2,
      ← Finset.sum_add_distrib]
  congr 1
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
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp [s]
    have hi' := hq i hi
    field_simp
    ring

omit [DecidableEq ι] in
/-- Degrees from the site fibers and from the infinity fiber. -/
theorem bundle_degrees (J : Finset ι) (p q : ι → ℚ) (Q L : ℚ) (hL : L ≠ 0)
    (hq : ∀ i ∈ J, q i ≠ 0) :
    (Q/L*L + ∑ i ∈ J, Q/q i*(p i-q i)) = Q*(1 + ∑ i ∈ J, (p i/q i-1)) ∧
    (∑ i ∈ J, Q/q i*p i) = Q*(∑ i ∈ J, p i/q i) := by
  constructor
  · rw [div_mul_cancel₀ Q hL, mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      have := hq i hi
      field_simp
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Input is the partition of the intersection into the lifted algebra
and the individual boundary multiplicities. -/
theorem degree_from_intersections (J : Finset ι) (p q : ι → ℚ) (Q L N : ℚ)
    (hQ : Q ≠ 0) (hL : L ≠ 0) (hq : ∀ i ∈ J, q i ≠ 0)
    (decomp :
      (Q/L*L + ∑ i ∈ J, Q/q i*(p i-q i))^2 + (∑ i ∈ J, Q/q i*p i)^2 =
      Q*N + ((∑ i ∈ J, ∑ j ∈ J.erase i, (Q/q i)*(Q/q j)*((p i-q i)*(p j-q j))) +
        2 * (∑ i ∈ J, (Q/L)*(Q/q i)*((L*(p i/q i))*(p i-q i))))) :
    N = Q*(1 + (∑ i ∈ J, p i/q i)^2 - ∑ i ∈ J, (p i/q i-1)^2) := by
  obtain ⟨hD,hH⟩ := bundle_degrees J p q Q L hL hq
  rw [hD, hH, boundary_total J p q Q L hL hq] at decomp
  apply mul_left_cancel₀ hQ
  linear_combination -decomp

theorem path_count (J : Finset ι) (p q : ι → ℚ) (Q : ℚ) (hq : ∀ i ∈ J, q i ≠ 0) :
    Q + (∑ i ∈ J, (2*p i-q i)*(Q/q i)) +
      (∑ i ∈ J, ∑ j ∈ J.erase i, (p i*p j)*(Q/(q i*q j))) =
    Q*(1 + (∑ i ∈ J, p i/q i)^2 - ∑ i ∈ J, (p i/q i-1)^2) := by
  let e := fun i => p i / q i
  have h1 : (∑ i ∈ J, (2*p i-q i)*(Q/q i)) =
      Q*((∑ i ∈ J, (e i)^2) - ∑ i ∈ J, (e i-1)^2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have := hq i hi
    dsimp [e]
    field_simp
    ring
  have h2 : (∑ i ∈ J, ∑ j ∈ J.erase i, (p i*p j)*(Q/(q i*q j))) =
      Q*(∑ i ∈ J, ∑ j ∈ J.erase i, e i*e j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp [e]
    rw [div_mul_eq_div_div]
    ring
  rw [h1, h2, off_diagonal]
  dsimp [e]
  ring

#print axioms product_intersection
#print axioms degree_from_intersections
#print axioms path_count
end Mixed
