import Local

/-! Cleared local representatives of the two force sections. -/
noncomputable section
namespace Mixed
open PowerSeries

variable {K : Type*} [Field K]

def residue (K : Type*) [Field K] : Plane K →+* K :=
  constantCoeff.comp constantCoeff

lemma unit_res (x : Plane K) : IsUnit x ↔ residue K x ≠ 0 := by
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  rfl

@[simp] lemma outer_res : residue K (outer K) = 0 := by
  simp [outer, residue]

@[simp] lemma inner_res : residue K (inner K) = 0 := by
  simp only [residue, inner, RingHom.comp_apply, constantCoeff_C, constantCoeff_X]

/-- Equation (7). A,B,C,D include masses and powers of the nonvanishing roots.
The letters a,b stand for dᵢ,dⱼ and q,r for qᵢ,qⱼ. -/
theorem finite_chart (R T A B C D : Plane K) (hB : IsUnit B) (hC : IsUnit C)
    (a b q r : ℕ) (hq : q ≠ 0) (hr : r ≠ 0) :
    let x := outer K
    let y := inner K
    Module.finrank K (Plane K ⧸ Ideal.span
      {x^a*y^(b+r)*R - A*y^(b+r) - B*x^a,
       x^(a+q)*y^b*T - C*y^b - D*x^(a+q)}) = a*b := by
  dsimp only
  let x := outer K
  let y := inner K
  have det : IsUnit ((y^(b+r)*R-B)*(x^(a+q)*T-C) - (-A*y^r)*(-D*x^q)) := by
    rw [unit_res]
    simpa [x,y,pow_add,zero_pow hq,zero_pow hr] using (unit_res _).mp (hB.mul hC)
  have changeRows := row_change (y^(b+r)*R-B) (-A*y^r) (-D*x^q)
    (x^(a+q)*T-C) (x^a) (y^b) det
  have he : Ideal.span
      {x^a*y^(b+r)*R - A*y^(b+r) - B*x^a,
       x^(a+q)*y^b*T - C*y^b - D*x^(a+q)} = Ideal.span {x^a, y^b} := by
    rw [← changeRows]
    congr 3 <;> ring
  rw [he]
  exact parameter_length a b

theorem pole_power (ℓ d q lam : ℕ) (h : lam*q = ℓ) (t : Plane K) :
    t^ℓ * t^(lam*d) = t^(lam*(d+q)) := by
  rw [mul_add, h, add_comm, pow_add]

/-- Equation (8). The first variable is t, the second is y. -/
theorem infinity_chart (C D A B : Plane K) (hA : IsUnit A) (hD : IsUnit D)
    (k d q : ℕ) (hq : q ≠ 0) :
    let t := outer K
    let y := inner K
    Module.finrank K (Plane K ⧸ Ideal.span
      {y^(d+q)*C - A*t^k, y^d*D - B*t^k}) = k*d := by
  dsimp only
  let t := outer K
  let y := inner K
  have det : IsUnit ((-A)*D - (y^q*C)*(-B)) := by
    rw [unit_res]
    simpa [y, zero_pow hq] using (unit_res _).mp (hA.mul hD)
  have changeRows := row_change (-A) (y^q*C) (-B) D (t^k) (y^d) det
  have he : Ideal.span {y^(d+q)*C - A*t^k, y^d*D - B*t^k} =
      Ideal.span {t^k,y^d} := by
    rw [← changeRows]
    congr 3 <;> ring
  rw [he]
  exact parameter_length k d

variable {ι : Type*}

/-- At either infinity, the tail with varying positive orders has zero residue. -/
theorem infinity_unit (z : Plane K) (hz : IsUnit z)
    (J : Finset ι) (k : ι → ℕ) (c : ι → Plane K) (hk : ∀ i ∈ J, k i ≠ 0) :
    IsUnit (z - ∑ i ∈ J, outer K ^ k i * c i) := by
  rw [unit_res, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
  · exact (unit_res _).mp hz
  · intro i hi
    simp [zero_pow (hk i hi)]

/-- Single-index finite chart after the other indices are grouped into R. -/
theorem single_index (R x A : Plane K) (hx : residue K x = 0) (hA : IsUnit A) :
    IsUnit (x*R - A) := by
  rw [unit_res]
  simpa [hx] using (unit_res _).mp hA

#print axioms finite_chart
#print axioms pole_power
#print axioms infinity_chart
#print axioms infinity_unit
#print axioms single_index
end Mixed
