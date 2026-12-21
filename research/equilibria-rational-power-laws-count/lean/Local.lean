import Mathlib

/-! Boundary lengths in the completed local charts of the two curves. -/

noncomputable section
namespace Mixed
open PowerSeries

/-- An invertible row transformation preserves the two-generator ideal. -/
theorem row_change {R : Type*} [CommRing R] (a b c d x y : R)
    (h : IsUnit (a*d - b*c)) :
    Ideal.span {a*x + b*y, c*x + d*y} = Ideal.span {x,y} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z (rfl | hz)
    · exact Ideal.mem_span_pair.mpr ⟨a,b,rfl⟩
    · obtain rfl : z = c*x + d*y := hz
      exact Ideal.mem_span_pair.mpr ⟨c,d,rfl⟩
  · apply Ideal.span_le.mpr
    rintro z (rfl | hz)
    · apply (Ideal.unit_mul_mem_iff_mem _ h).mp
      exact Ideal.mem_span_pair.mpr ⟨d,-b,by ring⟩
    · obtain rfl : z = y := hz
      apply (Ideal.unit_mul_mem_iff_mem _ h).mp
      exact Ideal.mem_span_pair.mpr ⟨-c,a,by ring⟩

variable {K : Type*} [Field K]
abbrev Plane (K : Type*) [Field K] := K⟦X⟧⟦X⟧
def outer (K : Type*) [Field K] : Plane K := X
def inner (K : Type*) [Field K] : Plane K := C X

/-- Read off a rectangle in the two-dimensional coefficient array. -/
def rectangle (K : Type*) [Field K] (a b : ℕ) : Plane K →ₗ[K] (Fin a × Fin b → K) where
  toFun p i := coeff i.2.val (coeff i.1.val p)
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp

theorem onto_rectangle (a b : ℕ) : Function.Surjective (rectangle K a b) := by
  intro v
  refine ⟨mk (fun i => mk (fun j =>
    if hi : i < a then if hj : j < b then v (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0)), ?_⟩
  funext i
  simp [rectangle, coeff_mk]

theorem rectangle_kernel (a b : ℕ) :
    LinearMap.ker (rectangle K a b) =
    (Ideal.span {outer K ^ a, inner K ^ b}).restrictScalars K := by
  ext p
  rw [LinearMap.mem_ker]
  change (fun i : Fin a × Fin b => coeff i.2.val (coeff i.1.val p)) = (0 : Fin a × Fin b → K) ↔
    p ∈ Ideal.span {X ^ a, (C X : Plane K) ^ b}
  rw [Ideal.mem_span_pair, ← map_pow]
  constructor
  · intro h
    have hd (i : ℕ) (hi : i < a) : X ^ b ∣ coeff i p :=
      X_pow_dvd_iff.mpr fun j hj => congrFun h (⟨i,hi⟩,⟨j,hj⟩)
    choose r hr using hd
    let v : Plane K := mk (fun i => if hi : i < a then r i hi else 0)
    have hv : X ^ a ∣ p - C (X ^ b) * v := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, coeff_C_mul, hr i hi]
      simp [v, hi]
    obtain ⟨u, hu⟩ := hv
    exact ⟨u,v, by rw [mul_comm u, ← hu]; ring⟩
  · rintro ⟨u,v,rfl⟩
    have hu : X ^ a ∣ u * X ^ a := dvd_mul_left _ _
    funext i
    rw [map_add, X_pow_dvd_iff.mp hu _ i.1.isLt, zero_add, mul_comm v, coeff_C_mul]
    exact X_pow_dvd_iff.mp (dvd_mul_right (X ^ b) (coeff i.1.val v)) _ i.2.isLt

theorem parameter_length (a b : ℕ) :
    Module.finrank K (Plane K ⧸ Ideal.span {outer K ^ a, inner K ^ b}) = a*b := by
  let I : Ideal (Plane K) := Ideal.span {outer K ^ a, inner K ^ b}
  let e := (Submodule.Quotient.restrictScalarsEquiv K I).symm.trans
    ((Submodule.quotEquivOfEq _ _ (rectangle_kernel (K := K) a b).symm).trans
      ((rectangle K a b).quotKerEquivOfSurjective (onto_rectangle a b)))
  exact e.finrank_eq.trans (by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin])

#print axioms row_change
#print axioms parameter_length
end Mixed
