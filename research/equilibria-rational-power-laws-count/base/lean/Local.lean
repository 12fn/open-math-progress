import Mathlib

/-! Boundary lengths in the completed local charts of the two curves. -/

noncomputable section
namespace Physical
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

/-- Keep the first k coefficients after setting the outer variable to zero. -/
def firstCoeffs (K : Type*) [Field K] (k : ℕ) : Plane K →ₗ[K] (Fin k → K) where
  toFun p i := coeff i.val (constantCoeff p)
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp [constantCoeff_smul]

theorem ontoCoeffs (k : ℕ) : Function.Surjective (firstCoeffs K k) := by
  intro v
  refine ⟨C (mk (fun n => if h : n < k then v ⟨n,h⟩ else 0)), ?_⟩
  ext i
  change coeff i.val (constantCoeff (R := K⟦X⟧)
    (C (R := K⟦X⟧) (mk (fun n => if h : n < k then v ⟨n,h⟩ else 0)))) = v i
  rw [constantCoeff_C, coeff_mk, dif_pos i.isLt]

theorem coeffKernel (k : ℕ) :
    LinearMap.ker (firstCoeffs K k) =
    (Ideal.span {outer K, inner K ^ k}).restrictScalars K := by
  ext p
  rw [LinearMap.mem_ker]
  change (fun i : Fin k => coeff i.val (constantCoeff p)) = (0 : Fin k → K) ↔
    p ∈ Ideal.span {X, (C X : Plane K) ^ k}
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    have hd : X ^ k ∣ constantCoeff p := X_pow_dvd_iff.mpr fun n hn =>
      congrFun h ⟨n,hn⟩
    obtain ⟨b,hb⟩ := hd
    have hd' : X ∣ p - C b * (C X)^k := by
      apply X_dvd_iff.mpr
      simp [hb, mul_comm]
    obtain ⟨a,ha⟩ := hd'
    exact ⟨a,C b,by rw [mul_comm a, ← ha]; ring⟩
  · rintro ⟨a,b,rfl⟩
    have hd : X ^ k ∣ constantCoeff (a*X + b*(C X)^k) := by
      simp
    funext i
    exact X_pow_dvd_iff.mp hd i.val i.isLt

/-- The quotient by (s,t^k) is k-dimensional, via an explicit linear equivalence. -/
theorem parameter_length (k : ℕ) :
    Module.finrank K (Plane K ⧸ Ideal.span {outer K, inner K ^ k}) = k := by
  let I : Ideal (Plane K) := Ideal.span {outer K, inner K ^ k}
  have e := (Submodule.Quotient.restrictScalarsEquiv K I).symm.trans
    ((Submodule.quotEquivOfEq _ _ (coeffKernel (K := K) k).symm).trans
      ((firstCoeffs K k).quotKerEquivOfSurjective (ontoCoeffs k)))
  exact e.finrank_eq.trans (by rw [Module.finrank_pi, Fintype.card_fin])

/-- Finite crossing of distinct indices. -/
theorem crossing_length (a b c d : Plane K) (ha : IsUnit a) (hd : IsUnit d) :
    Module.finrank K (Plane K ⧸ Ideal.span
      {a*outer K + b*inner K^3, c*outer K^3 + d*inner K}) = 1 := by
  have det : IsUnit (a*d - (b*inner K^2)*(c*outer K^2)) := by
    rw [isUnit_iff_constantCoeff]
    simpa [outer] using isUnit_iff_constantCoeff.mp (ha.mul hd)
  have h := row_change a (b*inner K^2) (c*outer K^2) d (outer K) (inner K) det
  have he : Ideal.span {a*outer K + b*inner K^3, c*outer K^3 + d*inner K} =
      Ideal.span {outer K, inner K ^ 1} := by
    rw [pow_one, ← h]
    congr 3 <;> ring
  rw [he]
  exact parameter_length 1

/-- Infinity against a branch point, including the transpose. -/
theorem infinity_length (a b m : Plane K) (hb : IsUnit b) (hm : IsUnit m) :
    Module.finrank K (Plane K ⧸ Ideal.span
      {outer K^3*a - m*inner K^3, outer K*b - m*inner K^3}) = 3 := by
  have det : IsUnit (outer K^2*a*(-m) - (-m)*b) := by
    rw [isUnit_iff_constantCoeff]
    simpa [outer] using isUnit_iff_constantCoeff.mp (hm.mul hb)
  have h := row_change (outer K^2*a) (-m) b (-m) (outer K) (inner K^3) det
  have he : Ideal.span {outer K^3*a - m*inner K^3, outer K*b - m*inner K^3} =
      Ideal.span {outer K, inner K ^ 3} := by
    rw [← h]
    congr 3 <;> ring
  rw [he]
  exact parameter_length 3

#print axioms crossing_length
#print axioms infinity_length
end Physical
