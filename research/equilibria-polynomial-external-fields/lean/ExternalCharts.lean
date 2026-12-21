import Charts

noncomputable section
namespace External
open Mixed PowerSeries

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

/-- Intersection with the product of a prime power and another equation.
The positivity hypotheses ensure that the end terms are finite dimensional. -/
theorem add_factor (f g t : R) (n a b : ℕ) (ht : Prime t) (h : ¬ t ∣ f)
    (ha : 0 < a) (hb : 0 < b)
    (hlen : Module.finrank K (R ⧸ Ideal.span {f,g}) = a)
    (htlen : Module.finrank K (R ⧸ Ideal.span {f,t^n}) = b) :
    Module.finrank K (R ⧸ Ideal.span {f,t^n*g}) = a+b := by
  let I : Ideal R := Ideal.span {f,g}
  let J : Ideal R := Ideal.span {f,t^n*g}
  let P : Ideal R := Ideal.span {f,t^n}
  let u : R →ₗ[K] (R ⧸ J) :=
    (Ideal.Quotient.mkₐ K J).toLinearMap.comp (LinearMap.mulLeft K (t^n))
  have ker : LinearMap.ker u = I.restrictScalars K := by
    ext x
    change Ideal.Quotient.mk J (t^n*x) = 0 ↔ x ∈ Ideal.span {f,g}
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold J
    rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
    constructor
    · rintro ⟨r,s,hx⟩
      have he : t^n*(x-s*g) = f*r := by linear_combination -hx
      obtain ⟨c,hc⟩ := ht.pow_dvd_of_dvd_mul_left n h (show t^n ∣ f*r from ⟨_,he.symm⟩)
      have he' : x-s*g = f*c := by
        apply mul_left_cancel₀ (pow_ne_zero n ht.ne_zero)
        rw [he,hc]
        ring
      exact ⟨c,s,by linear_combination -he'⟩
    · rintro ⟨r,s,hx⟩
      exact ⟨t^n*r,s,by linear_combination t^n*hx⟩
  have le : J ≤ P := by
    intro x hx
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hx
    exact Ideal.mem_span_pair.mpr ⟨r,s*g,by ring⟩
  let v := (Ideal.Quotient.factorₐ K le).toLinearMap
  have onto : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk J x,rfl⟩
  have exactness : LinearMap.ker v = LinearMap.range u := by
    ext y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk P x = 0 ↔ ∃ z, Ideal.Quotient.mk J (t^n*z) = Ideal.Quotient.mk J x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hx
      refine ⟨s,?_⟩
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_pair.mpr ⟨-r,0,by ring⟩
    · rintro ⟨z,hz⟩
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hz
      exact sub_sub_cancel (t^n*z) x ▸
        P.sub_mem (Ideal.mem_span_pair.mpr ⟨0,z,by ring⟩ : t^n*z ∈ P) (le hz)
  let e := (Submodule.Quotient.restrictScalarsEquiv K I).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker.symm).trans u.quotKerEquivRange)
  have h₁ : Module.finrank K (LinearMap.ker v) = a := by
    rw [exactness, ← e.finrank_eq]
    exact hlen
  have h₂ : Module.finrank K (LinearMap.range v) = b := by
    rw [LinearMap.range_eq_top.mpr onto, finrank_top]
    exact htlen
  have : Module.Finite K (LinearMap.ker v) := Module.finite_of_finrank_pos (h₁.symm ▸ ha)
  have : Module.Finite K (R ⧸ P) := Module.finite_of_finrank_pos (htlen.symm ▸ hb)
  have hsub : Function.Exact (LinearMap.ker v).subtype v :=
    LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have : Module.Finite K (R ⧸ J) := Module.Finite.of_exact hsub onto
  change Module.finrank K (R ⧸ J) = a+b
  rw [← v.finrank_range_add_finrank_ker, h₁, h₂, add_comm]

#print axioms add_factor

/-- When the opposite restricted degree is d, absorb the extra power
of t into the second coefficient of the base chart. -/
theorem high_chart (C D A B : Plane K) (hA : IsUnit A) (hD : IsUnit D)
    (k c q L : ℕ) (hq : q ≠ 0) :
    let t := outer K
    let y := inner K
    Module.finrank K (Plane K ⧸ Ideal.span
      {y^(c+q)*C - A*t^k, y^c*D - B*t^(k+L)}) = k*c := by
  dsimp only
  rw [pow_add (outer K), mul_comm ((outer K)^k), ← mul_assoc]
  exact infinity_chart C D A (B * outer K^L) hA hD k c q hq

/-- When the opposite restricted degree is d-1 there is an additional
component of the section of multiplicity L on the infinity fiber. -/
theorem low_chart (C D A B : Plane K) (hA : IsUnit A) (hD : IsUnit D)
    (hC : IsUnit C) (k c q L : ℕ) (hq : q ≠ 0) (hc : 0 < c) (hL : 0 < L) (hk : L ≤ k) :
    let t := outer K
    let y := inner K
    Module.finrank K (Plane K ⧸ Ideal.span
      {y^(c+q)*C - A*t^k, t^L*(y^c*D - B*t^k)}) = k*c + L*(c+q) := by
  dsimp only
  let t := outer K
  let y := inner K
  let f := y^(c+q)*C - A*t^k
  have ht : Prime t := PowerSeries.X_prime
  have htk : t^L ∣ t^k := pow_dvd_pow t hk
  have htf : ¬ t ∣ f := by
    rintro ⟨r,hr⟩
    have hu : constantCoeff C ≠ 0 := (hC.map constantCoeff).ne_zero
    have hy : constantCoeff y ≠ 0 := by simp [y,Mixed.inner]
    have hm := congrArg constantCoeff hr
    have hz : constantCoeff t = 0 := by simp [t,outer]
    have hk' : k ≠ 0 := by omega
    simp [f,hz,zero_pow hk',hy,hu] at hm
  have he : Ideal.span {f,t^L} = Ideal.span {t^L,y^(c+q)} := by
    obtain ⟨r,hr⟩ := htk
    have unit : IsUnit ((-(A*r))*0-C*1) := by simpa using hC.neg
    have H := row_change (-(A*r)) C 1 0 (t^L) (y^(c+q)) unit
    have h₁ : f = -(A*r)*t^L + C*y^(c+q) := by unfold f; rw [hr]; ring
    rw [h₁]
    simpa using H
  apply add_factor f (y^c*D - B*t^k) t L _ _ ht htf (by exact Nat.mul_pos (by omega) hc)
    (by exact Nat.mul_pos hL (by omega))
  · exact infinity_chart C D A B hA hD k c q hq
  · rw [he]
    exact parameter_length L (c+q)

#print axioms high_chart
#print axioms low_chart
end External
