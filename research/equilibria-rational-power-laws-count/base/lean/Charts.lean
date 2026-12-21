import Local

/-! Local lengths starting from the cleared projective equations on each chart. -/

noncomputable section
namespace Physical
open Finset PowerSeries
variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- The common pattern of both sections in equation (5). -/
def sectionForm (J : Finset ι) (z l : R) (r m : ι → R) : R :=
  z * (∏ k ∈ J, r k) - l * ∑ j ∈ J, m j * ∏ k ∈ J.erase j, r k

theorem isolate {J : Finset ι} {i : ι} (hi : i ∈ J) (z l : R) (r m : ι → R) :
    sectionForm J z l r m =
      r i * sectionForm (J.erase i) z l r m - l*m i*(∏ k ∈ J.erase i, r k) := by
  have hs : (∑ j ∈ J, m j * ∏ k ∈ J.erase j, r k) =
      m i * (∏ k ∈ J.erase i, r k) +
      r i * ∑ j ∈ J.erase i, m j * ∏ k ∈ (J.erase i).erase j, r k := by
    rw [← J.add_sum_erase (fun j => m j * ∏ k ∈ J.erase j, r k) hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ∈ J.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩
    have he : (J.erase i).erase j = (J.erase j).erase i := by
      ext k
      simp only [mem_erase]
      tauto
    rw [he, ← (J.erase j).mul_prod_erase r hij]
    ring
  unfold sectionForm
  rw [hs, ← J.mul_prod_erase r hi]
  ring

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

variable {J : Finset ι} {i j : ι}

lemma crossing_row (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (z : Plane K) (u v m : ι → Plane K) (x y : Plane K)
    (hu : ∀ k ∈ J, k ≠ i → IsUnit (u k)) (hv : ∀ k ∈ J, k ≠ j → IsUnit (v k))
    (hm : IsUnit (m j)) (hxi : u i = x) (hyj : v j = y) (hy : residue K y = 0) :
    ∃ a b, IsUnit a ∧
      sectionForm J z 1 (fun k => u k * v k^3) m = a*x + b*y^3 := by
  let r := fun k => u k * v k^3
  have hj' : j ∈ J.erase i := mem_erase.mpr ⟨hne.symm, hj⟩
  have hp : IsUnit (∏ k ∈ (J.erase i).erase j, r k) := by
    apply IsUnit.prod_iff.mpr
    intro k hk
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    obtain ⟨hki,hk''⟩ := mem_erase.mp hk'
    exact (hu k hk'' hki).mul ((hv k hk'' hkj).pow 3)
  have ha : IsUnit (sectionForm (J.erase i) z 1 r m) := by
    rw [isolate hj', unit_res]
    have hz : residue K (r j) = 0 := by simp [r, hyj, hy]
    simp only [map_sub, map_mul, hz, zero_mul, one_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero ((unit_res _).mp hm) ((unit_res _).mp hp)
  refine ⟨v i^3 * sectionForm (J.erase i) z 1 r m,
    -(m i * u j * ∏ k ∈ (J.erase i).erase j, r k),
    ((hv i hi hne).pow 3).mul ha, ?_⟩
  change sectionForm J z 1 r m = _
  rw [isolate hi, ← (J.erase i).mul_prod_erase r hj']
  have hi' : r i = x * v i^3 := by rw [← hxi]
  have hj'' : r j = u j * y^3 := by rw [← hyj]
  rw [hi', hj'']
  ring

theorem finite_chart (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (z w : Plane K) (u v m : ι → Plane K)
    (hu : ∀ k ∈ J, k ≠ i → IsUnit (u k)) (hv : ∀ k ∈ J, k ≠ j → IsUnit (v k))
    (hmi : IsUnit (m i)) (hmj : IsUnit (m j)) (hui : u i = outer K) (hvj : v j = inner K) :
    Module.finrank K (Plane K ⧸ Ideal.span
      {sectionForm J z 1 (fun k => u k * v k^3) m,
       sectionForm J w 1 (fun k => v k * u k^3) m}) = 1 := by
  obtain ⟨a,b,ha,hf⟩ := crossing_row hi hj hne z u v m _ _ hu hv hmj hui hvj inner_res
  obtain ⟨d,c,hd,hg⟩ := crossing_row hj hi hne.symm w v u m _ _ hv hu hmi hvj hui outer_res
  rw [hf, hg, add_comm (d * inner K)]
  exact crossing_length a b c d ha hd

lemma infinity_row (hj : j ∈ J) (z : Plane K) (r m : ι → Plane K) (p : ℕ)
    (hz : IsUnit z) (hm : IsUnit (m j))
    (hr : ∀ k ∈ J, k ≠ j → IsUnit (r k)) (hrj : r j = outer K^p) :
    ∃ a b, IsUnit a ∧ IsUnit b ∧
      sectionForm J z (inner K^3) r m = outer K^p*a - b*inner K^3 := by
  have hp : IsUnit (∏ k ∈ J.erase j, r k) := by
    apply IsUnit.prod_iff.mpr
    intro k hk
    exact hr k (mem_erase.mp hk).2 (mem_erase.mp hk).1
  refine ⟨sectionForm (J.erase j) z (inner K^3) r m,
    m j * ∏ k ∈ J.erase j, r k, ?_, hm.mul hp, ?_⟩
  · unfold sectionForm
    rw [unit_res]
    simp only [map_sub, map_mul, map_pow, inner_res, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero]
    exact mul_ne_zero ((unit_res _).mp hz) ((unit_res _).mp hp)
  · rw [isolate hj, hrj]
    ring

/-- Chart U_j = S = 1. The parameter on A is T, the parameter on B is v_j.
Exchanging A and B also exchanges the two rows. -/
theorem infinity_chart (hj : j ∈ J) (z w : Plane K) (u v m : ι → Plane K)
    (hz : IsUnit z) (hw : IsUnit w) (hm : IsUnit (m j))
    (hu : ∀ k ∈ J, IsUnit (u k)) (hv : ∀ k ∈ J, k ≠ j → IsUnit (v k))
    (huj : u j = 1) (hvj : v j = outer K) :
    Module.finrank K (Plane K ⧸ Ideal.span
      {sectionForm J z (inner K^3) (fun k => u k * v k^3) m,
       sectionForm J w (inner K^3) (fun k => v k * u k^3) m}) = 3 := by
  obtain ⟨a,b,_,hb,hf⟩ := infinity_row hj z (fun k => u k * v k^3) m 3 hz hm
    (fun k hk h => (hu k hk).mul ((hv k hk h).pow 3)) (by simp [huj,hvj])
  obtain ⟨c,d,hc,_,hg⟩ := infinity_row hj w (fun k => v k * u k^3) m 1 hw hm
    (fun k hk h => (hv k hk h).mul ((hu k hk).pow 3)) (by simp [huj,hvj])
  have det : IsUnit (outer K^2*a*(-d) - (-b)*c) := by
    rw [unit_res]
    simpa using (unit_res _).mp (hb.mul hc)
  have h := row_change (outer K^2*a) (-b) c (-d) (outer K) (inner K^3) det
  have he : Ideal.span {outer K^3*a - b*inner K^3, outer K^1*c - d*inner K^3} =
      Ideal.span {outer K, inner K^3} := by
    rw [← h]
    congr 3 <;> ring
  rw [hf, hg, he]
  exact parameter_length 3

/-- Exactly one zero factor in the affine chart forces a nonzero section. -/
theorem single_zero (hj : j ∈ J) (z : K) (r m : ι → K)
    (hm : m j ≠ 0) (hr : ∀ k ∈ J, k ≠ j → r k ≠ 0) (hj0 : r j = 0) :
    sectionForm J z 1 r m ≠ 0 := by
  rw [isolate hj, hj0, zero_mul, zero_sub, one_mul]
  apply neg_ne_zero.mpr (mul_ne_zero hm _)
  exact Finset.prod_ne_zero_iff.mpr fun k hk => hr k (mem_erase.mp hk).2 (mem_erase.mp hk).1

/-- At infinity the leading product alone determines vanishing. -/
theorem at_infinity (z : K) (r m : ι → K) (hz : z ≠ 0) :
    sectionForm J z 0 r m ≠ 0 ↔ ∀ k ∈ J, r k ≠ 0 := by
  simp [sectionForm, hz, prod_ne_zero_iff]

#print axioms finite_chart
#print axioms infinity_chart
#print axioms single_zero
#print axioms at_infinity
end Physical
