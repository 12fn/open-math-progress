import TzWitness
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tzGood (p B : ℕ) {k n : ℕ} (r : TmRow k n) :=
  Finset.univ.filter (fun j => p≤B*tzM (r.x j) (r.y j))

lemma tz_index {p B C U k n : ℕ} {r : TmRow k n} (hp : p.Prime)
    (hu : U≤C*p) (he : 3^(k+1)*r.M=U*p) {j : Fin n} (hj : j∈tzGood p B r) :
    r.y j ≤ B*C*p ∧ p ∣ r.x j*r.y j := by
  have h1 := (mem_filter.mp hj).2
  have h2 : p≤B*r.x j := h1.trans (Nat.mul_le_mul_left B (by unfold tzM;omega))
  have h3 := (tm_row_factor r j).symm.trans he
  refine ⟨?_,h3.symm ▸ dvd_mul_left _ _⟩
  apply (Nat.mul_le_mul_left_iff hp.pos).mp
  calc
    _ ≤ B*r.x j*r.y j := Nat.mul_le_mul_right _ h2
    _ = B*(U*p) := by rw [mul_assoc,h3]
    _ ≤ B*(C*p*p) := by gcongr
    _ = p*(B*C*p) := by ring

lemma tz_count {p B C U k n : ℕ} (r : TmRow k n) (hp : p.Prime)
    (hu : U≤C*p) (he : 3^(k+1)*r.M=U*p) :
    (tzGood p B r).card ≤ 2*(B*C+1) := by
  let U' := Finset.range (B*C+1)
  let P := U*p
  have h : (tzGood p B r).image r.x ⊆ U'.image (p*·) ∪ U'.image (fun i => P/(p*i)) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := tz_index hp hu he hj
    have h3 := tz_mag r j
    rcases hp.dvd_mul.mp h2 with ⟨l,hl⟩|⟨l,hl⟩
    · have hh : l≤B*C := (Nat.mul_le_mul_left_iff hp.pos).mp (by rw [←hl,mul_comm];omega)
      exact mem_union_left _ (mem_image.mpr ⟨l,mem_range.mpr (by omega),hl.symm⟩)
    have hh : l≤B*C := (Nat.mul_le_mul_left_iff hp.pos).mp (by rw [←hl,mul_comm];omega)
    refine mem_union_right _ (mem_image.mpr ⟨l,mem_range.mpr (by omega),?_⟩)
    unfold P
    rw [←hl,←he,tm_row_factor r j,Nat.mul_div_cancel _ (by omega : 0<r.y j)]
  have h' := (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  rw [Finset.card_image_of_injective _ (tm_row_inj r)] at h'
  simpa [U',two_mul] using h'

lemma tz_total {k n U p : ℕ} (r : TmRow k n) (he : 3^(k+1)*r.M=U*p) :
    n≤U*p := by
  have hh : Finset.univ.image r.x ⊆ Finset.Icc 1 (U*p) := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have h := tz_mag r j
    rw [Finset.mem_Icc,←he,tm_row_factor r j]
    exact ⟨by omega,Nat.le_mul_of_pos_right _ (by omega)⟩
  have h := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ (tm_row_inj r),Finset.card_univ,Fintype.card_fin,Nat.card_Icc] at h
  omega
