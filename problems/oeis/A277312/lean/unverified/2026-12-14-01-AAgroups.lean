import AAlower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def clearOf (X : ℕ) (S : Finset ℕ) := Icc 1 X \ S.biUnion (divisiblePart X)
def holeGroup (X Z q : ℕ) :=
  (clearOf X (apPrimes X q ∪ holeWindow Z)).image (q^2 * ·)
def allHoles (X Z : ℕ) := (holeWindow Z).biUnion (holeGroup X Z)

lemma clearOf_mass {X : ℕ} {S : Finset ℕ} (hx : 0 < X) (hs : ∀ r ∈ S, 0 < r)
    (h : mass S ≤ 1/2) :
    Real.log X / 2 ≤ mass (clearOf X S) := by
  let E := S.biUnion (divisiblePart X)
  have he : mass E ≤ mass (Icc 1 X)*mass S := by
    refine (mass_biUnion_le _ _).trans ?_
    rw [show mass S = ∑ r ∈ S, 1/(r:ℝ) from rfl,mul_sum]
    apply sum_le_sum
    intro r hr
    have hr0 := hs r hr
    rw [← mul_div_assoc,mul_one,← mass_scaling _ hr0]
    apply mass_mono
    intro a ha
    obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact mem_image.mpr ⟨b,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left ..) h1,
      (Nat.le_mul_of_pos_left _ hr0).trans h2⟩,rfl⟩
  have hsub : Icc 1 X ⊆ clearOf X S ∪ E := by
    intro a ha
    by_cases h : a ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  linarith only [(mass_mono hsub).trans (mass_union_le _ _),he,(mass_sides hx).1,
    mul_le_mul_of_nonneg_left h (mass_nonneg (Icc 1 X))]

lemma holeGroup_sub (X Z q : ℕ) : holeGroup X Z q ⊆ holes X q := by
  apply image_mono
  intro a ha
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  refine Finset.mem_sdiff.mpr ⟨ha,fun h => hn ?_⟩
  obtain ⟨r,hr,hd⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨r,mem_union_left _ hr,hd⟩

lemma holeGroup_disjoint (X Z : ℕ) :
    (holeWindow Z:Set ℕ).PairwiseDisjoint (holeGroup X Z) := by
  intro q hq r hr hne
  have h1 := (holeWindow_spec.mp hq).2.2
  have h2 := (holeWindow_spec.mp hr).2.2
  rw [Function.onFun,disjoint_left]
  intro b hb hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,he⟩ := mem_image.mp hh
  have hrd : r ∣ q^2*x := (dvd_pow_self r (by decide : 2 ≠ 0)).trans (dvd_of_mul_right_eq _ he)
  have hrx : r ∣ x := (h2.dvd_mul.mp hrd).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq h2 h1).mp (h2.dvd_of_dvd_pow h)).symm)
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
  exact h' (mem_biUnion.mpr ⟨r,mem_union_right _ hr,mem_filter.mpr ⟨h,hrx⟩⟩)
#print axioms holeGroup_disjoint
end OMA.A277312
