import Yholes
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma mass_scaling (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    mass (S.image (n*·)) = mass S / n := by
  unfold mass
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hn he),sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul,one_div,mul_inv,one_div,div_eq_mul_inv,mul_comm]

lemma mass_sides {X : ℕ} (hx : 0 < X) :
    Real.log X ≤ mass (Icc 1 X) ∧ mass (Icc 1 X) ≤ 1+Real.log X := by
  simp only [mass,one_div]
  exact ⟨(Real.log_le_log (by positivity : (0:ℝ) < X)
    (Nat.cast_le.mpr (Nat.le_succ X))).trans (Aux.log_add_one_le_sum_inv _),inv_interval X⟩

lemma untouched_mass {X q : ℕ} (hx : 0 < X)
    (h : mass (apPrimes X q) ≤ 1/2) :
    Real.log X / 2 ≤ mass (untouched X q) := by
  let E := (apPrimes X q).biUnion (divisiblePart X)
  have he : mass E ≤ mass (Icc 1 X)*mass (apPrimes X q) := by
    refine (mass_biUnion_le _ _).trans ?_
    rw [show mass (apPrimes X q) = ∑ r ∈ apPrimes X q, 1/(r:ℝ) from rfl,mul_sum]
    apply sum_le_sum
    intro r hr
    have hr0 := (Nat.mem_primesLE.mp (mem_filter.mp hr).1).2.pos
    rw [← mul_div_assoc,mul_one,← mass_scaling _ hr0]
    apply mass_mono
    intro a ha
    obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact mem_image.mpr ⟨b,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left ..) h1,
      (Nat.le_mul_of_pos_left _ hr0).trans h2⟩,rfl⟩
  have hs : Icc 1 X ⊆ untouched X q ∪ E := by
    intro a ha
    by_cases h : a ∈ E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  linarith only [(mass_mono hs).trans (mass_union_le _ _),he,(mass_sides hx).1,
    mul_le_mul_of_nonneg_left h (mass_nonneg (Icc 1 X))]

lemma packed_loss {X M q : ℕ} (hx : 0 < X) (hq : q.Prime) (hm : q^2 ≤ M)
    (h : mass (apPrimes X q) ≤ 1/2) :
    mass (packed X M) + Real.log X / (2*(q:ℝ)^2) ≤ 1 + Real.log X + Real.log M := by
  have hm0 := (pow_pos hq.pos 2).trans_le hm
  have hh : Real.log X / (2*(q:ℝ)^2) ≤ mass (holes X q) := by
    rw [holes,mass_scaling _ (pow_pos hq.pos _),Nat.cast_pow,← div_div]
    exact div_le_div_of_nonneg_right (untouched_mass hx h) (by positivity)
  have hu := (mass_mono (union_subset (packed_subset X M)
    (holes_subset X hq hm))).trans (mass_sides (Nat.mul_pos hx hm0)).2
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← add_assoc] at hu
  apply le_trans (add_le_add_right hh _)
  unfold mass at hu ⊢
  rwa [sum_union (holes_disjoint X M hq)] at hu
#print axioms packed_loss
end OMA.A277312
