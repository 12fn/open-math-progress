import AAgroups
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def holePrice (Z : ℕ) : ℝ := 2*256^2 * (Z:ℝ) * Real.log Z

lemma holeGroup_mass {Z X q : ℕ} (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4) (hq : q ∈ holeWindow Z)
    (ha : mass (apPrimes X q) ≤ 1/4) :
    Real.log X / (2*(256*(Z:ℝ))^2) ≤ mass (holeGroup X Z q) := by
  have hs (r : ℕ) (hr : r ∈ apPrimes X q ∪ holeWindow Z) : 0 < r := by
    rcases mem_union.mp hr with h|h
    · exact (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos
    exact (holeWindow_spec.mp h).2.2.pos
  have hh := clearOf_mass hx hs ((mass_union_le _ _).trans (by linarith))
  obtain ⟨_,hu,hp⟩ := holeWindow_spec.mp hq
  have hq0 := hp.pos
  rw [holeGroup,mass_scaling _ (pow_pos hq0 _),Nat.cast_pow,← div_div]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (mass_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _))

lemma allHoles_mass {Z X : ℕ} (hz : 2 ≤ Z) (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4)
    (hZ : (Z:ℝ) ≤ ((holeWindow Z).card:ℝ)*Real.log Z)
    (ha : ∀ q ∈ holeWindow Z, mass (apPrimes X q) ≤ 1/4) :
    Real.log X / holePrice Z ≤ mass (allHoles X Z) := by
  have hz1 : (1:ℝ) < Z := by exact_mod_cast hz
  have hlog := Real.log_pos hz1
  have h1 : 0 < holePrice Z := by unfold holePrice; positivity
  have hh : mass (allHoles X Z) = ∑ q ∈ holeWindow Z, mass (holeGroup X Z q) :=
    sum_biUnion (holeGroup_disjoint X Z)
  rw [hh]
  refine le_trans ?_ (sum_le_sum fun q hq => holeGroup_mass hx h hq (ha q hq))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ h1 (by positivity),holePrice]
  linarith only [mul_le_mul_of_nonneg_right hZ
    (mul_nonneg (log_nat_nonneg X) (Nat.cast_nonneg (α:=ℝ) Z))]

lemma allHoles_packed {Z X M : ℕ} (hz : 2 ≤ Z) (hx : 0 < X)
    (h : mass (holeWindow Z) ≤ 1/4)
    (hZ : (Z:ℝ) ≤ ((holeWindow Z).card:ℝ)*Real.log Z)
    (hm : (256*Z)^2 ≤ M)
    (ha : ∀ q ∈ holeWindow Z, mass (apPrimes X q) ≤ 1/4) :
    mass (packed X M) + Real.log X / holePrice Z ≤ 1 + Real.log X + Real.log M := by
  have hd : Disjoint (packed X M) (allHoles X Z) := by
    rw [disjoint_left]
    intro x hp hx'
    obtain ⟨q,hq,hg⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (holes_disjoint X M (holeWindow_spec.mp hq).2.2)
      hp (holeGroup_sub _ _ _ hg)
  have hs : allHoles X Z ⊆ Icc 1 (X*M) := by
    intro x hx'
    obtain ⟨q,hq,hg⟩ := mem_biUnion.mp hx'
    obtain ⟨_,hu,hp⟩ := holeWindow_spec.mp hq
    exact holes_subset X hp ((Nat.pow_le_pow_left hu _).trans hm)
      (holeGroup_sub _ _ _ hg)
  have hm0 : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hu := (mass_mono (union_subset (packed_subset X M) hs)).trans
    (mass_sides (Nat.mul_pos hx hm0)).2
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← add_assoc] at hu
  apply le_trans (add_le_add_right (allHoles_mass hz hx h hZ ha) _)
  unfold mass at hu ⊢
  rwa [sum_union hd] at hu
#print axioms allHoles_packed
end OMA.A277312
