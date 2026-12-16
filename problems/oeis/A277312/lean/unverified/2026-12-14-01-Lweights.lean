import Lgraph
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def invTag (a : ℕ × ℕ) := (volume a:ℝ)⁻¹
noncomputable def tagWeight (Y : ℕ) (a : ℕ × ℕ) := (membersOf Y a).card * invTag a

lemma invTag_nn (a : ℕ × ℕ) : 0 ≤ invTag a := by unfold invTag; positivity
lemma tagWeight_nn (Y : ℕ) (a : ℕ × ℕ) : 0 ≤ tagWeight Y a :=
  mul_nonneg (by positivity) (invTag_nn _)

lemma member_sum (R Y : ℕ) (hY : 1 ≤ Y) :
    ∑ a ∈ roomTags R Y, tagWeight Y a ≤ W Y * (1+Real.log Y) := by
  let A := Icc 1 Y
  have hi (a : ℕ × ℕ) : tagWeight Y a ≤ W Y * ∑ v ∈ membersOf Y a, (v:ℝ)⁻¹ := by
    rw [tagWeight,← nsmul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨h0,h1⟩ := mem_Icc.mp hv
    have h2 := Nat.totient_pos.mpr h0
    rw [invTag,← he,volume_tag,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hh : (v.totient:ℝ)⁻¹ * v = ratio v := by
      have h := ratio_totient h0
      exact (inv_mul_eq_div _ _).trans ((div_eq_iff (by positivity)).mpr h.symm)
    rw [hh]
    exact ratio_bound hY h0 (h1.trans (Nat.le_self_pow (by decide) _))
  refine (sum_le_sum fun a _ => hi a).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (W_pos hY).le
  have hd : (↑(roomTags R Y) : Set (ℕ × ℕ)).PairwiseDisjoint (membersOf Y) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ ha hb =>
      hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  rw [← sum_biUnion hd]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (inv_interval _)
  intro v hv
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp ha).1

lemma tag_sum (R Y : ℕ) :
    (2:ℝ)^(100*R) * ∑ a ∈ roomTags R Y, invTag a ≤ (1+Real.log Y)^3 := by
  let A := (Icc 1 Y).filter fun x => 100*R ≤ x.primeFactors.card
  have ha : (2:ℝ)^(100*R) * (∑ x ∈ A, (x:ℝ)⁻¹) ≤ (1+Real.log Y)^2 := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg
      (show A ⊆ Icc 1 Y from filter_subset _ _) (fun _ _ _ => binary_nn _)).trans (binary_sum Y))
    intro x hx
    rw [binaryMass,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hx).2)
      (by positivity)
  rw [roomTags,sum_product]
  simp only [invTag,volume,Nat.cast_mul,mul_inv,← mul_sum,← sum_mul]
  rw [← mul_assoc,pow_succ (1+Real.log Y)]
  exact mul_le_mul ha (inv_interval Y) (by positivity) (sq_nonneg _)
#print axioms member_sum
#print axioms tag_sum

end OMA.A277312
