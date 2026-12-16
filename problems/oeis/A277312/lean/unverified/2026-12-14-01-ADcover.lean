import ADstrip
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma wideStrip_exact (X : ℕ) :
    (cyclicInputs X).biUnion (fun k => wideStrip (X/k) k) = Icc 1 X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hx
    exact Icc_subset_Icc le_rfl (Nat.mul_div_le X k)
      (wideStrip_core (cyclic_mem.mp hk).2 hs).1
  intro x hx
  obtain ⟨hx0,hxX⟩ := mem_Icc.mp hx
  obtain ⟨k,h⟩ := core_exists x
  have hk := Nat.pos_of_ne_zero h.sq.ne_zero
  have hkX := (Nat.le_of_dvd hx0 h.dvd).trans hxX
  obtain ⟨d,rfl⟩ := h.dvd
  have hd := Nat.pos_of_mul_pos_left hx0
  refine mem_biUnion.mpr ⟨k,cyclic_mem.mpr ⟨⟨hk,hkX⟩,h.toCyclic⟩,
    mem_image.mpr ⟨d,smoothPart_spec.mpr ⟨⟨hd,(Nat.le_div_iff_mul_le hk).mpr
      (by rwa [mul_comm])⟩,?_⟩,rfl⟩⟩
  rw [joint_factors hk]
  exact (Nat.primeFactors_mono (dvd_mul_left d k) (by positivity)).trans h.cover

lemma fullSum_lower (X : ℕ) : mass (Icc 1 X) ≤ fullSum X := by
  rw [←wideStrip_exact X,show mass ((cyclicInputs X).biUnion (fun k => wideStrip (X/k) k)) =
    ∑ k ∈ cyclicInputs X, mass (wideStrip (X/k) k) from
      sum_biUnion (wideStrip_disjoint X (fun k => X/k))]
  apply sum_le_sum
  intro k hk
  obtain ⟨⟨hk,hkX⟩,_⟩ := cyclic_mem.mp hk
  rw [wideStrip_mass _ hk]
  exact div_le_div_of_nonneg_right
    (smooth_bounds (Nat.div_pos hkX hk) _ (fun _ => Nat.prime_of_mem_primeFactors)).1
    (Nat.cast_nonneg _)

lemma localCost_le {k R : ℕ} (hr : 1 ≤ R) (hk : 0 < k) (h : k ≤ sizeR R)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    localCost k ≤ 40*R := by
  rw [localCost,joint_factors hk]
  have h1 := sum_union_inter (f:=logShare) (s₁:=k.primeFactors) (s₂:=(carmichael k).primeFactors)
  have h2 := sum_nonneg (s:=k.primeFactors ∩ (carmichael k).primeFactors)
    (fun p _ => logShare_nn p)
  linarith only [h1,h2,cost_le_scale hr hk h hx,
    cost_le_scale hr (lam_pos hk) ((lam_le_self hk).trans h) hx]
#print axioms fullSum_lower

end OMA.A277312
#check Finset.sum_union_inter
