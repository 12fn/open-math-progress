import Yprice
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

open scoped Classical in
noncomputable def cyclicInputs (X : ℕ) := (Icc 1 X).filter Cyclic

noncomputable def modelTotal (X : ℕ) :=
  ∑ k ∈ cyclicInputs X, ratio (carmichael k) / k

def expansionStrip (M k : ℕ) :=
  (smoothPart M (carmichael k).primeFactors).image (k*·)
noncomputable def packed (X M : ℕ) := (cyclicInputs X).biUnion (expansionStrip M)

lemma cyclic_mem {X k : ℕ} :
    k ∈ cyclicInputs X ↔ (1 ≤ k ∧ k ≤ X) ∧ Cyclic k := by
  classical
  simp only [cyclicInputs,mem_filter,mem_Icc]

lemma expansionStrip_support {M x k : ℕ} (hk : 0 < k) (hx : x ∈ expansionStrip M k) :
    x ∈ Icc 1 (k*M) ∧ k.primeFactors ⊆ x.primeFactors ∧
    x.primeFactors ⊆ k.primeFactors ∪ (carmichael k).primeFactors := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨hd,hm⟩,hs⟩ := smoothPart_spec.mp hd
  rw [Nat.primeFactors_mul hk.ne' (Nat.ne_of_gt hd)]
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hd,Nat.mul_le_mul_left _ hm⟩,subset_union_left,
    union_subset_union (Subset.refl _) hs⟩

lemma packed_subset (X M : ℕ) : packed X M ⊆ Icc 1 (X*M) := by
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨⟨hk,hk'⟩,_⟩ := cyclic_mem.mp hk
  exact Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ hk') (expansionStrip_support hk hx).1

lemma expansionStrip_disjoint (X M : ℕ) : (cyclicInputs X:Set ℕ).PairwiseDisjoint (expansionStrip M) := by
  intro k hk l hl hn
  rw [Function.onFun,disjoint_left]
  intro x hx hy
  obtain ⟨⟨hk,_⟩,hc⟩ := cyclic_mem.mp hk
  obtain ⟨⟨hl,_⟩,hd⟩ := cyclic_mem.mp hl
  obtain ⟨_,h1,h2⟩ := expansionStrip_support hk hx
  obtain ⟨_,h3,h4⟩ := expansionStrip_support hl hy
  exact hn (hc.unique hd (h1.trans h4) (h3.trans h2))

lemma expansionStrip_mass (M : ℕ) {k : ℕ} (hk : 0 < k) :
    mass (expansionStrip M k) = smoothMass M (carmichael k).primeFactors / k := by
  unfold expansionStrip mass smoothMass
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he),sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.cast_mul,one_div,mul_inv,div_eq_mul_inv,mul_comm]

lemma pack_le {M R : ℕ} (hr : 1 ≤ R) (hm : 0 < M)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    modelTotal (sizeR R) * (Real.log M - 20*R) ≤ mass (packed (sizeR R) M) * Real.log M := by
  unfold modelTotal
  rw [show mass (packed (sizeR R) M) = ∑ k ∈ cyclicInputs (sizeR R), mass (expansionStrip M k)
    from sum_biUnion (expansionStrip_disjoint _ _),sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  obtain ⟨⟨hk,hk'⟩,_⟩ := cyclic_mem.mp hk
  rw [expansionStrip_mass M hk,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (smooth_approx hm)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (cost_le_scale hr (lam_pos hk) ((lam_le_self hk).trans hk') hx) _)
    (ratio_pos _).le
#print axioms pack_le
end OMA.A277312
