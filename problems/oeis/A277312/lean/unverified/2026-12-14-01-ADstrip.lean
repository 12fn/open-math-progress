import AClimit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

def joint (k : ℕ) := k*carmichael k
noncomputable def localWeight (k : ℕ) := ratio (joint k) / k
noncomputable def fullSum (X : ℕ) := ∑ k ∈ cyclicInputs X, localWeight k
noncomputable def localCost (k : ℕ) := ∑ r ∈ (joint k).primeFactors, logShare r

def wideStrip (M k : ℕ) := (smoothPart M (joint k).primeFactors).image (k*·)

lemma joint_factors {k : ℕ} (hk : 0 < k) :
    (joint k).primeFactors = k.primeFactors ∪ (carmichael k).primeFactors :=
  Nat.primeFactors_mul hk.ne' (lam_pos hk).ne'

lemma localWeight_nn (k : ℕ) : 0 ≤ localWeight k :=
  div_nonneg (ratio_pos _).le (Nat.cast_nonneg _)

lemma wideStrip_core {M k x : ℕ} (h : Cyclic k) (hx : x ∈ wideStrip M k) :
    x ∈ Icc 1 (k*M) ∧ CoreOf k x := by
  have hk := Nat.pos_of_ne_zero h.sq.ne_zero
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨hd,hm⟩,hs⟩ := smoothPart_spec.mp hd
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hk hd,Nat.mul_le_mul_left _ hm⟩,h,dvd_mul_right ..,?_⟩
  rw [joint_factors hk] at hs
  rw [Nat.primeFactors_mul hk.ne' (Nat.ne_of_gt hd)]
  exact union_subset subset_union_left hs

lemma wideStrip_disjoint (X : ℕ) (f : ℕ → ℕ) :
    (cyclicInputs X : Set ℕ).PairwiseDisjoint (fun k => wideStrip (f k) k) := by
  intro k hk l hl hn
  rw [Function.onFun,disjoint_left]
  intro x hx hy
  obtain ⟨h1,h2⟩ := wideStrip_core (cyclic_mem.mp hk).2 hx
  exact hn (h2.unique (mem_Icc.mp h1).1 (wideStrip_core (cyclic_mem.mp hl).2 hy).2)

lemma wideStrip_mass (M : ℕ) {k : ℕ} (hk : 0 < k) :
    mass (wideStrip M k) = smoothMass M (joint k).primeFactors / k := by
  unfold wideStrip mass smoothMass
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he),sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.cast_mul,one_div,mul_inv,div_eq_mul_inv,mul_comm]
#print axioms wideStrip_disjoint

end OMA.A277312
