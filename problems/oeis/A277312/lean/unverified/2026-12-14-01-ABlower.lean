import ABinject
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma mangoldtTotal_lower (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ R : ℕ, 4 ≤ sizeR R →
      Real.log (sizeR R) ≤ mangoldtTotal (sizeR R) + C + 86*blockUnit R := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  obtain ⟨C,hC⟩ := all_shareLoss
  let T := Nat.primesLE (M+2)
  refine ⟨(∑ p ∈ T, logShare p)+3+C,fun R hx => ?_⟩
  let X := sizeR R
  let S := Nat.primesLE (X/2)
  have hh : ∑ p ∈ S \ T, logShare p ≤
      mangoldtTotal X + ∑ p ∈ S \ T, shareLoss (scale p) p := by
    apply witness_injection
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hX,hp⟩ := Nat.mem_primesLE.mp hs
    have hl : M+2 < p := lt_of_not_ge fun h => ht (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨k,hk,he⟩ := hM p (by omega) hp
    exact ⟨k,(mem_filter.mp (covered_hit hp (by omega) hX hk he)).1,hp,hk,he⟩
  have hcost := hC R (S \ T) sdiff_subset
  have hi := sum_le_sum_of_subset_of_nonneg (f:=logShare)
    (inter_subset_right (s₁:=S) (s₂:=T)) (fun _ _ _ => logShare_nn _)
  change 4 ≤ X at hx
  have h1 : 0 < X/2 := by omega
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<X)
    (by exact_mod_cast (show X ≤ 4*(X/2) by omega) : (X:ℝ) ≤ 4*↑(X/2:ℕ))
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at h2
  have hs : Real.log (X/2:ℕ) - 1 ≤ ∑ p ∈ S, logShare p := logShare_sum h1
  have he : (∑ p ∈ S \ T, logShare p) + (∑ p ∈ S ∩ T, logShare p) = ∑ p ∈ S, logShare p := by
    rw [← sum_union (by rw [disjoint_left]; exact fun i h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2),sdiff_union_inter]
  linarith only [hcost,hs,hh,hi,he,h2,Real.log_two_lt_d9]
#print axioms mangoldtTotal_lower
end OMA.A277312
