import Ydeficit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def hitInputs (X : ℕ) :=
  (cyclicInputs X).filter fun k => (gapPrime k).Prime ∧ k < gapPrime k ^ 2

noncomputable def trueTotal (X : ℕ) :=
  ∑ k ∈ hitInputs X, logShare (gapPrime k)

lemma covered_hit {X p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hX : p ≤ X/2)
    (hk : k < p^2) (he : k - carmichael k = p) :
    k ∈ hitInputs X := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have ht := two_lam_lt (by omega) ho hs hn
  have hc : Cyclic k := ⟨hs,coprime_witness hp hp2 hk he⟩
  refine mem_filter.mpr ⟨cyclic_mem.mpr ⟨⟨by omega,by omega⟩,hc⟩,?_⟩
  rw [show gapPrime k = p from he]
  exact ⟨hp,hk⟩

lemma subset_hits (X : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, ∃ k ∈ hitInputs X, gapPrime k = p) :
    ∑ p ∈ S, logShare p ≤ trueTotal X := by
  classical
  choose! f hf hg using h
  have hi : Set.InjOn f (S:Set ℕ) := by
    intro p hp q hq he
    exact (hg p hp).symm.trans ((congrArg gapPrime he).trans (hg q hq))
  have hs : S.image f ⊆ hitInputs X := image_subset_iff.mpr hf
  have he : ∑ k ∈ S.image f, logShare (gapPrime k) = ∑ p ∈ S, logShare p := by
    rw [sum_image hi]
    exact sum_congr rfl (fun p hp => congrArg logShare (hg p hp))
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ => logShare_nn _

lemma trueTotal_lower (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∃ C : ℝ, ∀ X : ℕ, 4 ≤ X → Real.log X ≤ trueTotal X + C := by
  obtain ⟨M,hM⟩ := witness_if_finite hf
  let T := Nat.primesLE (M+2)
  refine ⟨(∑ p ∈ T, logShare p)+3,fun X hx => ?_⟩
  let S := Nat.primesLE (X/2)
  have hh : ∑ p ∈ S \ T, logShare p ≤ trueTotal X := by
    apply subset_hits
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hX,hp⟩ := Nat.mem_primesLE.mp hs
    have hl : M+2 < p := lt_of_not_ge fun h => ht (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨k,hk,he⟩ := hM p (by omega) hp
    exact ⟨k,covered_hit hp (by omega) hX hk he,he⟩
  have hi := sum_le_sum_of_subset_of_nonneg (f:=logShare)
    (inter_subset_right (s₁:=S) (s₂:=T)) (fun _ _ _ => logShare_nn _)
  have h1 : 0 < X/2 := by omega
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<X)
    (by exact_mod_cast (show X ≤ 4*(X/2) by omega) : (X:ℝ) ≤ 4*↑(X/2:ℕ))
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at h2
  have hs : Real.log (X/2:ℕ) - 1 ≤ ∑ p ∈ S, logShare p := logShare_sum h1
  have he : (∑ p ∈ S \ T, logShare p) + (∑ p ∈ S ∩ T, logShare p) = ∑ p ∈ S, logShare p := by
    rw [← sum_union (by rw [disjoint_left]; exact fun i h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2),sdiff_union_inter]
  linarith only [hs,hh,hi,he,h2,Real.log_two_lt_d9]
#print axioms trueTotal_lower
end OMA.A277312
