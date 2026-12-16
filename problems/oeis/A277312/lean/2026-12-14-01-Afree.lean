import Amiddle
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def freeCo (S : Finset ℕ) (R Y : ℕ) : Finset ℕ :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m =>
    Squarefree m ∧ Disjoint m.primeFactors S ∧ ∃ k, Ordinary R Y k ∧ m ∣ k

lemma free_mass {R Y : ℕ} (S : Finset ℕ) (hy : Y ≤ sizeR R)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) :
    (∑ m ∈ freeCo S R Y, (m:ℝ)⁻¹) ≤
      Real.exp (5-primeMass (· ∈ S) R) * Real.log (sizeR R) := by
  classical
  let X := sizeR R
  let f := fun p : ℕ => if p ∈ S then (0:ℝ) else (p:ℝ)⁻¹
  have hf : ∀ p, 0 ≤ f p := by intro p; unfold f; split <;> positivity
  have hm : ∀ m ∈ freeCo S R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := ((mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)).trans hy
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  have h := (subset_weight hm f hf).trans (weight_prod hx f hf)
  have hs : (∑ p ∈ Nat.primesLE X, (f p - (p:ℝ)⁻¹)) = -primeMass (· ∈ S) R := by
    unfold primeMass
    rw [sum_filter,← sum_neg_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hh : p ∈ S <;> simp [f,hh]
  rw [hs] at h
  refine le_trans ?_ (h.trans ?_)
  · apply sum_le_sum
    intro m hmem
    have hdis := (mem_filter.mp hmem).2.2.1
    have he : (∏ p ∈ m.primeFactors, f p) = ∏ p ∈ m.primeFactors, (p:ℝ)⁻¹ :=
      prod_congr rfl (fun _ hp => if_neg (disjoint_left.mp hdis hp))
    rw [he,prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hm m hmem).1]
  · rw [sub_eq_neg_add,Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

noncomputable def rejects (R Y : ℕ) : Finset ℕ :=
  ((crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
    smoothSet Y (levelR R ^ 1000)).image fun k => k - carmichael k) ∪
      anyCover Y (levelR R) (middle R Y)

lemma rejects_light : Light rejects :=
  ((((crowded_light.union overlap_light).union both_light).union smooth_light).image
    (fun k => k - carmichael k)).union middle_light

noncomputable def freeCover (S : Finset ℕ) (R Y : ℕ) :=
  sharpCover R Y (boost R) (freeCo S R Y)

#print axioms free_mass
