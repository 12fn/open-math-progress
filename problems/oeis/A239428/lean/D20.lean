import D19
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem thin_primes (A P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ B ⊆ A, (∀ p ∈ P, (support B p).card+2 ≤ p) ∧
      (A.card:ℝ) ≤ B.card + (∑ p ∈ P, 2/(p:ℝ))*A.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert p P h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨C,hc,hu,hv⟩ := remove_two B (hp _ (mem_insert_self ..))
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact hu
      exact (Nat.add_le_add_right (card_le_card (support_sub hc q)) _).trans (hs q hq)
    · rw [sum_insert h]
      have hw : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hb
      linarith only [ht,hv,mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2/p)]

theorem thin_single (A : Finset ℕ) (q : ℕ) :
    ∃ B ⊆ A, (∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (1-tax q)*(A.card:ℝ) ≤ B.card := by
  obtain ⟨B,hb,hs,ht⟩ := thin_primes A q.primeFactors fun _ h => (Nat.mem_primeFactors.mp h).1
  exact ⟨B,hb,hs,by unfold tax; linarith⟩

theorem thin_family (A : Finset ℕ) (T : Finset ℕ)
    (he : ∀ q ∈ T, tax q ≤ 1/8) :
    ∃ B ⊆ A, (∀ q ∈ T, ∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (7/8:ℝ)^T.card*A.card ≤ B.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert q T h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun p hp => he _ (mem_insert_of_mem hp)
    obtain ⟨C,hc,hu,hv⟩ := thin_single B q
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro m hm p hp
      rcases mem_insert.mp hm with rfl|hm
      · exact hu p hp
      exact (Nat.add_le_add_right (card_le_card (support_sub hc p)) _).trans (hs m hm p hp)
    · rw [card_insert_of_notMem h,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 7/8)).trans
        ((mul_le_mul_of_nonneg_right (by linarith [he q (mem_insert_self ..)] :
          (7:ℝ)/8 ≤ 1-tax q) (Nat.cast_nonneg _)).trans hv)

end A239428.Classes
