import Mband
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def Dcap (R : ℕ) := Real.exp (4/5 * logScale R)
noncomputable def stripUnion (R : ℕ) (z : ℝ) (n : ℕ) := n.divisors.biUnion (strip R z)
noncomputable def fewDivs (R : ℕ) :=
  (Icc 1 (sizeR R)).filter fun n : ℕ => (n.divisors.card:ℝ) ≤ Dcap R

lemma sum_share_union (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    ∑ r ∈ S.biUnion F, logShare r ≤ ∑ b ∈ S, ∑ r ∈ F b, logShare r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have he : (∑ r ∈ F i ∪ s.biUnion F, logShare r) +
        (∑ r ∈ F i ∩ s.biUnion F, logShare r) =
        (∑ r ∈ F i, logShare r) + ∑ r ∈ s.biUnion F, logShare r := sum_union_inter
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => logShare_nn _)).trans
      (he.le.trans (add_le_add_right ih _))

lemma strip_total {R : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (z : ℝ) :
    ∑ a ∈ (fewDivs R).sigma (stripUnion R z),
      (a.1:ℝ)⁻¹ * logShare a.2 ≤
    (1+Real.log (sizeR R)) * (Dcap R * (100 * (R:ℝ)^2)) := by
  have hd : 0 < Dcap R := Real.exp_pos _
  rw [sum_sigma]
  have hn : (∑ n ∈ fewDivs R, (n:ℝ)⁻¹) ≤ 1+Real.log (sizeR R) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (inv_interval _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n h => ?_
  dsimp only
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_share_union _ _).trans ?_
  refine (sum_le_sum fun b _ => strip_sum hr hu hx z b).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mem_filter.mp h).2 (by positivity)

lemma div_count_le {m n : ℕ} (hm : Squarefree m) (hd : n ∣ m) :
    (n.divisors.card:ℝ) ≤ (2:ℝ)^m.primeFactors.card := by
  have hsub : n.divisors ⊆ m.divisors := fun d h =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans hd,hm.ne_zero⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Nat.card_divisors hm.ne_zero,Nat.cast_prod,← prod_const]
  apply le_of_eq
  apply prod_congr rfl
  intro q hq
  rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)]
  norm_num
#print axioms strip_total
#print axioms div_count_le
end OMA.A277312
