import Iradius
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma multiples_le {S : Finset ℕ} {X d : ℕ} (hs : S ⊆ Icc 1 X) (hd : 0 < d) :
    ((S.filter (fun i => d ∣ i)).card:ℝ) ≤ X / (d:ℝ) := by
  have hsub : S.filter (fun i => d ∣ i) ⊆ mults X d := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hi)
    exact mem_image.mpr ⟨i-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rwa [Nat.sub_add_cancel h1]⟩,by omega⟩
  have hh : (mults X d).card ≤ X/d := card_image_le.trans (Nat.card_multiples ..).le
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp ((card_le_card hsub).trans hh)

lemma divisor_moment {S : Finset ℕ} {X : ℕ} (hs : S ⊆ Icc 1 X)
    (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    (∑ n ∈ S, ∏ p ∈ n.primeFactors, (1 + f p)) ≤
      X * Real.exp (∑ p ∈ Nat.primesLE X, f p / p) := by
  let P := Nat.primesLE X
  let d := fun s : Finset ℕ => ∏ p ∈ s, p
  let g := fun s : Finset ℕ => ∏ p ∈ s, f p
  have hg (s : Finset ℕ) : 0 ≤ g s := prod_nonneg fun p _ => hf p
  have h1 (n : ℕ) (hn : n ∈ S) :
      (∏ p ∈ n.primeFactors, (1+f p)) ≤ ∑ s ∈ P.powerset, if d s ∣ n then g s else 0 := by
    rw [prod_one_add,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro s h
      have hsub := mem_powerset.mp h
      refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans ?_),
        (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)⟩
      exact fun p hp => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (hs hn)).2,Nat.prime_of_mem_primeFactors hp⟩
    · exact fun s _ _ => hg s
  have h2 : (∏ p ∈ P, (1+f p/p)) ≤ Real.exp (∑ p ∈ P, f p / p) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (by positivity)))
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  refine (sum_le_sum h1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro s hs'
  have hd : 0 < d s := prod_pos fun _ hp =>
    (Nat.mem_primesLE.mp (mem_powerset.mp hs' hp)).2.pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_div_distrib,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right (multiples_le hs hd) (hg s)).trans_eq
    (by unfold g d; ring)
#print axioms divisor_moment

end OMA.A277312
