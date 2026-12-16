import Kassign
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma few_big {k J : ℕ} (hk : 0 < k) (hj : 0 < J) :
    (k.primeFactors.filter (fun q => k < q^J)).card < J := by
  by_contra! h
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h
  have hd := (prod_dvd_prod_of_subset S k.primeFactors id (hs.trans (filter_subset _ _))).trans
    (Nat.prod_primeFactors_dvd k)
  have he : (∏ _q ∈ S, k) < ∏ q ∈ S, q^J := prod_lt_prod_of_nonempty
    (fun _ _ => hk) (fun q hq => (mem_filter.mp (hs hq)).2)
    (card_pos.mp (hj.trans_eq hc.symm))
  rw [prod_const,hc,prod_pow] at he
  exact he.not_ge (Nat.pow_le_pow_left (Nat.le_of_dvd hk hd) J)

def strongFactors (R k : ℕ) (f : ℕ → ℕ) :=
  k.primeFactors.filter fun q => R ≤ 100 * (assigned k f q).card

lemma strong_count {R k : ℕ} {f : ℕ → ℕ} (hr : 0 < R) (hf : Assignment k f)
    (hc : k.primeFactors.card ≤ 10*R)
    (hw : R^2 ≤ 4 * (carmichael k).primeFactors.card)
    (hb : ∀ q ∈ k.primeFactors, (q-1).primeFactors.card ≤ 40*R) :
    R/1000 * 2 < (strongFactors R k f).card := by
  let g := fun q => (assigned k f q).card
  let T := strongFactors R k f
  have he : ∑ q ∈ k.primeFactors, 100*g q ≤
      ∑ q ∈ k.primeFactors, (R + if R ≤ 100*g q then 4000*R else 0) := by
    refine sum_le_sum fun q hq => ?_
    have hh : g q ≤ 40*R := (card_le_card (hf.sub hq)).trans (hb q hq)
    split <;> omega
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul] at he
  change 100 * (∑ q ∈ k.primeFactors, (assigned k f q).card) ≤
    k.primeFactors.card * R + T.card * (4000*R) at he
  rw [hf.sum] at he
  by_contra! h
  have h1 : 500 * T.card ≤ R := by unfold T; omega
  nlinarith [Nat.mul_le_mul_right R h1,Nat.mul_le_mul_right R hc]

lemma select_strong {R k : ℕ} {f : ℕ → ℕ} (hr : 1000 ≤ R) (hk : 0 < k)
    (hh : R/1000 * 2 < (strongFactors R k f).card) :
    ∃ U ⊆ k.primeFactors, U.card = R/1000 ∧
      ∀ q ∈ U, q^(R/1000) ≤ k ∧ R ≤ 100 * (assigned k f q).card := by
  let T := strongFactors R k f
  let A := k.primeFactors.filter fun q => k < q^(R/1000)
  have hA : A.card < R/1000 := few_big hk (by omega)
  have hB : T.card ≤ (T \ A).card + A.card := card_le_card_sdiff_add_card
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (show R/1000 ≤ (T \ A).card by
    change R/1000 * 2 < T.card at hh; omega)
  have he (q : ℕ) (hq : q ∈ U) := mem_filter.mp (mem_sdiff.mp (hU hq)).1
  refine ⟨U,fun q hq => (he q hq).1,hc,fun q hq => ⟨?_,(he q hq).2⟩⟩
  exact le_of_not_gt (fun h => (mem_sdiff.mp (hU hq)).2 (mem_filter.mpr ⟨(he q hq).1,h⟩))
#print axioms select_strong

end OMA.A277312
