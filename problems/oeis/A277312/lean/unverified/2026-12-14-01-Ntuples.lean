import Nlower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tuple_insert (t : ℕ) {n r : ℕ} (hn : 0 < n) (hr : r.Prime) :
    (Nat.finMulAntidiag t (r*n)).card ≤ t * (Nat.finMulAntidiag t n).card := by
  let F := fun x : Fin t × (Fin t → ℕ) => Function.update x.2 x.1 (r*x.2 x.1)
  have hs : Nat.finMulAntidiag t (r*n) ⊆
      (univ ×ˢ Nat.finMulAntidiag t n).image F := by
    intro f hf
    have he := (Nat.mem_finMulAntidiag.mp hf).1
    have hd : r ∣ ∏ i, f i := he.symm ▸ dvd_mul_right ..
    obtain ⟨i,hi,hri⟩ := (hr.prime.dvd_finsetProd_iff f).mp hd
    let g := Function.update f i (f i/r)
    have hg : g ∈ Nat.finMulAntidiag t n := by
      refine Nat.mem_finMulAntidiag.mpr ⟨?_,hn.ne'⟩
      unfold g
      rw [prod_update_of_mem hi]
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [← mul_assoc,Nat.mul_div_cancel' hri,← he]
      exact (prod_eq_mul_prod_sdiff_singleton i f (fun h => (h hi).elim)).symm
    refine mem_image.mpr ⟨(i,g),mem_product.mpr ⟨hi,hg⟩,?_⟩
    simp [F,g,Nat.mul_div_cancel' hri]
  exact (card_le_card hs).trans (card_image_le.trans (by simp [card_product]))

lemma tuple_count (t n : ℕ) (hn : 0 < n) :
    (Nat.finMulAntidiag t n).card ≤ t ^ (cardFactors n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1,Nat.finMulAntidiag_one]
    have hp := Nat.minFac_prime h1
    obtain ⟨m,hm⟩ := Nat.minFac_dvd n
    have h0 : 0 < m := Nat.pos_of_dvd_of_pos (hm ▸ dvd_mul_left .. : m ∣ n) hn
    have hlt : m < n := by nlinarith [hp.one_lt]
    have hh := ih m hlt h0
    conv_lhs => rw [hm]
    refine (tuple_insert t h0 hp).trans ((Nat.mul_le_mul_left _ hh).trans ?_)
    rw [hm,cardFactors_mul hp.ne_zero h0.ne',cardFactors_apply (n:=n.minFac),Nat.primeFactorsList_prime hp,
      List.length_singleton,pow_add,pow_one]
#print axioms tuple_count
end OMA.A277312
