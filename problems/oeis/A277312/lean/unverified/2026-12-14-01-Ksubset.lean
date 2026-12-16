import Kpool
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def parcel (S : Finset ℕ) := ∏ q ∈ S, q
def parcelN : ℕ := 10000

lemma parcel_dvd {k : ℕ} {S : Finset ℕ} (h : S ⊆ k.primeFactors) : parcel S ∣ k :=
  (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd k)

lemma parcel_power {R k : ℕ} {S : Finset ℕ} (h : S.card = parcelN)
    (he : ∀ q ∈ S, q^(R/1000) ≤ k) : (parcel S)^(R/1000) ≤ k^parcelN := by
  rw [parcel,← prod_pow,← h]
  exact prod_le_pow_card S (fun q => q^(R/1000)) k he

lemma parcel_rich {R k : ℕ} {f : ℕ → ℕ} {S : Finset ℕ} (hf : Assignment k f) (ho : Odd k)
    (hS : S ⊆ k.primeFactors) (h : S.card = parcelN)
    (he : ∀ q ∈ S, R ≤ 100*(assigned k f q).card) :
    100*R ≤ (carmichael (parcel S)).primeFactors.card := by
  have hp : 0 < parcel S := prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hS hq)).pos
  have hh : S.biUnion (assigned k f) ⊆ (carmichael (parcel S)).primeFactors := by
    intro l hl
    obtain ⟨q,hq,hl⟩ := mem_biUnion.mp hl
    have hpr := Nat.prime_of_mem_primeFactors (hS hq)
    have h2 : q ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors (hS hq)
      rw [Nat.odd_iff] at ho
      omega
    have hd : q ∣ parcel S := dvd_prod_of_mem id hq
    have hl' := hf.sub (hS hq) hl
    rw [← lam_prime hpr h2] at hl'
    exact Nat.primeFactors_mono (carmichael_dvd hd) (lam_pos hp).ne' hl'
  have hdis : (↑S : Set ℕ).PairwiseDisjoint (assigned k f) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun l ha hb =>
      hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have h1 := sum_le_sum he
  rw [sum_const,smul_eq_mul,h,← mul_sum,← card_biUnion hdis] at h1
  exact le_trans (by unfold parcelN at h1; omega : 100*R ≤ (S.biUnion (assigned k f)).card)
    (card_le_card hh)

def RichPool (R k : ℕ) (U : Finset ℕ) := U ⊆ k.primeFactors ∧ U.card = R/1000 ∧
  ∀ S ⊆ U, S.card = parcelN → (parcel S)^(R/1000) ≤ k^parcelN ∧
    100*R ≤ (carmichael (parcel S)).primeFactors.card

theorem rich_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∃ U, RichPool R k U := by
  apply (shift_cap.and ((omega_normal one_pos).and
    (gap_many_primes (ε:=1/4) (by norm_num)))).imp
  filter_upwards [eventually_ge_atTop 1000,cutoff_size] with R hr hL p hp hs hh k hk he
  have h2 := (level_ge R).trans_lt (scale_prime hs (by omega))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  obtain ⟨f,hf⟩ := assign_exists hsq ho
  obtain ⟨h1,h2'⟩ := hL p hs
  have h3 : k.primeFactors.card ≤ 10*R := by
    have hl := (abs_le.mp (hh.2.1 k hk he)).2
    exact_mod_cast (show (k.primeFactors.card:ℝ) ≤ 10*R by linarith)
  have h4 : R^2 ≤ 4*(carmichael k).primeFactors.card := by
    have hl := hh.2.2 k hk he
    rw [show k-p = carmichael k by omega] at hl
    exact_mod_cast (show (R:ℝ)^2 ≤ 4*(carmichael k).primeFactors.card by
      linarith only [hl,pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2])
  obtain ⟨U,hU,hc,hgood⟩ := select_strong hr (by omega : 0 < k)
    (strong_count (by omega : 0 < R) hf h3 h4 (hh.1 k hk he))
  exact ⟨U,hU,hc,fun S hS hn => ⟨parcel_power hn (fun q hq => (hgood q (hS hq)).1),
    parcel_rich hf ho (hS.trans hU) hn (fun q hq => (hgood q (hS hq)).2)⟩⟩
#print axioms rich_regular

end OMA.A277312
