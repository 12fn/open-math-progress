import Jcommon
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def earlier (B p h : ℕ) (S : Finset ℕ) :=
  ((Nat.primesLE p).filter (· < p)).filter fun u =>
    B * (p-u) < h ∧ u+h < u^2 ∧
    (u+h).totient = (p+h).totient ∧ carmichael (u+h) = h ∧ S ⊆ (u+h).primeFactors

def HasHistory (R p : ℕ) : Prop :=
  ∃ h ∈ sparseOffsets (1/4) p,
    let L := Real.log (Real.log p)
    |(Real.log p - Real.log h) - L*Real.log L| ≤ 1/4*L*Real.log L ∧
    Squarefree (p+h) ∧ R/1000 ≤ (p+h).primeFactors.card ∧
    ∀ S ⊆ (p+h).primeFactors, S.card = R/1000 →
      peers R ≤ (earlier (peers R) p h S).card

theorem history_regular :
    Regular fun R p => (∃ k < p^2, k - carmichael k = p) → HasHistory R p := by
  apply (neighbors_regular.and ((sparse_mem (ε:=1/4) (by norm_num)).and
    ((gap_normal (ε:=1/4) (by norm_num)).and (omega_normal (ε:=1/2) (by norm_num))))).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs h hW
  obtain ⟨k,hk,he⟩ := hW
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have ht := two_lam_lt (by omega) ho hsq hn
  have hg : k-p = carmichael k := by omega
  have heq : p+(k-p) = k := by omega
  refine ⟨k-p,h.2.1 k hk he,h.2.2.1 k hk he,?_⟩
  rw [heq]
  refine ⟨hsq,?_,?_⟩
  · have hl := (mass_compare hr hs).1
    have h1 := (abs_le.mp (h.2.2.2 k hk he)).1
    have hc : R ≤ 2 * k.primeFactors.card := by
      exact_mod_cast (show (R:ℝ) ≤ 2 * (k.primeFactors.card:ℝ) by linarith)
    omega
  · intro S hS hc
    refine (h.1 k hk he S hS hc).trans (card_le_card ?_)
    intro u hu
    obtain ⟨hu,hu',hb,hv,hφ,hLam,hh⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu'⟩,?_⟩
    rw [heq,hg]
    exact ⟨hb,hv,hφ,hLam,hh⟩

theorem main_of_history
    (h : ¬ Summable (weightOn fun p => ¬ HasHistory (scale p) p)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := witness_if_finite hf
  obtain ⟨p,hpr,hh,hc,ha⟩ := (history_regular.and (band_regular 0 0 0 N)).pick h
  exact hh (hc (hN p ha.1 hpr))
#print axioms main_of_history

end OMA.A277312
