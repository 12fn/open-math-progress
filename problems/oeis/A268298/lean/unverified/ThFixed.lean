import ThRows
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_one_count {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∀ᶠ M : ℕ in atTop, ¬3 ∣ M → p∣M → (tmTerms M).card=m → ∀ k, a (3^k*M)≠1 := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  have hh : ∀ i : ℕ, ∃ k, ∃ r : TmRow k m, p∣r.M ∧ i≤r.Q := by
    intro i
    obtain ⟨M,hM,h3,hd,hm,k,he⟩ := hf (i*i+2)
    refine ⟨k,⟨M,by omega,h3,he,(equivFinOfCardEq hm).symm⟩,hd,?_⟩
    exact Nat.le_sqrt.mpr (le_trans (by omega : i*i≤M) (Nat.le_mul_of_pos_left _ (by positivity)))
  choose k r hr using hh
  exact th_no_seq r hp (fun i => (hr i).1) (tendsto_atTop_mono (fun i => (hr i).2) tendsto_id)

theorem variable_prime_divisor {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∀ᶠ M : ℕ in atTop, ¬3 ∣ M → p∣M → M.divisors.card≤B → ∀ k, a (3^k*M)≠1 := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ m ∈ Finset.range (B+1), ¬3 ∣ M → p∣M →
      (tmTerms M).card=m → ∀ k, a (3^k*M)≠1 :=
    (eventually_all_finset _).mpr fun m _ => th_one_count hp m
  filter_upwards [h] with M hM h3 hd hb
  exact hM _ (mem_range.mpr (Nat.lt_succ_of_le ((tm_card M).trans hb))) h3 hd rfl

theorem variable_min_fac (B C : ℕ) :
    ∀ᶠ M : ℕ in atTop, ¬3 ∣ M → M.minFac≤C → M.divisors.card≤B → ∀ k, a (3^k*M)≠1 := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ p ∈ Finset.range (C+1), p.Prime → ¬3 ∣ M → p∣M →
      M.divisors.card≤B → ∀ k, a (3^k*M)≠1 := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : p.Prime
    · exact (variable_prime_divisor hp B).mono fun M hm _ => hm
    simp [hp]
  filter_upwards [h,eventually_gt_atTop 1] with M hM h1 h3 hf
  exact hM M.minFac (mem_range.mpr (Nat.lt_succ_of_le hf)) (Nat.minFac_prime h1.ne') h3
    (Nat.minFac_dvd M)
