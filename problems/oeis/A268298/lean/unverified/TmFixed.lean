import TmRows
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_card (M : ℕ) : (tmTerms M).card ≤ M.divisors.card := by
  have he : M.divisorsAntidiagonal.card=M.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n:=M) (fun _ _ => (1:ℕ)))
  rw [←he]
  exact card_le_card (erase_subset _ _)

lemma tm_one_count (k m : ℕ) :
    ∀ᶠ M : ℕ in atTop, ¬3 ∣ M → (tmTerms M).card=m → a (3^k*M)≠1 := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  have hh : ∀ i : ℕ, ∃ r : TmRow k m, i≤r.Q := by
    intro i
    obtain ⟨M,hM,h3,hm,he⟩ := hf (i*i+3^(k+1)+1)
    have h0 : 0<3^k := by positivity
    have h1 := tm_three k
    refine ⟨⟨M,by omega,h3,he,(equivFinOfCardEq hm).symm⟩,?_⟩
    exact Nat.le_sqrt.mpr (le_trans (by omega : i*i≤M) (Nat.le_mul_of_pos_left _ (by positivity)))
  choose r hr using hh
  exact tm_no_seq r (tendsto_atTop_mono hr tendsto_id)

theorem fixed_exponent_bounded_divisors (k B : ℕ) :
    ∀ᶠ M : ℕ in atTop, ¬3 ∣ M → M.divisors.card≤B → a (3^k*M)≠1 := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ m ∈ Finset.range (B+1), ¬3 ∣ M →
      (tmTerms M).card=m → a (3^k*M)≠1 :=
    (eventually_all_finset _).mpr fun m _ => tm_one_count k m
  filter_upwards [h] with M hM h3 hb
  exact hM _ (mem_range.mpr (Nat.lt_succ_of_le ((tm_card M).trans hb))) h3 rfl
