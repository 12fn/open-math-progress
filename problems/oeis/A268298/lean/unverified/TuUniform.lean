import TuRough
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

theorem prime_uniform {C : ℕ} (hc : 0<C) :
    ∃ A : ℝ, 0<A ∧ ∀ k M : ℕ, ¬3 ∣ M →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1) →
    (S.card:ℝ) ≤ A := by
  have hall : ∀ᶠ A : ℝ in atTop, ∀ d ∈ Finset.Ico 2 (256*C), ∀ k M : ℕ, ¬3 ∣ M →
      (3^(k+1)=d ∨ d.Prime ∧ d∣M) →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1) →
      (S.card:ℝ) ≤ A := by
    rw [eventually_all_finset]
    intro d hd
    obtain ⟨A,_,hA⟩ := tz_uniform hc (Finset.mem_Ico.mp hd).1
    filter_upwards [eventually_ge_atTop A] with B h k M hm hh S hs
    exact (hA k M hm hh S hs).trans h
  obtain ⟨A,hA,hB⟩ := ((eventually_ge_atTop (1:ℝ)).and hall).exists
  refine ⟨A,by linarith,?_⟩
  intro k M h3 S hs
  by_cases ht : 3^(k+1)<256*C
  · exact hB _ (Finset.mem_Ico.mpr ⟨(tm_three k).le,ht⟩) k M h3 (.inl rfl) S hs
  have hm : 0<M := Nat.pos_of_ne_zero (fun h => h3 (by rw [h];simp))
  by_cases hn : M=1
  · subst M
    apply le_trans _ hA
    have hh (p : ℕ) (h : p ∈ S) : p=3 := by
      obtain ⟨hp,_,he⟩ := hs p h
      rw [one_mul] at he
      exact by_contra fun h => prime_cofactor hp h k he
    exact_mod_cast Finset.card_le_one.mpr (fun i hi j hj => (hh i hi).trans (hh j hj).symm)
  by_cases hd : M.minFac<256*C
  · have hv := Nat.minFac_prime hn
    exact hB _ (Finset.mem_Ico.mpr ⟨hv.two_le,hd⟩) k M h3 (.inr ⟨hv,Nat.minFac_dvd M⟩) S hs
  apply le_trans _ hA
  have hh : S.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨h1,h2,h4⟩ := hs p hp
    obtain ⟨h5,h6,h7⟩ := hs q hq
    exact rough_prime_unique hc (by omega) (le_of_not_gt ht) (le_of_not_gt hd) h3 h1 h2 h4 h5 h6 h7
  exact_mod_cast hh
