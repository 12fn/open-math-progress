import Aband
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def weightOn (S : ℕ → Prop) (p : ℕ) : ℝ :=
  if p.Prime ∧ S p then 1 / (p:ℝ) else 0

lemma Regular.pick {P : ℕ → ℕ → Prop} (hP : Regular P) {S : ℕ → Prop}
    (hS : ¬ Summable (weightOn S)) : ∃ p : ℕ, p.Prime ∧ S p ∧ P (scale p) p := by
  classical
  by_contra h
  apply hS
  refine Summable.of_nonneg_of_le (fun p => by unfold weightOn; split <;> positivity) ?_
    hP.summable
  intro p
  unfold weightOn badWeight
  split
  · rename_i hp
    rw [if_pos ⟨hp.1,fun h' => h ⟨p,hp.1,hp.2,h'⟩⟩]
  · split <;> positivity

lemma Regular.progression {P : ℕ → ℕ → Prop} (hP : Regular P)
    {d : ℕ} [NeZero d] {r : ZMod d} (hr : IsUnit r) :
    ∃ p : ℕ, p.Prime ∧ (p:ZMod d) = r ∧ P (scale p) p := by
  apply hP.pick (S := fun p => (p:ZMod d) = r)
  have he : weightOn (fun p => (p:ZMod d) = r) =
      fun p : ℕ => if p.Prime ∧ (p:ZMod d) = r then 1 / (p:ℝ) else 0 := by
    funext p
    unfold weightOn
    split <;> simp_all
  rw [he]
  exact not_summable_prime_recip_mod hr

theorem band_in_progression (a B j N : ℕ) {d : ℕ} [NeZero d]
    {r : ZMod d} (hr : IsUnit r) : ∃ p > N, p.Prime ∧ (p:ZMod d) = r ∧
    ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  obtain ⟨p,hpr,hres,hp,_,hw⟩ := (band_regular a B j N).progression hr
  exact ⟨p,hp,hpr,hres,hw⟩

def escapes (a B j p : ℕ) :=
  ¬ ∃ k < p^2, k - carmichael k = p ∧ Band a B j p k

lemma main_of_divergence (a B j : ℕ) (h : ¬ Summable (weightOn (escapes a B j))) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  obtain ⟨p,hpr,hne,hp,_,hk⟩ := (band_regular a B j (N+2)).pick h
  have himg := index_of_clean hpr (by omega) (fun k h he => hne ⟨k,h,he,hk k h he⟩)
  have hu : p ≤ N := hN himg
  omega

#print axioms band_in_progression
#print axioms main_of_divergence
