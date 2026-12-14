import Aextend
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Independent.union_far {A S : Finset ℕ} {B : ℕ}
    (ha : Independent A) (hs : Independent S)
    (hu : ∀ p ∈ A, p ≤ B) (hf : ∀ p ∈ S, Beyond B p) :
    Independent (A ∪ S) ∧ mass (A ∪ S) = mass A + mass S := by
  have hb : B ≤ (B+2)^2 := by nlinarith
  have hd : Disjoint A S := disjoint_left.mpr fun p hp hq =>
    (hf p hq).1.not_ge ((hu p hp).trans hb)
  refine ⟨?_,sum_union hd⟩
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hpr,h⟩ := ha p hp
    refine ⟨hpr,fun hw => ?_⟩
    obtain ⟨k,hk,he,hkA⟩ := h hw
    refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
    intro q hq hmem
    rcases mem_union.mp hmem with hm | hm
    · exact disjoint_left.mp hkA hq hm
    · have h1 := (Nat.le_of_mem_primeFactors hq).trans (hk.le.trans
        (Nat.pow_le_pow_left ((hu p hp).trans (Nat.le_add_right B 2)) _))
      exact (hf q hm).1.not_ge h1
  · obtain ⟨hpr,h⟩ := hs p hp
    refine ⟨hpr,fun hw => ?_⟩
    obtain ⟨k,hk,he,hkS⟩ := h hw
    refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
    intro q hq hmem
    rcases mem_union.mp hmem with hm | hm
    · have hr := (hf p hp).2.2 k hk he
      exact (hr.2.2.2.2.2 q (hu q hm) (Nat.prime_of_mem_primeFactors hq)).2
        (Nat.dvd_of_mem_primeFactors hq)
    · exact disjoint_left.mp hkS hq hm

theorem Independent.extend {A : Finset ℕ} (ha : Independent A) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, A ⊆ S ∧ Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n) ∧ target n + mass A < mass S := by
  let B := A.sup id
  filter_upwards [more_independent B,cutoff_top.eventually (eventually_ge_atTop (A.sup scale))]
    with n h hT
  obtain ⟨s,hs,hp,hm⟩ := h
  obtain ⟨hi,hadd⟩ := ha.union_far hs (B := B)
    (fun p hp => le_sup (f := id) hp) (fun p h => (hp p h).2)
  refine ⟨A ∪ s,subset_union_left,hi,?_,by linarith only [hm,hadd]⟩
  intro p h
  rcases mem_union.mp h with h | h
  · exact (le_sup (f := scale) h).trans hT
  · exact (hp p h).1

theorem lower_shift (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n) ∧ target n + C < mass S := by
  obtain ⟨A,ha,hA⟩ := independent_unbounded C
  filter_upwards [ha.extend] with n hh
  obtain ⟨s,_,hi,hp,hm⟩ := hh
  exact ⟨s,hi,hp,by linarith only [hm,hA]⟩

#print axioms lower_shift
