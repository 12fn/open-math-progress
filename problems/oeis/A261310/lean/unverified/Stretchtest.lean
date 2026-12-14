import Loose
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def shortIndex (b n : ℕ) (A : ℕ → Prop) (L : ℕ) :=
  ∀ u t, b < u → u ≤ t → t ≤ n →
    (∀ i, u ≤ i → i < t → 1 < g i → A i) → J t < J u + L

theorem shortIndex.bound {b n L : ℕ} {A : ℕ → Prop} (h : shortIndex b n A L)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (E : Finset ℕ) (he : ∀ i ∈ E, u ≤ i ∧ i < t)
    (ha : ∀ i, u ≤ i → i < t → 1 < g i → i ∉ E → A i) :
    J t < J u + L*(E.card+1) := by
  induction hcE : E.card using Nat.strong_induction_on generalizing E t with
  | h c ih =>
    by_cases hn : E.Nonempty
    · let j := E.max' hn
      have hj : j ∈ E := max'_mem _ _
      obtain ⟨huj,hjt⟩ := he j hj
      have hv : J t < J (j+1)+L := by
        apply h _ _ (by omega) hjt ht
        intro i hi hit hg
        exact ha i (by omega) hit hg (fun hi' => by
          have hhi : i ≤ j := le_max' _ _ hi'
          omega)
      have hc := card_erase_of_mem hj
      have hpos := card_pos.mpr hn
      have hh := ih (E.erase j).card (by omega) huj (by omega) (E.erase j)
        (fun i hi => by
          have hi' : i ∈ E := mem_of_mem_erase hi
          have hhi : i ≤ j := le_max' _ _ hi'
          exact ⟨(he i hi').1,lt_of_le_of_ne hhi (mem_erase.mp hi).1⟩)
        (fun i hi hij hg hi' => ha i hi (hij.trans hjt) hg
          (fun he' => hi' (mem_erase.mpr ⟨hij.ne,he'⟩))) rfl
      rw [show (E.erase j).card+1=c by omega] at hh
      rw [Nat.mul_succ]
      rw [J.eq_2 j] at hv
      split at hv <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hcE
      subst c
      simpa using h u t hu hut ht (fun i hi hit hg => ha i hi hit hg (fun hv => hn ⟨i,hv⟩))


def PrimeStretch (b n z : ℕ) : Prop :=
  ∃ u t, b < u ∧ u ≤ t ∧ t ≤ n ∧ J u + 2^z ≤ J t ∧
    ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n (2^(2*z)) i

theorem Cycle.no_stretch {b n z : ℕ} (h : Cycle b n) (hz : 2 ≤ z) (hn : ¬ PrimeStretch b n z) :
    K b n + 1 ≤ 2^z*((loose b n (2^(2*z))).card+1) := by
  let w : ℕ := 2^(2*z)
  have hw : 10 ≤ w := le_trans (by decide : 10 ≤ (2:ℕ)^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hshort : shortIndex b n (closePrime b n w) (2^z) := by
    intro u t hu hut ht hf
    exact lt_of_not_ge fun hv => hn ⟨u,t,hu,hut,ht,hv,hf⟩
  have hh := hshort.bound (show b < b+1 by omega) h.lt le_rfl (loose b n w)
    (fun _ hi => (mem_events.mp (mem_filter.mp hi).1).1)
    (fun _ h1 h2 h3 h4 => h.close_prime hw (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩) h4)
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K w at *
  omega

end ZeroSpacing

