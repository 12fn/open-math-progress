import ThreeClock
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem Cycle.prev_time (h : Cycle b n) (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → (g j).minFac ≤ q) :
    i-u ≤ (J (i+1)-J (u+1))*q := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
    obtain ⟨v,hv,hvi,hJ,_,hvcase,hw⟩ := h.previous hl hr.le
    specialize hw _ (Nat.minFac_prime hg.ne').one_lt
      ((Nat.minFac_dvd _).trans (jump_coords.mp (dvd_refl (g i))).2)
    have hm := hf i hui le_rfl hg
    have hju := jmono (show u+1 ≤ i from hui)
    rw [J.eq_2 i,if_pos hg,show J i+1-J (u+1)=J i-J (u+1)+1 by omega,Nat.succ_mul]
    by_cases hvu : v ≤ u+1
    · omega
    rcases hvcase with hvcase|⟨j,hj,hg',rfl⟩
    · omega
    have hj' : j ∈ events b n := mem_events.mpr ⟨⟨hj,by omega⟩,hg'⟩
    have := ih j (by omega) hj' (by omega) (fun x hx hy => hf x hx (by omega))
    rw [hJ] at this
    omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem away (hu : b ≤ u) (hut : u < t) (ht : t ≤ n)
    (hf : ∀ j, u < j → j < t → 1 < g j → ¬ r ∣ g j) :
    J t < J (u+1)+7 := by
  apply f.chain.two_primes (S:={p,q}) (by have := card_insert_le p ({q}:Finset ℕ);simp at this;omega)
    _ _ (by omega) hut ht
  intro i hi hit hg a ha hd
  rcases f.letter (mem_events.mpr ⟨⟨by omega,hit.trans_le ht⟩,hg⟩) ha hd with h|h|rfl
  · simp [h]
  · simp [h]
  exact (hf i hi hit hg hd).elim

theorem away_span (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → ¬ r ∣ g j) :
    i ≤ u+6*q := by
  have hn := (mem_events.mp hi).1.2
  have hm := f.away hu (show u < i+1 by omega) hn (fun j hj h => hf j hj (by omega))
  have he := Nat.mul_le_mul_right q (show J (i+1)-J (u+1) ≤ 6 by omega)
  suffices i-u ≤ (J (i+1)-J (u+1))*q by omega
  apply f.chain.prev_time hu hi hui
  intro j hj hji hg
  have hh := f.least (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩)
  have hh' : (g j).minFac ≠ r := by
    intro he
    exact hf j hj hji hg (he ▸ Nat.minFac_dvd _)
  have := f.pq
  omega
end TrioCycle
end ZeroSpacing

