import WindowBound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

theorem prev_after (hi : i ∈ events b n) (hij : i < j) : i ≤ prevJump b n j := by
  induction j,hij using Nat.le_induction with
  | base =>
    obtain ⟨⟨hl,_⟩,hg⟩ := mem_events.mp hi
    unfold prevJump
    rw [previousAt.eq_2,if_pos ⟨hl,hi,hg⟩]
  | succ j hj ih =>
    unfold prevJump at *
    rw [previousAt.eq_2]
    split <;> omega

theorem prev_unique (hi : i ∈ events b n) (hj : j ∈ events b n)
    (he : prevJump b n i=prevJump b n j) : i=j := by
  have h1 : prevJump b n i < i := (previousAt_bound _ (mem_events.mp hi).1.1).2
  have h2 : prevJump b n j < j := (previousAt_bound _ (mem_events.mp hj).1.1).2
  rcases lt_trichotomy i j with h|h|h
  · have := prev_after hi h
    omega
  · exact h
  have := prev_after hj h
  omega

def followers (b n : ℕ) (E : Finset ℕ) :=
    (events b n).filter (fun i => prevJump b n i ∈ insert b E)

theorem follower_count (b n : ℕ) (E : Finset ℕ) : (followers b n E).card ≤ E.card+1 := by
  apply le_trans _ (card_insert_le b E)
  apply card_le_card_of_injOn (prevJump b n)
  · exact fun _ hi => (mem_filter.mp hi).2
  intro i hi j hj h
  exact prev_unique (mem_filter.mp hi).1 (mem_filter.mp hj).1 h

def high_powers (b n D : ℕ) (S : Finset ℕ) :=
  S.biUnion fun p => (events b n).filter fun i => p^(Nat.log p D+1) ∣ g i

theorem high_count (hs : S ⊆ bases b n) (ht : T b n ≤ D) : (high_powers b n D S).card ≤ S.card := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _p ∈ S, (1:ℕ))
  · apply sum_le_sum
    intro p hp
    have ha := (bases_prime (hs hp)).1
    have hb : D < p^(Nat.log p D+1) := Nat.lt_pow_succ_log_self ha.one_lt _
    have hc := (bases_prime (hs hp)).2.pow_left (Nat.log p D+1)
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    have := (mem_events.mp hi).1
    have := (mem_events.mp hj).1
    unfold T at ht
    rcases lt_trichotomy i j with h|h|h
    · have := slot_separation h hc (hx.trans (size_X _)) (hy.trans (size_X _))
      omega
    · exact h
    have := slot_separation h hc (hy.trans (size_X _)) (hx.trans (size_X _))
    omega
  simp

def omissions (b n D : ℕ) (S E : Finset ℕ) := E ∪ followers b n E ∪ high_powers b n D S

theorem omissions_card (hs : S ⊆ bases b n) (ht : T b n ≤ D) :
    (omissions b n D S E).card ≤ 2*E.card+1+S.card := by
  have h1 := card_union_le (E ∪ followers b n E) (high_powers b n D S)
  have := card_union_le E (followers b n E)
  have := follower_count b n E
  have := high_count hs ht
  unfold omissions
  omega

theorem Cycle.paid_pair (h : Cycle b n)
    (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i))
    (hi : i ∈ events b n) (he : i ∉ omissions b n D S E) :
    i ∈ regularTimes b n D ∧ ∃ p ∈ S, usesPrimes (S.erase p) (g i) := by
  simp only [omissions,mem_union,not_or] at he
  have hs := hf i hi he.1.1
  constructor
  · refine mem_sdiff.mpr ⟨hi,?_⟩
    intro hh
    obtain ⟨p,hp,hpi⟩ := mem_biUnion.mp hh
    have hv := (dvd_pow_self p (by omega)).trans (mem_filter.mp hpi).2
    exact he.2 (mem_biUnion.mpr ⟨p,hs p (bases_prime hp).1 hv,hpi⟩)
  have hn : prevJump b n i ∉ insert b E := fun ht => he.1.2 (mem_filter.mpr ⟨hi,ht⟩)
  simp only [mem_insert,not_or] at hn
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hi
  obtain ⟨hp,hd⟩ := h.previous_candidate hl hr.le
  have hj := hp.resolve_left hn.1
  exact ⟨_,hf _ hj hn.2 _ (Nat.minFac_prime (mem_events.mp hj).2.ne') (Nat.minFac_dvd _),
    Word.erase_middle (h.neighbors_coprime hj hd) hs⟩
end ZeroSpacing

