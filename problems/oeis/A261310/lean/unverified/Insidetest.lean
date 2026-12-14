import EarlyCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

structure Inside (b n : ℕ) : Prop where
  lt : b < n
  cover : ∃ a z, Cycle a z ∧ a ≤ b ∧ n ≤ z

theorem Cycle.toInside (h : Cycle b n) : Inside b n := ⟨h.lt,b,n,h,le_rfl,le_rfl⟩

theorem nested_events {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (hi : i ∈ events b n) :
    i ∈ events a z := by
  obtain ⟨⟨h,h'⟩,hg⟩ := mem_events.mp hi
  exact mem_events.mpr ⟨⟨ha.trans_lt h,h'.trans_le hz⟩,hg⟩

theorem nested_prev {a z : ℕ} (ha : a ≤ b) (hz : n ≤ z) (ht : b < t) :
    prevJump a z t ≤ prevJump b n t ∨ n < t := by
  by_cases hn : n < t
  · exact .inr hn
  left
  unfold prevJump
  induction t,ht using Nat.le_induction with
  | base =>
    rw [previousAt_base _ le_rfl]
    have := (previousAt_bound (events a z) (show a < b+1 by omega)).2
    exact Nat.le_of_lt_succ this
  | succ t ht ih =>
    rw [previousAt.eq_2,previousAt.eq_2]
    by_cases he : 1 < g t
    · have h : t ∈ events b n := mem_events.mpr ⟨⟨ht,by omega⟩,he⟩
      rw [if_pos ⟨ha.trans_lt ht,nested_events ha hz h,he⟩,if_pos ⟨ht,h,he⟩]
    rw [if_neg (by intro h;exact he h.2.2),if_neg (by intro h;exact he h.2.2)]
    exact ih (by omega)

namespace Inside
variable (h : Inside b n)
include h

theorem wait_minFac (hi : i ∈ events b n) : gapTime b n i ≤ (g i).minFac := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  obtain ⟨hl,hr⟩ := (mem_events.mp hi).1
  have hx := (nested_prev ha hz hl).resolve_right (by omega)
  exact (Nat.sub_le_sub_left hx i).trans (H.wait_minFac (nested_events ha hz hi))

theorem shift_single (ht : b < t) (hn : t < n) : C t=C (t+1)+10*(g t-1) := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  exact H.shift_single (ha.trans_lt ht) (hn.trans_le hz)

theorem shift_candidate (hi : b < i) (hij : i ≤ j) (hj : j ≤ n) :
    C i=C j+10*drift i j := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  exact H.shift_candidate (ha.trans_lt hi) hij (hj.trans hz)

theorem neighbors_coprime (hi : i ∈ events b n) (he : C (i+1)=C j) :
    (g j).Coprime (g i) := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  exact H.neighbors_coprime (nested_events ha hz hi) he

theorem two_primes {S : Finset ℕ} (hs : S.card ≤ 2) : shortRuns b n (usesPrimes S) 7 := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  intro u t hu hut ht
  exact H.two_primes hs u t (ha.trans_lt hu) hut (ht.trans hz)

theorem full_record (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Records u t l ∧ Word (C t) l := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  exact H.full_record (ha.trans_lt hu) ht (hi.trans hz)

theorem word_between (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  obtain ⟨a,z,H,ha,hz⟩ := h.cover
  exact H.word_between (ha.trans_lt hu) ht (hi.trans hz)


theorem previous_candidate {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    (prevJump b n t = b ∨ prevJump b n t ∈ events b n) ∧
    C (prevJump b n t+1) = C t := by
  unfold prevJump
  induction t,ht using Nat.le_induction with
  | base => rw [previousAt_base _ le_rfl];exact ⟨.inl rfl,rfl⟩
  | succ t ht ih =>
    rw [previousAt.eq_2]
    split
    · rename_i he
      exact ⟨.inr he.2.1,rfl⟩
    · rename_i he
      have hg : g t=1 := by
        have := g_positive t
        by_contra! hne
        have hh : 1 < g t := by omega
        exact he ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hh⟩,hh⟩
      specialize ih (by omega)
      have hc := h.shift_single ht hn
      rw [hg] at hc
      exact ⟨ih.1,ih.2.trans (by omega)⟩
end Inside
theorem Nearest.interval (w : Nearest b n i j k) (h : Inside b n) :
    drift (i+1) k=g j-1 := by
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have h₁ := (h.previous_candidate (mem_events.mp w.mid).1.1 (by omega)).2
  have h₂ := (h.previous_candidate (mem_events.mp w.last).1.1 hn.le).2
  rw [w.first] at h₁
  rw [w.later] at h₂
  have h₃ := h.shift_single (mem_events.mp w.mid).1.1 (by omega)
  have := h.shift_candidate (i:=i+1) (by omega) (show i+1≤k by omega) hn.le
  omega
end ZeroSpacing

