import NarrowRatio
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def waitSum (l : List ℕ) := (l.map Nat.minFac).sum

@[simp] theorem waitSum_nil : waitSum [] = 0 := rfl
@[simp] theorem waitSum_cons (x : ℕ) (l : List ℕ) : waitSum (x::l) = x.minFac + waitSum l := by
  simp [waitSum]

theorem prev_restrict (hu : u ≤ v) (hv : prevJump b n v < u) :
    prevJump b n v = prevJump b n u := by
  induction v,hu using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    unfold prevJump at hv ⊢
    rw [previousAt.eq_2] at hv ⊢
    split at hv
    · omega
    rename_i hn
    rw [if_neg hn]
    exact ih hv

theorem Cycle.wait_sum {l : List ℕ} (h : Cycle b n) (hu : b < u) (ht : t ≤ n)
    (hr : Records u t l) : prevJump b n t+1 ≤ u+waitSum l := by
  induction hr with
  | start =>
    have hh : prevJump b n u < u := (previousAt_bound _ hu).2
    omega
  | @idle v l hr hg ih =>
    specialize ih (by omega)
    unfold prevJump
    rw [previousAt.eq_2,if_neg (by intro he;have := he.2.2;omega)]
    exact ih
  | @hit v l hr hg ih =>
    specialize ih (by omega)
    have hv := hu.trans_le hr.le
    have he : v ∈ events b n := mem_events.mpr ⟨⟨hv,ht⟩,hg⟩
    have hw := h.wait_minFac he
    change v-prevJump b n v ≤ (g v).minFac at hw
    unfold prevJump
    rw [previousAt.eq_2,if_pos ⟨hv,he,hg⟩,waitSum_cons]
    omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem timed_word (ht : b ≤ t) (hd : t+D < prevJump b n n) :
    ∃ l, Word (C (t+D+1)) l ∧ D < waitSum l+r ∧
      ∀ x ∈ l, ∃ i ∈ events b n, t < i ∧ i ≤ t+D ∧ x=g i := by
  have hh : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  obtain ⟨l,hr,hw⟩ := f.chain.full_record (by omega : b < t+1)
    (by omega : t+1 ≤ t+D+1) (by omega)
  refine ⟨l,hw,?_,?_⟩
  · obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (show b < t+D+1 by omega) hd
    have hv := f.short_wait hi
    change i-prevJump b n i ≤ r at hv
    rw [prev_restrict h1 h2] at hv
    have := f.chain.wait_sum (by omega) (by omega) hr
    omega
  intro x hx
  obtain ⟨i,h1,h2,h3,h4⟩ := hr.mem hx
  exact ⟨i,mem_events.mpr ⟨⟨by omega,by omega⟩,h3⟩,h1,by omega,h4⟩
end TrioCycle
end ZeroSpacing

