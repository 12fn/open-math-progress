import SlotChoice
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem fill (ht : b ≤ t) (hd : t+k*r < prevJump b n n) :
    k ≤ J (t+k*r+1)-J (t+1) := by
  obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (show b < t+k*r+1 by omega) hd
  have h3 := f.short_wait hi
  change i-prevJump b n i ≤ r at h3
  by_contra! hh
  have hl : t < prevJump b n i := by
    have := Nat.mul_le_mul_right r (show 1 ≤ k by omega)
    omega
  have hm := (mem_events.mp hi).1
  have hj := (f.chain.previous_candidate hm.1 hm.2.le).1.resolve_left (by omega)
  have hv : prevJump b n i-t ≤ (J (prevJump b n i+1)-J (t+1))*r := by
    apply f.chain.prev_time ht hj hl
    intro j h h' hg
    have := f.least (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩)
    have := f.pq
    have := f.qr
    omega
  have := jmono (show prevJump b n i+1 ≤ t+k*r+1 by omega)
  have hh' := Nat.mul_le_mul_right r (show J (prevJump b n i+1)-J (t+1)+1 ≤ k by omega)
  rw [Nat.succ_mul] at hh'
  omega

theorem wide_word (ht : b ≤ t) (hd : t+k*r < prevJump b n n) :
    ∃ l, Word (C (t+k*r+1)) l ∧ k ≤ l.length ∧
      ∀ x ∈ l, ∃ i ∈ events b n, t < i ∧ i ≤ t+k*r ∧ x=g i := by
  have hh : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  obtain ⟨l,h,hl,he⟩ := f.chain.word_between (by omega : b < t+1)
    (by omega : t+1 ≤ t+k*r+1) (by omega)
  refine ⟨l,h,hl.symm ▸ f.fill ht hd,?_⟩
  intro x hx
  obtain ⟨i,h1,h2,h3,h4⟩ := he x hx
  exact ⟨i,mem_events.mpr ⟨⟨by omega,by omega⟩,h3⟩,h1,by omega,h4⟩

theorem reduced (hs : ChosenSlot b n t p q r (p^k) D) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+D) {x : ℕ} (hx : x.Prime) {a : ℕ}
    (ha : a ≠ 0) (hd : x^a ∣ g i) :
    (x=p ∧ a ≤ k) ∨ (x=q ∧ a=1) ∨ (x=r ∧ a=1) := by
  have ht := hd.trans (size_X i)
  rcases f.letter hi hx ((dvd_pow_self x ha).trans hd) with h|h|h <;> subst x
  · left;refine ⟨rfl,?_⟩
    by_contra! h
    apply hs.small i hi h1 h2
    rw [←pow_succ']
    exact (pow_dvd_pow p h).trans hd
  · right;left;refine ⟨rfl,?_⟩
    by_contra h
    exact hs.mid i h1 h2 ((pow_dvd_pow q (show 2 ≤ a by omega)).trans ht)
  right;right;refine ⟨rfl,?_⟩
  by_contra h
  exact hs.top i h1 h2 ((pow_dvd_pow r (show 2 ≤ a by omega)).trans ht)

end TrioCycle
end ZeroSpacing

