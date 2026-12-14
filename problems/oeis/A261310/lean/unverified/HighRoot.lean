import SearchSound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure Synced (b n t p q r : ℕ) : Prop where
  base : b ≤ t
  room : t+8*r ≤ prevJump b n n
  pa : Aligned t p (8*r)
  qa : Aligned t q (8*r)
  ra : Aligned t r (8*r)

theorem synchronized_all (f : TrioCycle b n p q r) : ∃ t, Synced b n t p q r := by
  obtain ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,hr,hr'⟩ := f.primes
  let D := 8*r
  let P := higher p D
  let Q := higher q D
  let R := higher r D
  have hD : 0 < D := Nat.mul_pos (by decide) hr.pos
  have h1 : D < P := higher_gt hp.one_lt D
  have h2 : D < Q := higher_gt hq.one_lt D
  have h3 : D < R := higher_gt hr.one_lt D
  have hm : 0 < P*Q*R := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hc : (P*Q*R).Coprime 10 := ((hp'.pow_left _).mul_left (hq'.pow_left _)).mul_left
    (hr'.pow_left _)
  obtain ⟨t,ht,ht',hd⟩ := X_root b hm hc
  have hw := f.finite_box
  have hu : D ≤ 2016 := by unfold D;omega
  have hv : P*Q*R ≤ 2^160 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (higher_le p hD) (higher_le q hD))
      (higher_le r hD)).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hw.1)
      (Nat.mul_le_mul hu hw.2.1)) (Nat.mul_le_mul hu (show r ≤ 252 by omega))).trans
    decide
  have := f.duration
  refine ⟨t,ht,by omega,?_,?_,?_⟩
  · exact aligned_power hp' ((dvd_mul_of_dvd_left (dvd_mul_right P Q) R).trans hd) h1
  · exact aligned_power hq' ((dvd_mul_of_dvd_left (dvd_mul_left Q P) R).trans hd) h2
  exact aligned_power hr' ((dvd_mul_left R (P*Q)).trans hd) h3

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem sync_dvd (hs : Synced b n t p q r) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+8*r) : g i ∣ i-t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro x a hx hd
  by_cases he : a=0
  · simp [he]
  have hh := hd.trans (size_X i)
  rcases f.letter hi hx ((dvd_pow_self _ he).trans hd) with h|h|h <;> subst x
  · exact hs.pa _ h1 h2 _ hh
  · exact hs.qa _ h1 h2 _ hh
  exact hs.ra _ h1 h2 _ hh

theorem advance_slot (hu : b ≤ u) (hn : u < prevJump b n n) :
    ∃ i ∈ events b n, u < i ∧ i ≤ u+r ∧ C i=C (u+1) ∧
      ∀ a, a.Prime → a ∣ g i → a ∈ [p,q,r] ∧ i-u ≤ a ∧ 3 ≤ a := by
  obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (by omega : b < u+1) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  obtain ⟨hl,hr⟩ := (mem_events.mp hi).1
  refine ⟨i,hi,h1,by omega,?_,?_⟩
  · have he := (f.chain.previous_candidate hl hr.le).2
    rw [prev_restrict h1 h2] at he
    exact he.symm.trans (f.chain.previous_candidate (by omega : b < u+1) (by omega)).2
  intro a ha hd
  have he := f.letter hi ha hd
  have := f.order.1
  have := f.pq
  have := f.qr
  have := f.chain.after_event hi ha hd
  exact ⟨by simpa using he,by omega,by omega⟩
end TrioCycle
end ZeroSpacing
