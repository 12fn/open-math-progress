import TwinLetters
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twin_bound (hl : p ≤ p^k) (hk : 6 ≤ p^k) (ha : p^k ≤ q) :
    r ≤ q+2*p^k := by
  by_contra! hr
  obtain ⟨t,hs⟩ := f.twins hk
  have ht := hs.left
  have hn := hs.right
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have hd := hs.common.2.2
  have h1 := f.guarded_fire (by omega) ht (by omega) hd ha hs.before
  have h2 := f.guarded_fire (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1) ha (by simpa using hs.after)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega)
    f.primes.2.2.1.one_lt f.primes.2.2.2 h1 h2
  obtain ⟨l,hrec,hw⟩ := f.chain.full_record (by omega : b < t+1)
    (by omega : t+1 ≤ t+r) (by omega)
  apply h3.not_ge
  rw [←hrec.displacement]
  apply le_trans _ hr.le
  apply hw.light_total f.primes.1.1.one_lt ha
  intro x hx
  obtain ⟨i,hi,hi',hg,rfl⟩ := hrec.mem hx
  exact f.twin_letter hs ha (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩) hi hi'

theorem dichotomy : p=3 ∨ 7 ≤ p := by
  have := f.order.1
  obtain ⟨ha,hb⟩ := f.primes.1
  by_cases h : 7 ≤ p
  · exact .inr h
  left;interval_cases p <;> first | rfl | revert ha;decide | revert hb;decide

theorem nearby (hp : 7 ≤ p) : r ≤ q+2*p := by
  simpa using f.twin_bound (k:=1) (by simp) (by rw [pow_one];omega) (by simpa using f.pq.le)

theorem distance_small (hq : 9 ≤ q) : r ≤ q+2*max p 9 := by
  rcases f.dichotomy with hp|hp
  · have := f.twin_bound (k:=2) (by rw [hp];decide) (by rw [hp];decide) (by rw [hp];omega)
    rw [hp] at this
    omega
  have := f.nearby hp
  omega
end TrioCycle
end ZeroSpacing
