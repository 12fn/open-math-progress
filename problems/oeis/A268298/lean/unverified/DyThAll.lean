import DyThOdd
open Finset OMA.S_oeis_a268298
namespace A268298

theorem dy_three_all {p r : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp5 : 5 ≤ p)
    (he : a (p*2^r)=1) :
    5 ≤ r ∧ 2^r < 24*p ∧ 3*p ≤ 2^r+1 ∧ exactTwo (3*(p:ℤ)-1) ((r-1)/2) := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^r := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  have hl : 2^r < 24*p := lt_of_not_ge fun h => prime_dyad hp h he
  obtain ⟨s,hs⟩ : ∃ s, r=2*s ∨ r=2*s+1 := ⟨r/2,by omega⟩
  rcases hs with h|h <;> subst r
  · obtain ⟨hs,_,_,hh⟩ := dy_den_class hp hp5 he
    rcases hh with h|h|h
    · have := h.1;omega
    · rw [show (2*s-1)/2=s-1 by omega]
      exact ⟨by omega,hl,Nat.le_succ_of_le h.2.1,h.2.2⟩
    have := h.1;omega
  by_cases hs : 2 ≤ s
  · rw [show (2*s+1-1)/2=s by omega]
    exact ⟨by omega,hl,dy_odd_den hp hp8 (by omega) hs h3 he⟩
  interval_cases s
  · exact (double_prime hp hp5 (by simpa [mul_comm] using he)).elim
  have h := dy_odd_bound hp (by decide : 2 ≤ 2*1+1) h3 he
  obtain ⟨k,hk⟩ := (checked_prefix (by positivity) (by norm_num at h ⊢;omega : p*2^(2*1+1) ≤ 1000)).mp he
  have hd : 2 ∣ 3^k := hk ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2*1+1≠0)) p
  exact ((by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)).elim
