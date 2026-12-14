import SoloInterval
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo_size (hs : ChosenSlot b n t p q r (p^k) D) (hd : D < r)
    (hi : i ∈ events b n) (h1 : t < i) (h2 : i ≤ t+D) :
    g i ≤ max q (p^k) := by
  have := f.order.2
  have hw := f.regular hs (hd.trans_le (Nat.le_mul_of_pos_left r (by omega))) hi h1 h2
  rcases hw with h|⟨w,hw,h|h⟩
  · exact h.2.trans (le_max_right _ _)
  · have hq : q ∣ g i := ⟨w,h⟩
    have he : w=1 := by
      by_contra hn
      exact f.no_mix_start hs.common hs.base hi h1 (by omega) (h.symm ▸ hw.mult hn q) hq
    rw [h,he,mul_one]
    exact le_max_left _ _
  exact (f.interior hs.common.2.2 h1 (by omega) ⟨w,h⟩).elim

theorem tiny_power : ∃ k, 7 ≤ p^k ∧ p^k ≤ max q 9 := by
  by_cases hp : 7 ≤ p
  · exact ⟨1,by simpa using hp,by rw [pow_one];exact f.pq.le.trans (le_max_left ..)⟩
  obtain ⟨ha,hb⟩ := f.primes.1
  have := f.order.1
  have hh : p=3 := by
    interval_cases p <;> first | rfl | revert ha;decide | revert hb;decide
  exact ⟨2,by rw [hh];decide,by rw [hh];omega⟩

theorem ratio_tight : r ≤ 6*q ∨ (q=7 ∧ r ≤ 48) := by
  by_cases hr : r ≤ 6*q
  · exact .inl hr
  have hq := f.order.2
  obtain ⟨k,hk,hk'⟩ := f.tiny_power
  obtain ⟨t,hs,ht,hn⟩ := f.solo (F:=5) (G:=0) hk (by decide)
    (by omega : 6*q ≤ (5+1)*q) (by omega)
    (by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hl := f.primes.2.2.1.one_lt
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have hd := hs.common.2.2
  have h1 := f.forced (by omega) ht (by omega) hd
  have h2 := f.forced (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega) hl f.primes.2.2.2 h1 h2
  have h4 := f.away (by omega : b ≤ t) (by omega : t < t+r) (by omega)
    (fun _ hi hj _ => f.interior hd hi hj)
  have hh := drift_card (p:=max q 9) (by omega : t+1 ≤ t+r) (by
    intro i hi hj hg
    have he : i ∈ events b n := mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩
    exact (f.solo_size hs (by omega) he hi (f.interior_span hd hs.base he hi hj)).trans
      (max_le (le_max_left _ _) hk'))
  have := Nat.mul_le_mul_right (max q 9-1) (show J (t+r)-J (t+1) ≤ 6 by omega)
  have ho : ¬2 ∣ q := fun h => absurd (f.primes.2.1.2.of_dvd_left h) (by decide)
  omega

theorem ratio_seven : r ≤ 7*q := by have := f.ratio_tight;omega
end TrioCycle
end ZeroSpacing

