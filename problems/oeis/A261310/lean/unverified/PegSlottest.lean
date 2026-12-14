import Shade
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def CommonSlot (t p q r : ℕ) := p ∣ X t ∧ q ∣ X t ∧ r ∣ X t

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem previous_peg (ht : CommonSlot t p q r) (hu : b ≤ t)
    (hi : i ∈ events b n) (hti : t < i) (hp : p ∣ g i)
    (hq : i ≤ t+F*q) (hr : i ≤ t+G*r) :
    prevJump b n i-t ∈ pegs q r F G := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hlt : prevJump b n i < i := (previousAt_bound _ hl).2
  by_cases he : prevJump b n i ≤ t
  · rw [Nat.sub_eq_zero_of_le he];exact mem_insert_self _ _
  obtain ⟨hc,hw⟩ := f.chain.previous_candidate hl hn.le
  have hj := hc.resolve_left (by omega)
  have ha := f.chain.neighbors_coprime hj hw
  have hm := Nat.minFac_dvd (g (prevJump b n i))
  rw [pegs,mem_insert,mem_union]
  right
  rcases f.least hj with h|h|h <;> rw [h] at hm
  · exact (f.primes.1.1.not_coprime_iff_dvd.mpr hm (ha.of_dvd_left hp)).elim
  · exact .inl (peg_of_dvd (slot_diff f.primes.2.1.2 ht.2.1 (hm.trans (Nat.gcd_dvd_right _ _))
      (by omega)) (by omega) (by omega))
  exact .inr (peg_of_dvd (slot_diff f.primes.2.2.2 ht.2.2 (hm.trans (Nat.gcd_dvd_right _ _))
    (by omega)) (by omega) (by omega))

theorem peg_position (ht : CommonSlot t p q r)
    (hi : i ∈ events b n) (hti : t < i) (hp : p ∣ g i) :
    t+nextOffset p (prevJump b n i-t)=i := by
  have hh := (f.chain.wait_minFac hi).trans (Nat.minFac_le_of_dvd f.primes.1.1.one_lt hp)
  change i-prevJump b n i ≤ p at hh
  have he : prevJump b n i < i := (previousAt_bound _ (mem_events.mp hi).1.1).2
  have hd := slot_diff f.primes.1.2 ht.1 (hp.trans (Nat.gcd_dvd_right _ _)) hti.le
  rw [←exact_offset f.primes.1.1.pos hd (by omega : prevJump b n i-t < i-t) (by omega)]
  omega
end TrioCycle
end ZeroSpacing
#check Nat.Prime.not_coprime_iff_dvd
#check Nat.coprime_self
#check Nat.Prime.dvd_of_dvd_pow
#check Nat.Coprime.dvd_of_dvd_mul_right
#check Nat.dvd_prime_pow
