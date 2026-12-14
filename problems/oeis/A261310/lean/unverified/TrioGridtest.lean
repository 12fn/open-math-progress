import StripeLength
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem power_coeff (hp : p.Prime) (hd : i ∣ p^k) : Stripe.Coeff p (p^k) i := by
  have hh := pow_pos hp.pos k
  refine ⟨Nat.pos_of_dvd_of_pos hd hh,Nat.le_of_dvd hh hd,?_⟩
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases ha : a=0
  · left;simp [ha]
  exact .inr (dvd_pow_self p ha)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem regular (hs : ChosenSlot b n t p q r (p^k) D) (hd : D < q*r)
    (hi : i ∈ events b n) (h1 : t < i) (h2 : i ≤ t+D) :
    Stripe.Regular p q r (p^k) (g i) := by
  have hnr := no_product hs.common.2.1 hs.common.2.2 f.coprimes.2.2 h1 h2 hd
  have aux (w : ℕ) (hq : q ∣ g i → q ∣ w) (hr : r ∣ g i → r ∣ w) : g i ∣ w*p^k := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx ha
    by_cases he : a=0
    · simp [he]
    rcases f.reduced hs hi h1 h2 hx he ha with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
    · rw [pow_one] at ha ⊢;exact dvd_mul_of_dvd_left (hq ha) _
    rw [pow_one] at ha ⊢;exact dvd_mul_of_dvd_left (hr ha) _
  have hp := f.primes.1.1
  have hg := (mem_events.mp hi).2
  by_cases hq : q ∣ g i
  · have hv := aux q (fun _ => dvd_refl q) (fun hr => (hnr hq hr).elim)
    obtain ⟨w,hw⟩ := hq
    rw [hw] at hv
    exact .inr ⟨w,power_coeff hp (Nat.dvd_of_mul_dvd_mul_left f.primes.2.1.1.pos hv),.inl hw⟩
  by_cases hr : r ∣ g i
  · have hv := aux r (fun h => (hq h).elim) (fun _ => dvd_refl r)
    obtain ⟨w,hw⟩ := hr
    rw [hw] at hv
    exact .inr ⟨w,power_coeff hp (Nat.dvd_of_mul_dvd_mul_left f.primes.2.2.1.pos hv),.inr hw⟩
  have hv := aux 1 (fun h => (hq h).elim) (fun h => (hr h).elim)
  rw [one_mul] at hv
  have hh := power_coeff hp hv
  exact .inl ⟨hh.2.2.resolve_left hg.ne',hh.2.1⟩

theorem separation : q+2 ≤ r := by
  obtain ⟨_,⟨_,hq⟩,_,hr⟩ := f.primes
  have hq' : ¬2 ∣ q := fun h => absurd (hq.of_dvd_left h) (by decide)
  have hr' : ¬2 ∣ r := fun h => absurd (hr.of_dvd_left h) (by decide)
  have := f.qr
  omega

theorem medium (hq : 890 ≤ q) (hp : 890 ≤ p^k) : q ≤ 4*p^k+10 := by
  by_contra! h
  obtain ⟨t,hs⟩ := f.baseline hq hp
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm := Nat.mul_lt_mul_of_pos_right (show 12 < q by omega) f.primes.2.2.1.pos
  apply hl.not_gt
  apply Stripe.short f.primes.1.1.one_lt h f.separation hw
  intro x hx
  obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
  exact f.regular hs hm hi h1 h2

theorem middle_bound : q ≤ 4*(889*p)+10 := by
  have := f.order.1
  by_cases hq : 890 ≤ q
  · have hm : 890 ≤ higher p 889 := higher_gt f.primes.1.1.one_lt _
    have hh := f.medium hq hm
    have hu := higher_le p (show 0 < 889 by decide)
    unfold higher at hu
    omega
  omega

theorem compact : p < 890 ∧ q < 2^22 ∧ r < 2^27 := by
  have := f.least_small
  have := f.middle_bound
  have := f.ratio
  omega
end TrioCycle
end ZeroSpacing

