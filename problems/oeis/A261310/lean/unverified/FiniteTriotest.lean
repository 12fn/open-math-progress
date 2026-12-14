import ShortPrime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem plain_limit (hf : F+F+2 ≤ p) (hu : 4*r+4*p ≤ (F+1)*q) (hq : 4*p+10 < q) :
    False := by
  have hp := f.first_bound
  have h := f.pq
  have h' := f.qr
  have hh : 4*r+4*p < p*q := hu.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hv := hh.trans_le (by rw [sq];exact Nat.mul_le_mul_right q h.le : p*q ≤ q^2)
  obtain ⟨t,hs,_,_⟩ := f.solo (k:=1) (by rw [pow_one];exact hf : F+F+2 ≤ p^1) (by omega)
    hu (hu.trans (Nat.mul_le_mul_left _ h'.le)) hv
  obtain ⟨l,hw,hl,he⟩ := f.timed_word hs.base hs.finish
  have hm := Stripe.plain_bound hw (p:=p) (q:=q) (r:=r) (by
    intro x hx
    obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
    exact f.distinct_free hs hi h1 h2 hh) f.primes.1.1.one_lt hq f.separation
  omega

theorem regular_limit (ha : 26 ≤ p^k) (hq : 4*p^k+10 < q) (hr : 12*r ≤ 14*q) :
    False := by
  have hv := Nat.mul_lt_mul_of_pos_right (show 14 < q by omega) (show 0 < q by omega)
  have ht : 12*r < q^2 := by rw [sq];omega
  obtain ⟨t,hs,_,_⟩ := f.solo (F:=13) (G:=11) ha (by decide) hr le_rfl ht
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm := Nat.mul_lt_mul_of_pos_right (show 12 < q by omega) f.primes.2.2.1.pos
  apply hl.not_gt
  apply Stripe.short f.primes.1.1.one_lt hq f.separation hw
  intro x hx
  obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
  exact f.regular hs hm hi h1 h2

theorem prime_options : p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  have := f.first_bound
  obtain ⟨hp,hc⟩ := f.primes.1
  interval_cases p <;> first | decide | revert hp;decide | revert hc;decide

theorem middle_tight : q ≤ 206 ∧ (p=3 → q ≤ 118) ∧ (p=11 → q ≤ 132) ∧
    (13 ≤ p → q ≤ 6*p) := by
  have h := f.first_bound
  have h1 : p=3 → q ≤ 118 := by
    intro hp
    by_contra! hh
    have := f.distance_small (by omega)
    exact f.regular_limit (k:=3) (by rw [hp];decide) (by rw [hp];omega) (by omega)
  have h2 : p=7 → q ≤ 206 := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.regular_limit (k:=2) (by rw [hp];decide) (by rw [hp];omega) (by omega)
  have h3 : p=11 → q ≤ 132 := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.plain_limit (F:=4) (by omega) (by omega) (by omega)
  have h4 : 13 ≤ p → q ≤ 6*p := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.plain_limit (F:=5) (by omega) (by omega) (by omega)
  have := f.prime_options
  omega

theorem finite_box : p ≤ 23 ∧ q ≤ 206 ∧ r ≤ q+46 := by
  have := f.prime_options
  have := f.middle_tight.1
  by_cases hq : 9 ≤ q
  · have := f.distance_small hq
    omega
  have := f.ratio_tight
  omega
end TrioCycle
end ZeroSpacing

