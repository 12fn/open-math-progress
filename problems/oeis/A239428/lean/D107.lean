import D106
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Triple (order)
variable {G : ℕ}

theorem Band.good_mass (h : Band n G) :
    n ≤ 25*G^2*(good (n/4) n).card := by
  obtain ⟨ha,_,hc,_,_,_⟩ := h.ends
  have hl := levels hc (endpoint_le n)
  have ht := Nat.monotone_primeCounting h.lower_properties.2.1
  have hu := Nat.monotone_primeCounting h.upper_properties.1
  refine h.prime_gap.trans (Nat.mul_le_mul_left _ ?_)
  apply le_trans (b:=(good (startAt n) n).card) (by omega)
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (by omega)))

theorem make_band (hn : 2^23 ≤ n) : Band n (order n+2) := by
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact ⟨by omega,by simpa using hp,Nat.lt_pow_succ_log_self (by decide) _,(cubic hm).trans hp⟩

theorem quarter (hn : 2^23 ≤ n) :
    n ≤ 25*(order n+2)^2*(good (n/4) n).card :=
  (make_band hn).good_mass

theorem abundant (hn : 2^23 ≤ n) :
    21*(order n+2) < (good (n/4) n).card := by
  have hh := make_band hn
  by_contra! h
  have he := Nat.mul_le_mul_left (25*(order n+2)^2) h
  linarith only [he,hh.good_mass,hh.cube,show 0 < (order n+2)^3 by positivity]

theorem summand (hn : 2^23 ≤ n) :
    ∃ x, n < 4*x ∧ x ≤ n ∧ (intervalCount x).Prime := by
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (abundant hn))
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  have := mem_Ioc.mp hx
  exact ⟨x,by omega,by omega,h⟩

end

end A239428.Explicit
