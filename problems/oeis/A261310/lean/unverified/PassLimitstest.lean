import SmallPool
import RealRoute
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem limits : q ≤ Route.qLimit p ∧ r ≤ Route.rLimit p q := by
  have h1 := f.prime_options
  have h2 := f.middle_tight
  have h3 := f.ratio_tight
  constructor
  · unfold Route.qLimit
    split_ifs <;> omega
  unfold Route.rLimit
  split
  · omega
  have := f.distance_small (by omega)
  omega

theorem not_pass : Route.pass p ≠ true := by
  intro hh
  have hp := f.pq
  have hq := f.qr
  have ht := f.finite_box
  have hm := f.order.2
  have hn := f.limits
  have ha := List.all_eq_true.mp hh q (Route.member f.primes.2.1.1 (by omega))
  rw [if_pos ⟨hp,hm,hn.1⟩] at ha
  have hb := List.all_eq_true.mp ha r (Route.member f.primes.2.2.1 (by omega))
  rw [if_pos ⟨hq,hn.2⟩,f.exists_path] at hb
  contradiction
end TrioCycle
end ZeroSpacing


