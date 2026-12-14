import FreeSpan
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem slot_separation (hij : i < j) (hc : d.Coprime 10) (hi : d ∣ X i) (hj : d ∣ X j) :
    i+d ≤ j := by
  have hh := x_time_mod hij.le hc (by
    change X i % d = X j % d
    rw [Nat.mod_eq_zero_of_dvd hi,Nat.mod_eq_zero_of_dvd hj])
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hh
  omega

theorem Cycle.first_from (h : Cycle b n) (ht : b < t) (ht' : t ≤ prevJump b n n) :
    ∃ i ∈ events b n, t ≤ i ∧ prevJump b n i < t := by
  have hh : prevJump b n n ∈ events b n :=
    (h.previous_candidate h.lt le_rfl).1.resolve_left (by omega)
  let E := (events b n).filter (t ≤ ·)
  have he : E.Nonempty := ⟨_,mem_filter.mpr ⟨hh,ht'⟩⟩
  let i := E.min' he
  obtain ⟨hi,h1⟩ := mem_filter.mp (min'_mem E he)
  refine ⟨i,hi,h1,?_⟩
  change i ∈ events b n at hi
  obtain ⟨hl,hr⟩ := (mem_events.mp hi).1
  have ha : prevJump b n i < i := (previousAt_bound _ hl).2
  by_contra! hn
  have hb := (h.previous_candidate hl hr.le).1.resolve_left (by omega)
  exact ha.not_ge (min'_le E _ (mem_filter.mpr ⟨hb,hn⟩))

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem forced (hr : 6*q < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n) (hd : r ∣ X t) :
    r ∣ g t := by
  by_contra he
  obtain ⟨i,hi,hit,hj⟩ := f.chain.first_from (by omega : b < t) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  have ht' : t-r < i := by omega
  have hm : i ≤ t-r+6*q := by
    apply f.away_span (by omega) hi ht'
    intro j h1 h2 _ hjr
    have hx := hjr.trans (show g j ∣ X j from Nat.gcd_dvd_right _ _)
    have hc := f.primes.2.2.2
    rcases lt_trichotomy j t with h|rfl|h
    · have := slot_separation h hc hx hd
      omega
    · exact he hjr
    have := slot_separation h hc hd hx
    omega
  omega

theorem interior (hd : r ∣ X t) (hj : t < j) (hj' : j < t+r) : ¬ r ∣ g j := by
  intro hh
  exact hj'.not_ge (slot_separation hj f.primes.2.2.2 hd (hh.trans (Nat.gcd_dvd_right _ _)))

theorem interior_span (hd : r ∣ X t) (ht : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) : i ≤ t+6*q :=
  f.away_span ht hi h1 (fun _ hu hv _ => f.interior hd hu (hv.trans_lt h2))

end TrioCycle
end ZeroSpacing

#check Nat.dvd_add_iff_left
#check Nat.dvd_add_iff_right
#check Nat.dvd_sub
#check Nat.dvd_one
#check Nat.modEq_zero_iff_dvd
