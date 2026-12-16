import FiveFullJoin
open Finset OMA.S_oeis_a268298
namespace A268298

theorem five_times_prime {q : ℕ} (hq : q.Prime) (h5 : 5<q) (k : ℕ) :
    a (3^k*(5*q)) ≠ 1 := by
  intro he
  by_cases hk : k=0
  · exact semiprime (by decide : Nat.Prime 5) hq (by decide) (by omega) h5 (by simpa [hk] using he)
  let t := 3^(k+1)
  have h3 : ¬3 ∣ q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hn : q ≠ t := fun h => h3 (h ▸ ht3)
  obtain ⟨hq',ht',he'⟩ := five_pair_eq hq h5 (rfl : t=3^(k+1)) (by omega) he
  have hb := fiveCheck_large hq h5 (rfl : t=3^(k+1)) (by omega) hq' ht' he
  have ho := hq.odd_of_ne_two (by omega)
  have ho' : Odd t := (by decide : Odd 3).pow
  have heq := he'
  rw [F_odd _ (by decide : Odd 5),F_odd _ ho,F_odd _ ho',sub_eq_zero,← Nat.cast_add,
    Nat.cast_inj,mul_comm t 5,add_comm] at heq
  have hs : 12*min q t<5*max q t ∧ 2*max q t<5*min q t := by
    rcases lt_or_gt_of_ne hn with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      rw [min_eq_left h.le] at hb
      exact five_arch hb h ht' ho (.inr (by rw [mul_comm q t];exact heq.symm))
    rw [min_eq_right h.le,max_eq_left h.le]
    rw [min_eq_right h.le] at hb
    exact five_arch hb h hq' ho' (.inl heq.symm)
  exact five_mod_end h5 h3 rfl hb hs.1 hs.2 he'
#print axioms five_times_prime
