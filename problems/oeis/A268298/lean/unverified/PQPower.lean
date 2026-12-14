import PQEvenLow
open Finset OMA.S_oeis_a268298
namespace A268298

theorem pq_even_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (hs : 1 ≤ s) : a (p*q^(2*s+2))≠1 := by
  intro he
  obtain ⟨h8,h⟩ := pq_even_shape hp hq hq5 hqp hp2 he
  rcases h with ⟨h18,h6⟩|⟨h18,h⟩
  · exact pq_even_low hp hq hq5 hqp hp2 h8 h18 h6 hs he
  apply pq_even_algebra hp hq h18 hqp h8 (by omega)
  apply pq_fourth_mod hp hq hq5 hqp (by omega)
  by_cases hs1 : s=1
  · subst s;exact pq_four_front hp hq h18 hqp h he
  exact pq_seed_lt (b:=2) (i:=s-1) hp hq hq5 hqp (by decide) (by omega) h
    (by rwa [show 2+2*(s-1)+2=2*s+2 by omega])

theorem prime_between_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hp2 : p<q^2) (r : ℕ) : a (p*q^r)≠1 := by
  by_cases hr : r<3
  · interval_cases r
    · simpa using prime_cofactor hp (by omega) 0
    · simpa [mul_comm] using larger_power hp hq (by omega) (by omega) hqp 1
    intro he
    have := ((prime_times_square hp hq).mp he).1
    omega
  rcases Nat.even_or_odd r with ⟨s,rfl⟩|⟨s,rfl⟩
  · rw [show s+s=2*(s-1)+2 by omega]
    exact pq_even_done hp hq hq5 hqp hp2 (by omega)
  rw [show 2*s+1=2*(s-1)+3 by omega]
  exact pq_odd_done hp hq hq5 hqp hp2 (s-1)
#print axioms prime_between_powers
