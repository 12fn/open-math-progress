import PQEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_rows_all {q : ℕ} (hq : q.Prime) (hl : 100 ≤ q) (hu : q<6912) :
    pqTestRow q := by
  have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : ¬3 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have h : q=6*(q/6)+1 ∨ q=6*(q/6)+5 := by omega
  have hh : pqTestRow (6*(q/6)+1) ∧ pqTestRow (6*(q/6)+5) := by
    by_cases h4 : q/6 < 64
    · have hr := pq_rows_0 ⟨q/6-0,by omega⟩
      dsimp only at hr
      rwa [show 0+(q/6-0)=q/6 by omega] at hr
    by_cases h5 : q/6 < 128
    · have hr := pq_rows_64 ⟨q/6-64,by omega⟩
      dsimp only at hr
      rwa [show 64+(q/6-64)=q/6 by omega] at hr
    by_cases h6 : q/6 < 192
    · have hr := pq_rows_128 ⟨q/6-128,by omega⟩
      dsimp only at hr
      rwa [show 128+(q/6-128)=q/6 by omega] at hr
    by_cases h7 : q/6 < 512
    · have hr := pq_rows_192 ⟨q/6-192,by omega⟩
      dsimp only at hr
      rwa [show 192+(q/6-192)=q/6 by omega] at hr
    by_cases h8 : q/6 < 832
    · have hr := pq_rows_512 ⟨q/6-512,by omega⟩
      dsimp only at hr
      rwa [show 512+(q/6-512)=q/6 by omega] at hr
    have hr := pq_rows_832 ⟨q/6-832,by omega⟩
    dsimp only at hr
    rwa [show 832+(q/6-832)=q/6 by omega] at hr
  rcases h with h|h
  · rw [h];exact hh.1
  rw [h];exact hh.2

theorem prime_times_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a (p*q^2)=1 ↔ p=3 ∧ q=3 := by
  constructor
  · intro he
    by_cases hp3 : p=3
    · subst p
      exact ⟨rfl,by
        by_contra hn
        exact cofactor_prime_square hq hn 1 (by simpa using he)⟩
    by_cases hq3 : q=3
    · subst q
      exact (prime_cofactor hp hp3 2 (by rwa [mul_comm])).elim
    rcases lt_trichotomy p q with h|h|h
    · exact (larger_power hq hp hq3 hp3 h 2 he).elim
    · subst q
      exact (cofactor_cube hp hp3 0 (by simpa [pow_succ',pow_two] using he)).elim
    by_cases hq2 : q=2
    · subst q
      exact (pq_two hp hp3 he).elim
    have hq5 : 5 ≤ q := by have := hq.two_le;have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2);omega
    exact (pq_range hp hq hq5 h (pq_rows_all hq) he).elim
  rintro ⟨rfl,rfl⟩
  exact power_three 3
#print axioms prime_times_square
