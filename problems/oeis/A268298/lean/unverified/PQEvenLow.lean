import PQAllJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_even_low {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (h8 : q^2<8*p) (h18 : q<18) (h6 : p<6*q) (hs : 1≤ s)
    (he : a (p*q^(2*s+2))=1) : False := by
  by_cases hs3 : s<3
  · obtain ⟨h1,h2⟩ := pq_test_even ⟨q,h18⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h6 h8 hp
    interval_cases s
    · exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 31) (by decide : Nat.Prime 17) h1
    exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 31) (by decide : Nat.Prime 17) h2
  have h2 := pq_seed_auto (b:=0) (i:=s) hp hq hq5 hqp hp2 (by omega) (by simpa using he)
  have h4 := pq_seed_auto (b:=2) (i:=s-1) hp hq hq5 hqp hp2 (by omega)
    (by rwa [show 2+2*(s-1)+2=2*s+2 by omega])
  rw [inner_prime_sum hp] at h4
  obtain ⟨hp',hq'⟩ := (pq_even_finite ⟨q,h18⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h6 h8
    (pq_second_mod hp hq hq5 hqp h2) hp).resolve_right (not_not.mpr h4)
  dsimp only at hp' hq'
  subst p q
  rw [show 2*s+2=6+2*(s-3)+2 by omega] at he
  exact pq_eight (pq_seed hp hq hq5 hqp (by decide : 1≤1) (by omega)
    (by unfold avoids;decide) (by unfold avoids;decide) he)
