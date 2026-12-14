import PQRJoin
open Finset OMA.S_oeis_a268298
namespace A268298

theorem pq_odd_done {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (s : ℕ) : a (p*q^(2*s+3))≠1 := by
  intro he
  obtain ⟨h8,h3,h6⟩ := pq_odd_shape hp hq hq5 hqp hp2 he
  by_cases h29 : 29≤q
  · have hu : 640 ≤ q^(s+2) := le_trans (by nlinarith : 640 ≤ q^2)
      (Nat.pow_le_pow_right hq.pos (by omega))
    obtain ⟨hh,hw⟩ := h6 hu
    obtain ⟨hl,hr⟩ := hw (by nlinarith) (by rcases h3 with h|h <;> nlinarith)
    exact pq_odd_big hp hq h29 hl hr he
  by_cases hs : s<2
  · obtain ⟨h1,h2⟩ := pq_test_odd ⟨q,by omega⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h8 hp
    interval_cases s
    · exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 41) (by decide : Nat.Prime 29) h1
    exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 41) (by decide : Nat.Prime 29) h2
  have he' := he
  rw [show 2*s+3=1+2*s+2 by omega] at he'
  have ht := pq_odd_test hp hq hq5 hqp (pq_seed_auto hp hq hq5 hqp hp2 (by omega) he')
  have hx := pq_odd_finite ⟨q,by omega⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h8 h3 hp ht
  dsimp only at hx
  rcases hx with h|⟨h19,h⟩
  · obtain ⟨ha,hb,hn⟩ := pq_odd_five hp h
    rw [show 2*s+3=3+2*(s-1)+2 by omega] at he
    exact hn (pq_seed hp hq hq5 hqp (by decide) (by omega) ha hb he)
  have hu : 640 ≤ q^(s+2) := le_trans (by norm_num : 640 ≤ 19^3)
    ((Nat.pow_le_pow_left h19 _).trans (Nat.pow_le_pow_right hq.pos (by omega)))
  obtain ⟨hh,hw⟩ := h6 hu
  rcases h with h|⟨h1,h2,h3'⟩
  · omega
  exact h3'.not_ge (hw h1 h2).1
#print axioms pq_odd_done
