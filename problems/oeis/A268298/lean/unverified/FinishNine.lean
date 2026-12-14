import Nine
open Finset OMA.S_oeis_a268298
namespace A268298

lemma unique_factor_digit {p q s : ℕ} (hp : 9 < p) (hq : 1 < q) (hqp : q < p)
    {c : ℤ} (h : ∃ v : ℕ, 9*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1) (hs : 0 < s) :
    p ≤ 9*q-1 ∧ p ∣ 9*q-1 ∧ (p:ℤ) ∣ (↑((9*q-1)/p : ℕ))*c+1 := by
  obtain ⟨v,hv,hd⟩ := h
  have hd' : p^s ∣ 9*q-1 := ⟨v,hv⟩
  have h1 := Nat.le_of_dvd (by omega : 0 < 9*q-1) hd'
  have hs1 : s=1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ s)
    have hlt : p^2 < 9*q := by omega
    nlinarith
  rw [hs1,pow_one] at hv hd' h1
  exact ⟨h1,hd',by rwa [hv,Nat.mul_div_cancel_left _ (by omega)]⟩

lemma nine_central {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) (hu : q < 14) :
    central 9 q = (if q=2 then -54 else if q=5 then 675 else if q=7 then 315
      else if q=11 then -396 else -6318) := by
  interval_cases q <;> first | contradiction | norm_num at hq
  all_goals decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma nine_even_test : ∀ p : Fin 117, ∀ q : Fin 14,
    let P := p.val
    let Q := q.val
    let c : ℤ := if Q=2 then -54 else if Q=5 then 675 else if Q=7 then 315
      else if Q=11 then -396 else -6318
    9 < P → P.Prime → Q.Prime → Q ≠ 3 → Q < P →
      ¬(P:ℤ) ∣ c ∧ (P ∣ 9*Q-1 → ¬ (P:ℤ) ∣ ↑((9*Q-1)/P:ℕ)*c+1) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma nine_odd_test : ∀ p : Fin 72, ∀ q : Fin 72,
    let P := p.val
    let Q := q.val
    let c : ℤ := (9:ℤ)*Q+↑(9*Q/P:ℕ)+9-Q
    9 < P → P.Prime → Q.Prime → Q ≠ 3 → Q < P → P < 9*Q →
    ((P:ℤ) ∣ c ∨ P ∣ 9*Q-1 ∧ (P:ℤ) ∣ ↑((9*Q-1)/P:ℕ)*c+1) →
      (P=13 ∧ Q=11) ∨ (P=13 ∧ (Q=2 ∨ Q=5)) ∨ (P=17 ∧ (Q=5 ∨ Q=7 ∨ Q=11 ∨ Q=13)) :=
  by decide +kernel
#print axioms nine_odd_test
#print axioms nine_central

lemma nine_even {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqp : q < p) (hp9 : 9 < p) (hs : 0 < s) :
    a (3^1*(q*p^(2*s))) ≠ 1 := by
  by_cases hu : 14 ≤ q
  · exact mixed_even_gap hp hq hqp (by decide) (by norm_num;omega) _
  intro he
  have h := prime_mixed_even hp hq hq3 (by norm_num;omega) hqp hs he
  change (p:ℤ) ∣ central 9 q ∨ ∃ v : ℕ, 9*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*central 9 q+1 at h
  rw [nine_central hq hq3 (by omega)] at h
  by_cases hh : p < 117
  · have hv := nine_even_test ⟨p,hh⟩ ⟨q,by omega⟩ hp9 hp hq hq3 hqp
    obtain ⟨_,h1,h2⟩ := unique_factor_digit hp9 hq.one_lt hqp (h.resolve_left hv.1) hs
    exact hv.2 h1 h2
  rcases h with h|h
  · have hn : p ∣ 2^2*3^5*5^2*7*11*13 := by
      apply Int.natCast_dvd_natCast.mp
      apply h.trans
      split_ifs <;> decide
    have hv : ∀ n : ℕ, 0 < n → n ≤ 13 → ¬p ∣ n := fun n hn hl =>
      Nat.not_dvd_of_pos_of_lt hn (by omega)
    simp only [hp.dvd_mul] at hn
    have h2 := hv 2 (by decide) (by decide)
    have h3 := hv 3 (by decide) (by decide)
    have h5 := hv 5 (by decide) (by decide)
    have h7 := hv 7 (by decide) (by decide)
    have h11 := hv 11 (by decide) (by decide)
    have h13 := hv 13 (by decide) (by decide)
    rcases hn with (((((h|h)|h)|h)|h)|h)
    · exact h2 (hp.dvd_of_dvd_pow h)
    · exact h3 (hp.dvd_of_dvd_pow h)
    · exact h5 (hp.dvd_of_dvd_pow h)
    all_goals contradiction
  have := (unique_factor_digit hp9 hq.one_lt hqp h hs).1
  omega

lemma nine_odd {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqp : q < p) (hp9 : 9 < p) (hs : 0 < s) :
    a (3^1*(q*p^(2*s+1))) ≠ 1 := by
  intro he
  have h := prime_mixed_odd hp hq hq3 (by norm_num;omega) hqp hs he
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.cast_ofNat] at h
  have hu : p < 72 := by
    by_contra! hn
    have hq5 : 5 ≤ q := by
      have := h.1
      have := hq.two_le
      omega
    exact mixed_odd_large hp hq hq5 hqp hn hs he
  have hv := nine_odd_test ⟨p,hu⟩ ⟨q,by omega⟩ hp9 hp hq hq3 hqp h.1
  have hh := hv (h.2.imp_right fun hh => (unique_factor_digit hp9 hq.one_lt hqp hh hs).2)
  rcases hh with ⟨rfl,rfl⟩|h'
  · exact thirteen_eleven hs he
  exact nine_later hp hq h' hs he
#print axioms nine_even
#print axioms nine_odd

theorem nine_larger_power {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p) (hr : 2 ≤ r) :
    a (3*(q*p^r)) ≠ 1 := by
  by_cases hp9 : 9 < p
  · rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
    · rw [hs,← two_mul];exact nine_even hp hq hq3 hqp hp9 (by omega)
    rw [hs];exact nine_odd hp hq hq3 hqp hp9 (by omega)
  have hq' := hq.two_le
  have hp' : p=5 ∨ p=7 := by interval_cases p <;> first | omega | norm_num at hp
  have hqu : q < 7 := by omega
  have hq'' : q=2 ∨ q=5 := by interval_cases q <;> first | omega | norm_num at hq
  exact nine_seven (by omega) r hr
#print axioms nine_larger_power
