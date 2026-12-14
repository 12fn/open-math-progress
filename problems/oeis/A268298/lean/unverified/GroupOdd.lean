import Groups
open Finset OMA.S_oeis_a268298
namespace A268298

theorem group_odd {p q i s : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ q)
    (hl : q^(2*i+1) < p) (hi : 0 < i) (hs : 0 < s) :
    a (q^(2*i+1)*p^(2*s)) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have ho := hq.odd_of_ne_two (by omega)
  have h3 : ¬3 ∣ q^(2*i+1) := fun h =>
    (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim (by decide) (by omega)
  obtain ⟨ho',hc⟩ := large_odd_coprime hp (one_lt_pow₀ hq.one_lt (by omega : 2*i+1 ≠ 0))
    ho.pow h3 hl (2*s)
  let g := q^i*p^s
  have hg : 19 ≤ g := by
    have h1 : q ≤ q^i := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hi.ne')
    have h2 : p ≤ p^s := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hs.ne')
    have h3' : q^i ≤ q^(2*i+1) := Nat.pow_le_pow_right hq0 (by omega)
    exact le_trans (by decide : 19 ≤ 5*5) (Nat.mul_le_mul (by omega) (by omega))
  have heq : q*g*g=q^(2*i+1)*p^(2*s) := by
    dsimp [g];rw [pow_succ,two_mul,two_mul,pow_add,pow_add];ring
  have hgap (x : ℕ) (hd : x ∣ q^(2*i+1)*p^(2*s)) (hx : x < q*g) : x ≤ g := by
    apply (Nat.mul_le_mul_left_iff hq0).mp
    rw [show q*g=q^(i+1)*p^s by dsimp [g];rw [pow_succ',mul_assoc]] at hx ⊢
    exact group_previous hp hq hl (by omega) (by omega) hd hx
  by_cases h : q=5
  · have h2 (x : ℕ) (hd : x ∣ q^(2*i+1)*p^(2*s)) (hx : x < g) : 5*x ≤ g :=
      (Nat.mul_le_mul_right _ h5).trans (group_previous hp hq hl hi (by omega) hd hx)
    rw [h] at heq hgap h2 hc ⊢
    exact gap_five hc heq hg hgap h2
  have h7 : 7 ≤ q := by obtain ⟨v,hv⟩ := ho;omega
  exact gap_seven ho' hc heq (by omega) h7 hgap
#print axioms group_odd

theorem separated_powers {p q b r : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ q)
    (hb : 0 < b) (hr : 2 ≤ r) (hl : q^b < p) :
    a (q^b*p^r) ≠ 1 := by
  have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hb.ne')) hl
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul]
    rcases Nat.even_or_odd b with ⟨i,hi⟩|⟨i,hi⟩
    · rw [hi,← two_mul] at hl ⊢
      simpa using group_square (s:=s) (k:=0) hp hq hl (by omega) (by norm_num;omega)
    rw [hi] at hl ⊢
    by_cases hi0 : i=0
    · simpa [hi0] using larger_power hp hq (by omega) (by omega) hqp (2*s)
    exact group_odd hp hq h5 hl (by omega) (by omega)
  rw [hs]
  exact odd_factor_all hp (one_lt_pow₀ hq.one_lt hb.ne') (hq.odd_of_ne_two (by omega)).pow
    (fun h => (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim
      (by decide) (by omega)) hl (by omega)
#print axioms separated_powers
