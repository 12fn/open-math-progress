import GapOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma group_previous {p q a r i s x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q^a < p) (hi : 0 < i) (hia : i ≤ a)
    (hd : x ∣ q^a*p^r) (hx : x < q^i*p^s) : q*x ≤ q^i*p^s := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨d,z,hd',hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hz
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hq).mp hd'
  rcases lt_trichotomy j s with hj'|hj'|hj'
  · have h1 : q^b*p^j ≤ p^s := calc
      _ ≤ p*p^j := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hq0 hb).trans h.le)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hj'
    exact Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hi.ne')) h1
  · subst j
    have hbi := (Nat.mul_lt_mul_right (by positivity : 0 < p^s)).mp hx
    have hbi' : b < i := lt_of_not_ge (fun hh => hbi.not_ge (Nat.pow_le_pow_right hq0 hh))
    rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq0 hbi')
  · have h1 : q^i*p^s ≤ p^j := calc
      _ ≤ p*p^s := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hq0 hia).trans h.le)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hj'
    exact (hx.not_ge (h1.trans (Nat.le_mul_of_pos_left _ (by positivity)))).elim
#print axioms group_previous

theorem group_square {p q i s k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : q^(2*i) < p) (hi : 0 < i) (ht : 3^(k+1)<q) :
    a (3^k*(q^(2*i)*p^(2*s))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have ht3 : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ho := hq.odd_of_ne_two (by omega)
  have h5 : 5 ≤ q := by obtain ⟨v,hv⟩ := ho;omega
  have h3 : ¬3 ∣ q^(2*i) := fun h =>
    (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim (by decide) (by omega)
  obtain ⟨ho',hc⟩ := large_odd_coprime hp (one_lt_pow₀ hq.one_lt (by omega : 2*i ≠ 0)) ho.pow h3 hl (2*s)
  let g := q^i*p^s
  have hqg : q ∣ g := dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _
  have hg0 : 0 < g := by dsimp [g];positivity
  have hg := Nat.le_of_dvd hg0 hqg
  have heq : g*g=q^(2*i)*p^(2*s) := by dsimp [g];rw [two_mul,two_mul, pow_add,pow_add];ring
  have hh := fun x => @group_previous p q (2*i) (2*s) i s x hp hq hl hi (by omega)
  by_cases hk : k=0
  · rw [hk,pow_zero,one_mul]
    refine odd_divisor_gap ho' hc heq (by omega) le_rfl (by omega) ?_
    by_cases h : q=5
    · exact Or.inr ⟨h ▸ hqg,fun y hy hy' => by rw [← h];exact hh y hy hy'⟩
    exact Or.inl fun y hy hy' => (Nat.mul_le_mul_right y (by omega : 6 ≤ q)).trans (hh y hy hy')
  intro he
  obtain ⟨y,hy,hy',hy''⟩ := middle_odd_gap (by omega) ho' hc heq (by omega) le_rfl
    (by nlinarith : g < 3^(k+1)*g) he
  have hy0 := Nat.pos_of_dvd_of_pos hy (by positivity)
  exact (Nat.mul_lt_mul_of_pos_right ht hy0).not_ge ((hh y hy hy').trans hy'')
#print axioms group_square
