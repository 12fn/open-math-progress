import SquareRatio
open Finset OMA.S_oeis_a268298
namespace A268298

lemma square_blocks {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpq : q<p) (he : a ((q*p^s)^2)=1) :
    500 ≤ q*p^s ∧ 3*q<p ∧ p<5*q := by
  have hq0 := hq.pos
  have hp0 := hp.pos
  have h3 : ¬3 ∣ q*p^s := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  have hg : 1 < q*p^s := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨hg',u,v,hc,hd,hv,hl,hu⟩ := square_coprime hg
    ((hq.odd_of_ne_two (by omega)).mul (hp.odd_of_ne_two (by omega)).pow) h3 he
  obtain ⟨rfl,rfl⟩ := square_ratio_prime hp hq hq5 hpq hc hd hv hl hu
  exact ⟨hg',hl,hu⟩

theorem square_factor_lengths {g A B : ℕ} (hg : 1 < g) (ho : Odd g) (h3 : ¬3 ∣ g)
    (he : a (g^2)=1) (h : ∀ q : ℕ, q.Prime → q ∣ g → A ≤ q ∧ q ≤ B) :
    ∃ i j : ℕ, i+j ≤ g.primeFactorsList.length ∧ 3*A^j < B^i ∧ A^i < 5*B^j := by
  obtain ⟨_,u,v,_,⟨c,hc⟩,hv,hl,hu⟩ := square_coprime hg ho h3 he
  have h0 : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < u*v*c)
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have h1 := factor_lengths (by positivity) h0 hc.symm h
  obtain ⟨h2,ha,hb,ha',hb'⟩ := factor_lengths hu0 hv0 rfl
    (fun q hq hqu => h q hq (hqu.trans ⟨c,hc⟩))
  exact ⟨u.primeFactorsList.length,v.primeFactorsList.length,by omega,by omega,by omega⟩
