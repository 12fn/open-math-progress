import SquareGap
open Finset OMA.S_oeis_a268298
namespace A268298

theorem square_coprime {g : ℕ} (hg : 1 < g) (ho : Odd g) (h3 : ¬3 ∣ g)
    (he : a (g^2)=1) :
    500 ≤ g ∧ ∃ u v : ℕ, u.Coprime v ∧ u*v ∣ g ∧ 1<v ∧ 3*v<u ∧ u<5*v := by
  obtain ⟨h500,d,x,hx,_,_,hl,hu⟩ := odd_square_crossing hg ho h3 he
  obtain ⟨u,v,hc,hu',hv'⟩ := Nat.exists_coprime x g
  let D := x.gcd g
  have hd : 0 < D := Nat.gcd_pos_of_pos_right _ (by omega)
  have hl' : 3*v<u := (Nat.mul_lt_mul_right hd).mp (by
    rw [mul_assoc,← show g=v*D from hv',← show x=u*D from hu'];exact hl)
  have hu'' : u<5*v := (Nat.mul_lt_mul_right hd).mp (by
    rw [mul_assoc,← show g=v*D from hv',← show x=u*D from hu'];exact hu)
  have heq : d*u=v^2*D := by
    apply Nat.mul_right_cancel hd
    calc
      _ = d*x := by rw [mul_assoc,← show x=u*D from hu']
      _ = (v*D)^2 := hx.trans (congrArg (·^2) hv')
      _ = _ := by ring
  have hdv : u ∣ D := (hc.pow_right 2).dvd_of_dvd_mul_left ⟨d,by rw [← heq,mul_comm]⟩
  have hdg : u*v ∣ g := by
    rw [mul_comm,show g=v*D from hv']
    exact mul_dvd_mul_left _ hdv
  refine ⟨h500,u,v,hc,hdg,?_,hl',hu''⟩
  by_contra! h
  have hou := Odd.of_dvd_nat ho ((dvd_mul_right u v).trans hdg)
  have := Nat.odd_iff.mp hou
  rw [show u=4 by omega] at this;contradiction

lemma square_ratio_prime {p q u v s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hpq : q<p) (hc : u.Coprime v) (hd : u*v ∣ q*p^s)
    (hv : 1<v) (hl : 3*v<u) (hu : u<5*v) :
    u=p ∧ v=q := by
  have h1 : u ∣ q*p^s := (dvd_mul_right u v).trans hd
  have h2 : v ∣ q*p^s := (dvd_mul_left v u).trans hd
  have h3 {x : ℕ} (hx : x ∣ q*p^s) (hx' : 1<x) (hp' : ¬p ∣ x) : x=q := by
    have h4 := ((hp.coprime_iff_not_dvd.mpr hp').symm.pow_right s).dvd_of_dvd_mul_right hx
    exact (hq.eq_one_or_self_of_dvd _ h4).resolve_left hx'.ne'
  have h4 : ¬ p ∣ v := by
    intro h
    have h' : ¬p ∣ u := fun a => (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left a)) h
    have hx := h3 h1 (by omega) h'
    have := Nat.le_of_dvd (by omega : 0<v) h
    omega
  have hvq := h3 h2 hv h4
  have hp' : p ∣ u := by
    by_contra hn
    have := h3 h1 (by omega) hn
    omega
  have h5 : ¬q ∣ u := by
    intro h
    exact (hq.coprime_iff_not_dvd.mp (hc.of_dvd_left h)) (by rw [hvq])
  have h6 := (hq.coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left h1
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp h6
  have h7 : i < 2 := by
    by_contra! hi'
    have h := Nat.pow_le_pow_right hp.pos hi'
    nlinarith
  interval_cases i <;> simp at hi <;> omega
