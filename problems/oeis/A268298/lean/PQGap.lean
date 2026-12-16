import PQJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_adjacent {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (h : (u=p ∧ v=q^2) ∨ (u=q^2 ∧ v=p))
    (x : ℕ) (hd : x ∣ u*v) (hx : x<v) : x=u ∨ x ≤ q := by
  have hm : u*v=p*q^2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  rw [hm] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  have hn : p ≤ p*q^2 := Nat.le_mul_of_pos_right _ (by positivity)
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl <;> interval_cases j <;>
    (try simp only [pow_zero,pow_one,mul_one,one_mul] at *) <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | omega | right;nlinarith

lemma pq_bounds {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (u=p ∧ v=q^2) ∨ (u=q^2 ∧ v=p)) (huv : u<v) (he : a (p*q^2)=1) :
    7 ≤ q ∧ 6*q<p ∧ ¬(q=47 ∧ p=643) ∧ 3*u<v ∧ v<8*u ∧
      q<6912 ∧ (u=q^2 → q<1152) ∧ (100 ≤ q → 107*u ≤ 20*v ∧ 5*v ≤ 28*u) := by
  have hm : u*v=p*q^2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have h3 : ¬3 ∣ u*v := by rw [hm];exact pq_three_free hp hq hq5 hqp
  have ho : Odd (u*v) := by
    rw [hm]
    exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hq2 : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hqu : q ≤ u := by omega
  have ha := pq_adjacent hp hq hqp h
  have hadj : ∀ x : ℕ, x ∣ u*v → x<v → x ≤ u := by
    intro x hx hv
    have := ha x hx hv
    omega
  have he' : a (u*v)=1 := by rwa [hm]
  have h8 := (central_wide (k:=0) ho h3 (by omega) hadj (by simpa using he')).resolve_right (by omega)
  obtain ⟨h6,hq7,hn⟩ := pq_first hp hq hq5 hqp he (by omega) (by omega)
  have h6' : 6*q ≤ u := by
    have : 6*q≤q^2 := by nlinarith
    omega
  have h3u : 3*u<v := by
    by_contra! h3'
    have hv : v ≠ 3*u := fun h => h3 (dvd_mul_of_dvd_right (show 3∣v by rw [h];exact dvd_mul_right _ _) _)
    exact odd_divisor_gap ho h3 rfl (by omega) huv.le (by omega) (.inl (by
      intro x hx hu;have := ha x hx (hu.trans huv);omega)) he'
  refine ⟨hq7,h6,hn,h3u,h8.2,?_,?_,?_⟩
  · by_contra! hh
    exact rough_triple hp hq hq (by omega) hh hh (by rwa [mul_assoc,← sq])
  · intro hu
    by_contra! hh
    obtain ⟨_,x,hx,hxu,hux⟩ := middle_force ho h3 (by omega) huv.le hadj he'
    have := ha x hx (hxu.trans huv)
    nlinarith [show x≤q by omega]
  intro hh
  apply middle_narrow ho h3 (by nlinarith [show v<8*u by omega,show q^2≤v by omega]) h3u _ he'
  intro x hx hv
  have := ha x hx hv
  omega
