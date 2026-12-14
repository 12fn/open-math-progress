import PQFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (r : ℕ) : ¬3 ∣ p*q^r := by
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h;omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
    (Nat.prime_three.dvd_of_dvd_pow h)
  omega

lemma pq_seed {p q b i l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hl : 1 ≤ l) (hi : l ≤ i+1) (ha : avoids q l p) (ha' : avoids q l (3*p))
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p := by
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have h3 := pq_free hp hq hq5 hqp (b+2*i+2)
  have hs := split_boundary (k:=0) hq hc hp.pos (b+2*i) h3
  rw [pow_zero,one_mul,pow_one,he,sub_self] at hs
  have hq' : 5 ≤ q^l := hq5.trans (Nat.le_self_pow (by omega) _)
  have hav : ∀ f ∈ p.divisors, avoids q l f ∧ avoids q l (3*f) := by
    intro f hf
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mem_divisors hf) with rfl|rfl
    · exact ⟨.inl rfl,.inr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩⟩
    exact ⟨ha,ha'⟩
  have hb := boundary_vanish (m:=b+1+i) (r:=b+2*i+2) hq (by decide : 0<3)
    (by omega) (lt_of_lt_of_le (by omega : 2<q) (Nat.le_self_pow (by omega) _)) hav
  rw [Int.modEq_zero_iff_dvd,show b+1+i+1=b+2+i by omega] at hb
  by_contra h
  apply interior_persist hq (by decide : 0<3) p (le_refl _) h i
  rw [show interior q (b+2*i) 3 p = -boundary q (b+2*i+2) 3 p by omega]
  exact dvd_neg.mpr hb

lemma pq_seed_lt {p q b i l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hl : 1 ≤ l) (hi : l ≤ i+1) (h : 3*p+1 < q^l)
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p := by
  exact pq_seed hp hq hq5 hqp hl hi
    (.inr ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩)
    (.inr ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩) he

lemma pq_seed_auto {p q b i : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (hi : 2 ≤ i)
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p :=
  pq_seed_lt hp hq hq5 hqp (by decide : 1≤3) (by omega) (by nlinarith [Nat.mul_le_mul_right (q^2) hq5]) he

lemma pq_power_bounds {p q u v z r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hu : 3 ≤ u) (huv : u<v) (hz : z≤u) (hm : u*v=p*q^r)
    (ha : ∀ x : ℕ, x ∣ u*v → x<v → x=u ∨ x≤z) (he : a (p*q^r)=1) :
    v<8*u ∧ (6*z ≤ u → 3*u<v) ∧ (640 ≤ u → v<6*u) := by
  have h3 : ¬3 ∣ u*v := by rw [hm];exact pq_free hp hq hq5 hqp r
  have ho : Odd (u*v) := by
    rw [hm]
    exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hadj : ∀ x : ℕ, x ∣ u*v → x<v → x ≤ u := by
    intro x hx hv
    have := ha x hx hv
    omega
  have he' : a (u*v)=1 := by rwa [hm]
  have h8 := (central_wide (k:=0) ho h3 (by omega) hadj (by simpa using he')).resolve_right (by omega)
  refine ⟨h8.2,?_,fun h => lt_of_not_ge fun h' => middle_high ho h3 h h' hadj he'⟩
  intro hz6
  by_contra! h3'
  have hv : v ≠ 3*u := fun h => h3 (dvd_mul_of_dvd_right (show 3∣v by rw [h];exact dvd_mul_right _ _) _)
  exact odd_divisor_gap ho h3 rfl hu huv.le (by omega) (.inl (by
    intro x hx hu;have := ha x hx (hu.trans huv);omega)) he'
