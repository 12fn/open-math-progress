import RoughTop
open Finset OMA.S_oeis_a268298
namespace A268298

lemma semi_middle_rest {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hxy : x*y=p*q) (hx : x ≠ q) (hx' : x ≠ p*q) : x ≤ p := by
  rcases prime_cofactor_pair hq hxy with ⟨_,hy⟩|⟨_,h⟩
  · rcases hp.eq_one_or_self_of_dvd y hy with h|h
    · rw [h,mul_one] at hxy;exact (hx' hxy).elim
    rw [h,mul_comm p q] at hxy
    exact (hx (Nat.mul_right_cancel hp.pos hxy)).elim
  exact Nat.le_of_dvd hp.pos h

theorem semiprime_tight {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hp' : 256 ≤ p) (ht : 256 ≤ 3^(k+1))
    (he : a (3^k*(p*q))=1) :
    let t := 3^(k+1)
    (t<p ∧ t*p<q ∧ 2*p < q+1-t*p ∧ 2*(q+1-t*p)<5*p) ∨
    (p<t ∧ t<q ∧ 2*t < t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨
    (q<t ∧ 2*q < p*q+1-t ∧ 2*(p*q+1-t)<5*q) := by
  have hmf := two_prime_min hp hq hpq
  have h3 : ¬3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by decide) (by omega)
  have h3' : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  have h3t : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  rcases lt_trichotomy (3^(k+1)*p) q with h|h|h
  · have hl := larger_minFac hq hp.one_lt ho h3 h he
    rw [hp.minFac_eq] at hl
    exact Or.inl ⟨hl,h,large_factor_window hq hp.one_lt ho h3 ht h he⟩
  · have hh := hq.eq_one_or_self_of_dvd p (by rw [← h];exact dvd_mul_left _ _)
    omega
  have hp1 := middle_odd_factor (s:=0) hq hp.one_lt ho h3 hpq h (by simpa using he)
  rw [hp.minFac_eq] at hp1
  have hpt := lt_of_le_of_ne hp1 (fun hh => h3 (hh.symm ▸ h3t))
  right
  rcases (semiprime_window hp hq (by omega) hpq he).2 with ⟨hu,_⟩|⟨hu,_⟩
  · right
    have hh := rough_top (by nlinarith : 1 < p*q) h3' (by omega) hu he
    rw [hmf,Nat.mul_div_cancel_left _ hp.pos] at hh
    exact ⟨by nlinarith,hh⟩
  left
  rw [mul_assoc] at hu
  have hD := Nat.mul_le_mul_left (3^(k+1)) hp'
  rw [mul_comm (3^(k+1)) 256] at hD
  have hh := separated_window (ho.mul (hq.odd_of_ne_two (by omega))) h3' (mul_comm q p)
    (mul_one (p*q)) (Or.inl ⟨rfl,rfl⟩)
    (show min (3^(k+1)*1) (p*q)=3^(k+1) by rw [mul_one,min_eq_left (by nlinarith)])
    ht (by omega) hD h (by
      intro x y hxy hx hx'
      exact lt_of_le_of_lt (min_le_right _ _) ((semi_middle_rest hp hq hxy hx hx').trans_lt hpt)) he
  exact ⟨hpt,by omega,hh.2.2 (by nlinarith),hh.2.1⟩
#print axioms semiprime_tight
