import OddHarm
open Finset OMA.S_oeis_a268298
namespace A268298

lemma coeff_partial_harm {p t j : ℕ} (hp : p.Prime)
    (hd : (p:ℤ)^2 ∣ oddCoeff p t) (hj : t/p+t%p=p*j) :
    (p:ℤ) ∣ (j:ℤ)-↑(t%p)*partialH p (t%p)+↑(t/p^3)-(if t ≤ p^3 then 1 else 0) := by
  have h := choose_harm (A:=t/p) hp (Nat.mod_lt t hp.pos)
  rw [mul_comm (t/p),Nat.div_add_mod] at h
  have h1 : (↑(t/p):ℤ)+↑(t%p)=p*(j:ℤ) := by exact_mod_cast hj
  have h2 : (↑(t/p):ℤ)*p+↑(t%p)=t := by rw [mul_comm];exact_mod_cast Nat.div_add_mod t p
  have h3 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply (mul_dvd_mul_iff_left h3).mp
  rw [← sq]
  have hh := dvd_add hd h.dvd
  rw [oddCoeff] at hh
  let H := partialH p (t%p)
  have hx : (p:ℤ)^2 ∣ (p:ℤ)^2 * (j+j*H+↑(t/p)) := dvd_mul_right _ _
  convert! dvd_sub hh hx using 1
  unfold H
  linear_combination (1+(p:ℤ))*h2 - (1+p+p*partialH p (t%p))*h1

theorem odd_harmonic_digit {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 2 ≤ s) (hn : ¬p^(s-1) ∣ 3^(k+1)-1) (he : a (3^k*p^(2*s+1))=1) :
    let t := 3^(k+1)
    ∃ j : ℕ, t/p+t%p=p*j ∧
      (p:ℤ) ∣ (j:ℤ)-↑(t%p)*partialH p (t%p)+↑(t/p^3)-(if t ≤ p^3 then 1 else 0) := by
  let t := 3^(k+1)
  have h := (pure_odd_obstruction hp hp3 hp2 (by omega : 0 < s) he).2
  have h1 : p ∣ t+t/p := by
    rcases h with h|⟨v,hv,_⟩
    · exact h.1
    exact (hn ((pow_dvd_pow _ (Nat.sub_le s 1)).trans ⟨v,hv⟩)).elim
  have hd : p ∣ t/p+t%p := (Nat.dvd_add_left (dvd_mul_right p (t/p))).mp (by
    rw [add_comm (t/p),add_right_comm,Nat.mod_add_div];exact h1)
  obtain ⟨j,hj⟩ := hd
  exact ⟨j,hj,coeff_partial_harm hp (odd_second hp hp3 hp2 hs hn he) hj⟩
#print axioms odd_harmonic_digit
