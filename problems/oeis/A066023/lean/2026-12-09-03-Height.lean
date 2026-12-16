import Mathlib
namespace A066023Investigation

lemma modulus_coprime_base (n : ℕ) : (n^7+1).Coprime n := by
  have h : (n^7).Coprime (n^7+1) := by simp
  exact ((Nat.coprime_pow_left_iff (by decide : 0 < 7) n (n^7+1)).mp h).symm

/-- Removing a common divisor makes every nontrivial solution's numerator exceed n. -/
lemma reduced_height {n m g u v : ℕ}
    (hlo : n < m) (hroot : n^7+1 ∣ m^7+1)
    (hnu : n = g*u) (hmv : m = g*v) : n < v := by
  have hgu : g ∣ n := ⟨u,hnu⟩
  have hcop : (n^7+1).Coprime (g^7) :=
    (Nat.Coprime.of_dvd_right hgu (modulus_coprime_base n)).pow_right 7
  have hdiff : n^7+1 ∣ m^7-n^7 := by
    have hd := Nat.dvd_sub hroot (dvd_refl (n^7+1))
    simpa using hd
  have huv : u < v := by nlinarith
  have hpow : u^7 < v^7 := Nat.pow_lt_pow_left huv (by decide)
  have hfactor : m^7-n^7 = g^7*(v^7-u^7) := by
    rw [hnu,hmv,mul_pow,mul_pow,Nat.mul_sub_left_distrib]
  rw [hfactor] at hdiff
  have hd := hcop.dvd_of_dvd_mul_left hdiff
  have hb := Nat.le_of_dvd (by omega : 0 < v^7-u^7) hd
  by_contra! h
  have hv := Nat.pow_le_pow_left h 7
  omega

lemma gcd_height {n m : ℕ} (hlo : n < m)
    (hroot : n^7+1 ∣ m^7+1) : n < m / n.gcd m := by
  apply reduced_height hlo hroot
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm

/-- In particular, a root divisible by n lies strictly above n squared. -/
lemma square_lower_of_multiple {n m : ℕ} (hn : 0 < n) (hlo : n < m)
    (hroot : n^7+1 ∣ m^7+1) (hdiv : n ∣ m) : n^2 < m := by
  obtain ⟨v,rfl⟩ := hdiv
  have hv := reduced_height hlo hroot (g := n) (u := 1) (by simp) rfl
  nlinarith

end A066023Investigation
#print axioms A066023Investigation.gcd_height
#print axioms A066023Investigation.square_lower_of_multiple
