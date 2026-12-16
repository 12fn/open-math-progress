import Amaximal
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma fix_constant {g b m L V : ℕ} (hL : 0 < L) (he : g*m = b+L) :
    ∃ c D : ℕ, g*c = b+D ∧ ∀ p ∈ goodPrimes (2*g*b) V,
      (¬p ∣ g ∧ ¬p ∣ b ∧ ¬p ∣ D) ∧
      ((p ∣ L → p ∣ c) ∧ (¬p ∣ L → c ≡ m [MOD p])) := by
  let P := modulus (2*g*b*L) V
  have hp0 : 0 < P := Nat.pos_of_ne_zero (modulus_sqfree _ _).ne_zero
  have ht := Nat.totient_pos.mpr hp0
  have hcp : P.Coprime L := by
    apply Nat.coprime_of_dvd
    intro p hp hd hpl
    have hh : p ∈ goodPrimes (2*g*b*L) V := by
      rw [← good_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,hp0.ne'⟩
    exact (good_mem hh).2.2 (dvd_mul_of_dvd_right hpl _)
  let c := m * L^(Nat.totient P)
  have hmc : m ≤ c := Nat.le_mul_of_pos_right _ (by positivity)
  have hd : b ≤ g*c := le_trans (by omega : b ≤ g*m) (Nat.mul_le_mul_left _ hmc)
  let D := g*c-b
  have heq : g*c = b + D := by unfold D; omega
  refine ⟨c,D,heq,?_⟩
  intro p hp
  obtain ⟨hpr,hle,hn⟩ := good_mem hp
  have hnd := hn
  simp only [hpr.dvd_mul,not_or] at hnd
  have hdiv (h : p ∣ L) : p ∣ c :=
    dvd_mul_of_dvd_right (dvd_pow h ht.ne') _
  have hmod (h : ¬p ∣ L) : c ≡ m [MOD p] := by
    have hpm : p ∈ goodPrimes (2*g*b*L) V := mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hle,hpr⟩,fun hd => (hpr.dvd_mul.mp hd).elim hn h⟩
    rw [← good_factors] at hpm
    have hpow := Nat.ModEq.pow_totient hcp.symm
    simpa only [mul_one] using (hpow.of_dvd (Nat.dvd_of_mem_primeFactors hpm)).mul_left m
  refine ⟨⟨hnd.1.2,hnd.2,?_⟩,hdiv,hmod⟩
  intro hD
  by_cases hl : p ∣ L
  · have hc : p ∣ g*c := dvd_mul_of_dvd_right (hdiv hl) _
    rw [heq] at hc
    exact hnd.2 ((Nat.dvd_add_iff_left hD).mpr hc)
  · have hh := (hmod hl).mul_left g
    rw [heq,he] at hh
    have hd' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) hh
    exact hl ((hd'.dvd_iff (dvd_refl _)).mp hD)

#print axioms fix_constant
