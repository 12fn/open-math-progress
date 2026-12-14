import Mathlib
namespace OMA.A225775
open ArithmeticFunction

def SigmaOddResidue (n s : ℕ) : Prop :=
  n % 8 = 1 ∨ (n % 8 = 3 ∧ s % 4 = 0) ∨
    (n % 8 = 5 ∧ s % 2 = 0) ∨ (n % 8 = 7 ∧ s % 8 = 0)

lemma prime_add_one_dvd_odd_sigma (p k : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * k + 2), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p + 1 ∣ p ^ (2 * k + 2) + p ^ (2 * k + 2 + 1) := by
      refine ⟨p ^ (2 * k + 2), ?_⟩
      rw [pow_succ]
      ring
    simpa [Nat.add_assoc] using Nat.dvd_add ih hpair

lemma odd_square_mod_eight {p : ℕ} (hp : Odd p) : p ^ 2 % 8 = 1 := by
  have hp' := Nat.odd_iff.mp hp
  have hrem : p % 8 < 8 := Nat.mod_lt _ (by decide)
  have hpmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hpmod with h | h | h | h <;> simp [Nat.pow_mod, h]

lemma odd_power_mod_eight {p k : ℕ} (hp : Odd p) :
    p ^ (2 * k + 1) % 8 = p % 8 := by
  have hs := odd_square_mod_eight hp
  rw [pow_succ, pow_mul]
  simp [Nat.mul_mod, Nat.pow_mod, hs]

lemma sigma_odd_prime_power_residue {p e : ℕ} (hp : p.Prime) (hodd : Odd (p ^ e)) :
    SigmaOddResidue (p ^ e) (sigma 1 (p ^ e)) := by
  by_cases he : e = 0
  · subst e
    exact Or.inl (by simp)
  have hpodd : Odd p := by
    exact (Nat.odd_pow_iff he).mp hodd
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have heq : e = 2 * k := by omega
    rw [heq, pow_mul]
    simp [Nat.pow_mod, odd_square_mod_eight hpodd]
  · have heq : e = 2 * k + 1 := by omega
    have hsig : p + 1 ∣ sigma 1 (p ^ e) := by
      rw [sigma_one_apply_prime_pow hp, heq]
      exact prime_add_one_dvd_odd_sigma p k
    have hnmod : p ^ e % 8 = p % 8 := by
      rw [heq]
      exact odd_power_mod_eight hpodd
    have hpmod := Nat.odd_iff.mp hpodd
    have hrem : p % 8 < 8 := Nat.mod_lt _ (by decide)
    have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hcases with h | h | h | h
    · exact Or.inl (hnmod.trans h)
    · right; left
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 4 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig
    · right; right; left
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 2 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig
    · right; right; right
      refine ⟨hnmod.trans h, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
      apply dvd_trans (show 8 ∣ p + 1 from Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hsig


lemma sigmaOddResidue_mod (n s : ℕ) :
    SigmaOddResidue n s ↔ SigmaOddResidue (n % 8) (s % 8) := by
  simp only [SigmaOddResidue, Nat.mod_mod,
    Nat.mod_mod_of_dvd s (by decide : 4 ∣ 8),
    Nat.mod_mod_of_dvd s (by decide : 2 ∣ 8)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sigmaOddResidue_mul_fin : ∀ a b s t : Fin 8,
    SigmaOddResidue a s → SigmaOddResidue b t →
      SigmaOddResidue ((a : ℕ) * b) ((s : ℕ) * t) := by
  unfold SigmaOddResidue
  decide

lemma sigmaOddResidue_mul {a b s t : ℕ} (ha : SigmaOddResidue a s)
    (hb : SigmaOddResidue b t) : SigmaOddResidue (a * b) (s * t) := by
  have hh := sigmaOddResidue_mul_fin
    ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
    ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨t % 8, Nat.mod_lt _ (by decide)⟩
    ((sigmaOddResidue_mod a s).mp ha) ((sigmaOddResidue_mod b t).mp hb)
  apply (sigmaOddResidue_mod (a*b) (s*t)).mpr
  apply (sigmaOddResidue_mod _ _).mp at hh
  simpa [Nat.mul_mod] using hh

lemma sigma_odd_residue (n : ℕ) (hn : Odd n) : SigmaOddResidue n (sigma 1 n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at hn
  | prime_pow p e hp => exact sigma_odd_prime_power_residue hp hn
  | coprime a b ha₁ hb₁ hab ha hb =>
    rw [Nat.odd_mul] at hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    exact sigmaOddResidue_mul (ha hn.1) (hb hn.2)

lemma sigma_mod_eight_of_seven {n : ℕ} (hn : n % 8 = 7) : sigma 1 n % 8 = 0 := by
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hr := sigma_odd_residue n hodd
  simp [SigmaOddResidue, hn] at hr
  exact hr

end OMA.A225775
