import PrG
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def primes (n l k D : ℕ) : Finset ℕ :=
  (Finset.range (n+l)).filter fun p => p.Prime ∧ k ≤ p ∧ D ≤ p ∧ p ≠ 17

def factor (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l k D, p ^ gain n l p

theorem cop {p b : ℕ} (hp : p.Prime) (hb : b.Prime) (hne : p ≠ b) :
    IsCoprime (p:GaussianInt) (b:GaussianInt) := by
  simpa using (((Nat.coprime_primes hp hb).mpr hne).isCoprime.map (Int.castRingHom GaussianInt))

theorem combined (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^fee (selected f).card * (factor n l k D : GaussianInt) ∣
      ((mat n l k D c).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l k D) := (Finset.mem_filter.mp h).2
  simp only [factor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (det_factor n c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact minor_dvd (hp h).1 (hp h).2.1 (hp h).2.2.1 n c f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.2.2.symm
    norm_num at e
    exact e.pow

theorem lower (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D c).submatrix f id).det ≠ 0) :
    (17:ℝ)^fee (selected f).card * (factor n l k D:ℝ) ≤
      mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨a,ha⟩ := combined n c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul,mag_mul]
  have e (m : ℕ) : mag (m:GaussianInt) = (m:ℝ) := by
    simp [mag]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    simpa using e (17^m)
  rw [g,e]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

end
end OMA.A274721.Interpolation.PrimeFactor
