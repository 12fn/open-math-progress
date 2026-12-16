import RH
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def strength (n l p k D : ℕ) :=
  max (best n l p k D) (if p ≤ k then periodGain n l p k D else 0)

def divisor (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l, p ^ strength n l p k D

theorem strength_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^strength n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  unfold strength
  rcases le_total (best n l p k D) (if p ≤ k then periodGain n l p k D else 0) with h|h
  · rw [max_eq_right h]
    split
    · exact period_dvd hp (by assumption) _ _ _
    · simp
  · rw [max_eq_left h]
    exact best_dvd hp _ _ _

theorem dominates (n l p k D : ℕ) : fullGain n l p k D ≤ strength n l p k D := by
  unfold fullGain strength
  apply max_le_max _ le_rfl
  split
  next eq =>
    refine le_trans ?_ (best_lower (r:=1) (t:=1) (by omega) (by omega) n l p)
    simp [gain_eq,value,Nat.sub_eq_zero_of_le eq.1,Nat.sub_eq_zero_of_le eq.2]
  next => exact Nat.zero_le _

theorem factor_le (n l k D : ℕ) : PrimeFactor.factor n l k D ≤ divisor n l k D := by
  apply Finset.prod_le_prod'
  intro p h
  have hp := (Finset.mem_filter.mp h).2.1
  exact Nat.pow_le_pow_right hp.pos (dominates n l p k D)

open OMA.A274721.Interpolation.Shifted (charge)

theorem joint (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^charge l r (selected f).card * (divisor n l k D : GaussianInt) ∣
      ((mat n l k D (J^r*c)).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l) := (Finset.mem_filter.mp h).2
  simp only [divisor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (Shifted.det_factor n r c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact strength_dvd (hp h).1 n (J^r*c) f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.symm
    norm_num at e
    exact e.pow

theorem minor_lower (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D (J^r*c)).submatrix f id).det ≠ 0) :
    (17:ℝ)^charge l r (selected f).card * (divisor n l k D:ℝ) ≤
      mag ((mat n l k D (J^r*c)).submatrix f id).det := by
  obtain ⟨a,ha⟩ := joint n r c f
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
end OMA.A274721.Interpolation.Layers
