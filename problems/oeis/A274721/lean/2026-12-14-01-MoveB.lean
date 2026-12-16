import MoveA
namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

theorem det_factor (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17 : GaussianInt)^charge l r (selected f).card ∣ ((mat n l k D (J^r*c)).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := selected f
  let A := mat n l k D (J^r*c)
  rw [← Equiv.prod_comp σ.symm (fun i => ((mat n l k D (J^r*c)).submatrix f id) (σ i) i)]
  simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s))
  have h : (∏ j ∈ s, J^(index r (σ.symm j)) * star J^(index r (reflect l (σ.symm j)))) ∣
      ∏ j ∈ s, A (f j) (σ.symm j) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact cell _ _ _ _ (Finset.mem_filter.mp hj).2
  apply dvd_trans _ h
  rw [← pi_star,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul (pow_dvd_pow _ (lower_sum r s σ.symm))
    (pow_dvd_pow _ (lower_sum r s (σ.symm.trans (reflect l))))


theorem combined (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^charge l r (selected f).card * (PrimeFactor.factor n l k D : GaussianInt) ∣
      ((mat n l k D (J^r*c)).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l) := (Finset.mem_filter.mp h).2
  simp only [PrimeFactor.factor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (det_factor n r c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact full_dvd (hp h).1 n (J^r*c) f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.symm
    norm_num at e
    exact e.pow

theorem lower (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D (J^r*c)).submatrix f id).det ≠ 0) :
    (17:ℝ)^charge l r (selected f).card * (PrimeFactor.factor n l k D:ℝ) ≤
      mag ((mat n l k D (J^r*c)).submatrix f id).det := by
  obtain ⟨a,ha⟩ := combined n r c f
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
end OMA.A274721.Interpolation.Shifted
