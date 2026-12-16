import SharpC
namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

def common (r K : ℕ) (c : GaussianInt) :=
  (J^(108*r*K) * star J^(108*r*K)) * star c^(15*K) * c^(15*K)

theorem numerator_prod (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (c : GaussianInt) (f : Fin K ↪ Lines K) :
    common r K c ∣ ∏ i, numerator n c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost hr he n f))
    (pow_dvd_pow (star J) (other_cost hr he n f)))
    (pow_dvd_pow (star c) (first_cost hr he f))) (pow_dvd_pow c (other_first hr he f))

theorem shared_divisor (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :
    common r K c ∣ ((integral n K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Lines K := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hr he n c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

theorem common_abs (r K : ℕ) (c : GaussianInt) :
    mag (common r K c) = (17^(108*r) * mag c ^ 30)^K := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm (108*r*K) 2,pow_mul,h1,mul_assoc,← pow_add,mul_pow,
    ← pow_mul,← pow_mul,show 15*K+15*K=30*K by omega]

theorem den_abs (he : K = 128*r) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^(219*r) * mag c ^ 64 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,
    show spanE K = 2*(219*r) by unfold spanE; omega,pow_mul,Near.norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10000 ≤ r) (he : K = 128*r) (hn : 9*K ≤ n) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^(111*r) * mag c ^ 34)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  have hk : 100000 ≤ K := by omega
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  obtain ⟨x,hx⟩ := shared_divisor hr he n c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common r K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral n K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hk _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs he,common_abs,← mul_assoc,← mul_pow]
  congr 2
  rw [show 219*r = 108*r+111*r by omega,pow_add,show 64=30+34 by decide,pow_add]
  ring

end
end OMA.A274721.Sharp
