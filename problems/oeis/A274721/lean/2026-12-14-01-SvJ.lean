import SvI
namespace OMA.A274721.Split
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Rotation
variable {K n r : ℕ}

variable {L : ℕ}
theorem first_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    30*L-42 ≤ ∑ i, (f i).1.val := by
  have a := Sharp.floor_sum f (fun x => x.1.val) 6
  have h : (∑ x : Lines K, (6-x.1.val)) = (2*(K/12)+2)*21 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem other_first (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    42*L-42 ≤ ∑ i, (12-(f i).1.val) := by
  have b := first_cost hl he (f.trans (reflect K).toEmbedding)
  have h : 42*L-42 = (30*L-42) + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val+1 ≤ _
  rw [Fin.val_rev]
  omega


def common (r K : ℕ) (c : GaussianInt) :=
  (J^((8*r-8)*K) * star J^((8*r-8)*K)) * star c^(30*r-42) * c^(42*r-42)

theorem numerator_prod (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Fin K ↪ Lines K) :
    common r K c ∣ ∏ i, numerator n c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost hr he hn f))
    (pow_dvd_pow (star J) (other_cost hr he hn f)))
    (pow_dvd_pow (star c) (first_cost hr he f))) (pow_dvd_pow c (other_first hr he f))

theorem shared_divisor (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Col K ↪ Lines K) :
    common r K c ∣ ((integral n K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Lines K := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hr he hn c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

theorem common_abs (hr : 10 ≤ r) (he : K = 12*r) (c : GaussianInt) :
    mag (common r K c) = (17^(8*r-8))^K * mag c ^ (6*K-84) := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm ((8*r-8)*K) 2,pow_mul,h1,mul_assoc,← pow_add,
    ← pow_mul,show 30*r-42+(42*r-42)=6*K-84 by omega]

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10 ≤ r) (he : K = 12*r) (hn : n = 32*(K/12)) :
    ∃ f : Col K ↪ Lines K, 1 ≤ ((17^(8*r+200))^K * mag c ^ (6*K+84)) *
      ‖((grid n K c).submatrix f id).det‖ := by
  have hk : 0 < K ∧ K = 12*(K/12) := by omega
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  obtain ⟨x,hx⟩ := shared_divisor hr he hn c f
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
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs he,common_abs hr he,← mul_assoc,mul_pow,
    show 16*r+192 = (8*r-8)+(8*r+200) by omega,pow_add,mul_pow,← pow_mul (mag c),
    show 12*K = (6*K-84)+(6*K+84) by omega,pow_add (mag c)]
  ring

end
end OMA.A274721.Split
