import BaJ
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem common_abs (Q K : ℕ) (c : GaussianInt) :
    mag (common Q K c) = 17^(shared Q K) * mag c ^ ((6*K-116*Q)+(7*K-116*Q)) := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm (shared Q K) 2,pow_mul,h1,mul_assoc,← pow_add]

theorem den_abs (Q : ℕ) (c : GaussianInt) :
    ‖ι (den Q c)‖ = 17^(64*Q) * mag c ^ 12 := by
  rw [den,map_mul,map_mul,map_pow,map_pow,map_pow,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_pow,length_star,← pow_add,show 32*Q+96*Q=2*(64*Q) by omega,pow_mul,Near.norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : n = 128*Q) :
    ∃ f : Col K ↪ Rows Q, 1 ≤ (17^(pay Q) * mag c ^ (232*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := shared_divisor hq hk c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common Q K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral Q K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral Q K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol Q c j * ((grid n Q K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  have hx : 64*Q*K = shared Q K + pay Q := by
    rw [shared,Nat.sub_add_cancel]
    unfold pay
    have u := congrArg (fun i => i*Q) hk
    have v := Nat.mul_le_mul_right Q hq
    nlinarith
  rw [den_abs,common_abs,← mul_assoc,mul_pow,← pow_mul (17:ℝ),← pow_mul (mag c),
    hx,pow_add,show 12*K = ((6*K-116*Q)+(7*K-116*Q))+(232*Q-K) by omega,
    pow_add (mag c)]
  ring

end
end OMA.A274721.Bands
