import Extra
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}
open OMA.A274721.Bands
theorem lower_extra {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : n = 128*Q) :
    ∃ f : Col K ↪ Rows Q, 2^(17*(Q*Q)) ≤ (17^(pay Q) * mag c ^ (232*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := joint_factor hq hk c f (Primes.band Q) (fun _ => 4*Q-144)
    (fun p hp => (Primes.beam p hp).1) (fun p hp =>
      band_gain (by omega) hk (Primes.beam p hp).2.1 (Primes.beam p hp).2.2 f)
  change _ = common Q K c * (Primes.extra Q : GaussianInt) * x at hx
  rw [mul_assoc] at hx
  have hz : (2:ℝ)^(17*(Q*Q)) ≤ mag (Primes.extra Q : GaussianInt) := by
    unfold mag
    rw [map_natCast,Complex.norm_natCast]
    exact Primes.extra_bound hq
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero,mul_zero] at hx; contradiction
  have pos : 0 < mag (common Q K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  apply le_trans (b:=mag (((integral Q K c).submatrix f id).det))
  · rw [hx,mag_mul,mag_mul]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hnz))) pos.le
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
end OMA.A274721.Gap
