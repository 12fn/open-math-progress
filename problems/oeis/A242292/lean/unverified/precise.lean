import offset
namespace PrimeCollision.RealGrid
set_option maxHeartbeats 800000 in
theorem near_power_relative {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hm : N ≤ L*v) (hb : 2^(2^44*L^3)*(2^N-p^v) ≤ 2^N) :
    v < 2^40*L^2 := by
  by_contra! hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hp v).trans h)
  obtain ⟨b,hb',hlo,hhi⟩ := ratio_ceil hv' hvn
  let S := 512*L
  let R := 2048*b
  let T := R^2*S
  let J := 12288*S
  let I := b^2*J
  let m := b*J
  let D := 32768*b^2*S^2
  let X := 2*I*v
  have hS : 0 < S := by unfold S; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hI : 0 < I := by unfold I; positivity
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have hX : 0 < X := by unfold X; positivity
  have hJS : J*S ≤ v := by
    unfold J S
    nlinarith only [hv,sq_nonneg L]
  have hJN := ((Nat.le_mul_of_pos_right J hS).trans hJS).trans hvn
  have hD' : D = 4*L*T := by unfold D T R S; ring
  have hfit : b^2 ≤ 4*L := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    nlinarith only [hhi,hm]
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N := by
    apply le_trans _ hb
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold D S
    nlinarith only [Nat.mul_le_mul_right (L^2) hfit,show 0 ≤ L^3 by positivity]
  have hxt : X^T ≤ 2^D := by
    rw [hD',pow_mul 2 (4*L)]
    exact Nat.pow_le_pow_left (fit_abscissa hl hnL hhi hJN rfl) _
  have hsx : S*X ≤ v*D := by
    unfold X I J D
    nlinarith only [show 0 ≤ b^2*S^2*v by positivity]
  have hts : T*S = 128*D := by unfold T R D; ring
  have hD16 : 16 ≤ D := by
    unfold D
    have := Nat.one_le_pow 2 b hb'
    have := Nat.one_le_pow 2 S hS
    nlinarith only [Nat.mul_le_mul (Nat.one_le_pow 2 b hb') (Nat.one_le_pow 2 S hS)]
  have htl : T ≤ D := by rw [hD']; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hmax : I*v+J*N ≤ X := by unfold X I; nlinarith only [Nat.mul_le_mul_left J hlo]
  have hbig := large_grid hS hR (show m = 6*S*R by unfold m J R; ring) (show T = R^2*S by rfl)
  exact real_grid_contradiction hv' h hcost hX hxt hsx (hts.trans_le (upper_exp hD16))
    hD htl (by omega) hS hR (show I*J=m*m by unfold I m; ring) hJS hmax hbig
    (by omega) hq hqp hq2

end PrimeCollision.RealGrid
