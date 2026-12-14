import rect
namespace PrimeCollision.RealGrid

theorem ratio_ceil {v N : ℕ} (hv : 0 < v) (hn : v ≤ N) :
    ∃ b : ℕ, 0 < b ∧ N ≤ v*b^2 ∧ v*b^2 ≤ 4*N := by
  let a := Nat.sqrt (N/v)
  refine ⟨a+1,by omega,?_,?_⟩
  · apply le_of_lt
    rw [mul_comm v,← Nat.div_lt_iff_lt_mul hv,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ N/v := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right v he).trans (Nat.div_mul_le_self _ _)
  have ha : 0 < a := Nat.sqrt_pos.mpr (Nat.div_pos hn hv)
  have hu : (a+1)^2 ≤ 4*(a*a) := by nlinarith
  nlinarith only [Nat.mul_le_mul_left v hu,hd]

theorem upper_exp {D : ℕ} (hd : 16 ≤ D) : 128*D ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih => rw [pow_succ]; omega

theorem large_grid {m R S T : ℕ} (hs : 0 < S) (hr : 0 < R)
    (hm : m = 6*S*R) (ht : T = R^2*S) :
    (2*m+R)*(T+R^2*S) < R*(m*m) := by
  rw [hm,ht]
  have h : 0 < S*R^3 := by positivity
  have hu := Nat.mul_le_mul_left (S*R^3) (show 1 ≤ S from hs)
  nlinarith only [h,hu]

theorem fit_close {v N b L D : ℕ} (hv : 2^40*L^2 ≤ v) (_hl : 2 ≤ L)
    (hb : v*b^2 ≤ 4*N) (hb' : 0 < b) (hd : D = 2^33*b^2*L^2) : 8*D+L ≤ N := by
  rw [hd]
  have h1 := (Nat.mul_le_mul_right (b^2) hv).trans hb
  have h2 : L ≤ L^2*b^2 := (Nat.le_self_pow (by decide) L).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith only [h1,h2]

theorem fit_abscissa {v N b L I J : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hb : v*b^2 ≤ 4*N) (hj : J ≤ N) (hi : I = b^2*J) :
    2*I*v ≤ 2^(4*L) := by
  have hu : 2*I*v ≤ 8*N^2 := by
    rw [hi]
    nlinarith only [Nat.mul_le_mul_right J hb,Nat.mul_le_mul_right N hj]
  refine hu.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL 2)).trans ?_)
  rw [← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


set_option maxHeartbeats 800000 in
theorem near_power {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hb : 2^N-p^v ≤ 2^L) :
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
  have hfit := fit_close hv hl hhi hb' (show D = 2^33*b^2*L^2 by unfold D S; ring)
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N :=
    (Nat.mul_le_mul_left _ hb).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hfit)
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

#print axioms near_power
end PrimeCollision.RealGrid

