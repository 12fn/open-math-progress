import box
namespace PrimeCollision.PairGrid
open Plane
variable {p q a b v w N L D S T M Z I J K H : ℕ}

theorem cube_exp (hd : 16 ≤ D) : D^3 ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    have ht := Nat.pow_le_pow_left (by omega : 16*(d+1) ≤ 17*d) 3
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ 2 d]
    omega

theorem ranks (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T) :
    12*(T+16*D) < S*T ∧ 12*((T+16*D)*(T+16*D)) < S*(T*T) := by
  have h1 : T+16*D ≤ 129*L*T := by
    rw [hd]
    nlinarith only [Nat.le_mul_of_pos_left T (by omega : 0 < L)]
  rw [hs]
  have hl' : 0 < L*T := by positivity
  have hu := Nat.mul_le_mul_right (L*T) (show 1 ≤ L by omega)
  constructor
  · nlinarith only [hu,h1,hl']
  nlinarith only [Nat.mul_le_mul h1 h1,show 0 < L^2*T^2 by positivity]

theorem size_bound (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T)
    (hD : S ≤ D) (hm : 0 < M) (hz : 0 < Z)
    (hm' : 2*M ≤ 2^(8*L)) (hz' : 2*Z ≤ 2^(8*L)) : Sizes S T D M Z := by
  have hh : 16 ≤ D := by rw [hd]; nlinarith
  have ht' : T ≤ D := by rw [hd]; exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h1,h2⟩ := ranks hl ht hs hd
  refine ⟨by omega,hm,hz,?_,?_,?_,h1,h2⟩
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hm' _
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hz' _
  · exact (Nat.mul_le_mul hD (Nat.mul_le_mul ht' ht')).trans
      ((show D*(D*D) = D^3 by ring).trans_le (cube_exp hh))

theorem axis_cap (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv : v ≤ 2^L)
    (hi : I ≤ N) : 2*(16*I*v) ≤ 2^(8*L) := by
  calc
    _ ≤ 2*(16*2^L*2^L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hi.trans hn)) hv)
    _ = 2^(5+L+L) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem point_count (hH : H = 2^104*L^6)
    (hI : I = a*b*H) (hJ : J = b*H) (hK : K = a*H)
    (hs : S = 2^20*L^2) (ht : T = 16*I*(2^20*L)) :
    128*(4*(S*T))^2 ≤ I*(J*K) := by
  rw [hs,ht]
  have he : I*(J*K) = H*I^2 := by rw [hI,hJ,hK]; ring
  rw [he,hH]
  nlinarith only [show 0 ≤ L^6*I^2 by positivity]

def cost (a b L : ℕ) := 2^131*a*b*L^8

set_option maxHeartbeats 900000 in
theorem pair_gap (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2^b) (hv : 0 < v)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv' : v ≤ 2^L)
    (hn' : N ≤ 4*a*v) (hw : b*w ≤ 8*a*v) (hc : cost a b L ≤ N) :
    ¬ Gap (cost a b L) (p^v*q^w) (2^N) := by
  let H := 2^104*L^6
  let I := a*b*H
  let J := b*H
  let K := a*H
  let S := 2^20*L^2
  let T := 16*I*(2^20*L)
  let D := cost a b L
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hki : K ≤ I := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ hb)
  have hsk : S ≤ K := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    unfold H S
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D = 128*I*S := by unfold D cost I S H; ring
  have hd' : D = 8*L*T := by rw [hd]; unfold T S; ring
  have hi : I ≤ D := by rw [hd]; nlinarith
  have hsd : S ≤ D := hsk.trans (hki.trans hi)
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd' hsd
    (show 0 < 8*I*v by positivity) (show 0 < 16*K*v by positivity)
    ((show 2*(8*I*v) ≤ 2*(16*I*v) by nlinarith).trans (axis_cap hl hn hv' (hi.trans hc)))
    (axis_cap hl hn hv' (hki.trans (hi.trans hc)))
  have hbig := point_count (show H = 2^104*L^6 from rfl) (show I = a*b*H from rfl)
    (show J = b*H from rfl) (show K = a*H from rfl) (show S = 2^20*L^2 from rfl)
    (show T = 16*I*(2^20*L) from rfl)
  intro hg
  refine box_contra hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
  · unfold J K
    nlinarith only [Nat.mul_le_mul_right H hw]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
    have h := hd.symm.trans_le (hc.trans hn')
    unfold I at h
    unfold J
    nlinarith only [h,show 0 ≤ a*b*H*S by positivity]
  · have h := Nat.mul_le_mul_left J hn'
    have he : a*J = I := by unfold I J; ring
    nlinarith only [h,congrArg (· * v) he,show 0 ≤ I*v by positivity]
  · rw [mul_assoc 16]
    nlinarith only [Nat.mul_le_mul_right v hsk,show 0 ≤ K*v by positivity]
  · rw [hd]
    have he : b*K = I := by unfold K I; ring
    nlinarith only [congrArg (· * (v*S)) he,show 0 ≤ I*v*S by positivity]

#print axioms pair_gap
end PrimeCollision.PairGrid
