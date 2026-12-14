import oldall
namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
variable {p q v w N D S T M Z b I J K O L a : ℕ}

theorem y_inj_coprime (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2)
    (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  have hq' : 0 < q := by omega
  have hp' := hp.pos
  have hval (r : ℕ) (i : Box I J K) : (yCoord p q O i).factorization r =
      i.1.val*Nat.factorization 2 r + i.2.1.val*p.factorization r +
      (O+i.2.2.val)*q.factorization r := by
    unfold yCoord val
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  intro i j he
  have hf (r : ℕ) := (hval r i).symm.trans ((congrArg (fun x : ℕ => x.factorization r) he).trans (hval r j))
  have h1 : i.1.val = j.1.val := by
    simpa [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hq2),
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp (prime_odd hp hp2))]
      using hf 2
  have h2 : i.2.1.val = j.2.1.val := by
    simpa [h1,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp hpq)] using hf p
  unfold yCoord val at he
  rw [h1,h2] at he
  have h3 := (pow_right_strictMono₀ hq).injective
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem box_count_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos (by omega : 0 < q) hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj_coprime (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv (by omega : 0 < q) hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos (by omega : 0 < q)) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_absurd_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_count_general hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := (by omega : 0 < q)
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj_coprime hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq).injective h)) ?_ ?_
    (fun i s => height_two hv hq' hb hm hz hd i s.isLt.le)
    (sum_good hp' hq' hv ho hJ hg) (shift_good hp' hq' hv ho hJ hg) ?_ ?_
  · intro i
    simpa using zcap (w := w) hz i (Nat.zero_le _)
  · intro s
    have he : s.val*M ≤ v*D := (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (Nat.le_add_right M (b*Z))).trans hd
    simpa [slope,scale] using exp_bound hv he
  · intro s
    have he : s.val*(0+b*Z) ≤ v*D :=
      (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (by omega : 0+b*Z ≤ M+b*Z)).trans hd
    simpa [mul_assoc] using height_bound hv hq' hb he
  · change ((points v N w O I J K).offDiag.image delta).card ≤ 8*(points v N w O I J K).card
    rw [hc]; exact few ho
  · exact hbig.trans_eq hc.symm

set_option maxHeartbeats 900000 in
theorem pair_gap_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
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
  refine box_absurd_general hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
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


#print axioms pair_gap_general
end PrimeCollision.PairGrid
