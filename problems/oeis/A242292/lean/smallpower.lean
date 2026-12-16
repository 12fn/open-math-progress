import bivar
import fdiff

namespace PrimeCollision.ZeroGrid
open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

variable {T S p n m w d Z R : ℕ}

def bpoly (c : Coef T S) : ℚ[X][Y] :=
  ∑ i, monomial i.2.val (monomial i.1.val (c i : ℚ))

theorem bcoeff (c : Coef T S) (j : Fin T × Fin S) :
    ((bpoly c).coeff j.2.val).coeff j.1.val = (c j : ℚ) := by
  unfold bpoly
  rw [finsetSum_coeff,finsetSum_coeff]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_monomial]
    split
    next he =>
      have hne : i.1.val ≠ j.1.val := fun h => hij (Prod.ext (Fin.ext h) (Fin.ext he))
      rw [coeff_monomial,if_neg hne]
    next => simp
  · simp

theorem bpoly_nonzero {c : Coef T S} (hc : c ≠ 0) : bpoly c ≠ 0 := by
  intro h
  apply hc
  funext j
  have := bcoeff c j
  simp [h] at this
  change c j = 0
  exact_mod_cast this.symm

theorem bpoly_X (c : Coef T S) : degX (bpoly c) ≤ T := by
  unfold degX bpoly
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Bivariate.swap_monomial_monomial]
  exact (natDegree_monomial_le _).trans i.1.isLt.le

theorem bpoly_Y (c : Coef T S) : (bpoly c).natDegree ≤ S := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans i.2.isLt.le

theorem bpoly_eval (c : Coef T S) (x y : ℕ) :
    (bpoly c).evalEval (x:ℚ) (y:ℚ) = (polyVal c x y : ℚ) := by
  unfold bpoly polyVal
  rw [evalEval_finsetSum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_C,eval_monomial,evalEval_pow,evalEval_X]
  push_cast
  ring


theorem grid_congr (h : p^w ∣ 2^n-n) (i : ℕ × ℕ) :
    yy n i ≡ 2^(xx n i) [MOD p^w] := by
  have he := (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h
  unfold xx yy
  rw [pow_add,mul_comm i.2,pow_mul]
  exact (he.pow _).mul_left _

theorem grid_upper (hn : 0 < n) (hm : m ≤ n) {i : ℕ × ℕ} (hi : i ∈ square m) :
    xx n i ≤ n^2 ∧ yy n i ≤ 2^m*n^m := by
  obtain ⟨h1,h2⟩ := mem_square.mp hi
  unfold xx yy
  constructor
  · calc
      _ ≤ n + i.2 * n := Nat.add_le_add_right (h1.le.trans hm) _
      _ = (i.2 + 1) * n := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (h2.trans_le hm)
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
      (Nat.pow_le_pow_right hn h2.le)

theorem grid_modulus_bound {q : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(d*(T+w)) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^m*n^m)^S)) := by
  obtain ⟨c,hc,hsize,he⟩ := poly_exists hp hd hd' hcard
  obtain ⟨i,hi,hi'⟩ := grid_nonzero hn hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal c (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  have hv := he (xx n i)
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) c (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  obtain ⟨hx,hy⟩ := grid_upper hn hm hi
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem square_parameters {L : ℕ} (hs : S = 40*d*L) (hs' : 0 < S)
    (hl : 0 < L) (hr : R = 6*S) (ht : T = R^2*S) (hm : m = R^2)
    (hwt : w ≤ 16*L*T) :
    (2*m+R)*(T+R^2*S) < R*(m*m) ∧ w*(d*(T+w)) < (w/2+1)*(T*S) := by
  have ht' : 0 < T := by rw [ht,hr]; positivity
  constructor
  · rw [hm,ht,hr]
    have hp : 0 < (S:ℕ)^4 := by positivity
    nlinarith only [hp,Nat.mul_le_mul_left (S^4) (show 1 ≤ S from hs')]
  calc
    w*(d*(T+w)) ≤ (w/2+1)*2*(d*(T+w)) := Nat.mul_le_mul_right _ (by omega)
    _ < (w/2+1)*(T*S) := by
      rw [mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      have hd' : 0 < d := by by_contra! he; simp [hs,Nat.eq_zero_of_le_zero he] at hs'
      rw [hs]
      nlinarith only [Nat.mul_le_mul_left d hwt,Nat.mul_le_mul_left (d*T) hl,
        (show 0 < d*T by positivity)]

theorem square_size {L : ℕ} (hl : 0 < L) (hl' : n ≤ 2^L) (hs : 0 < S)
    (hm : 0 < m) (ht : T = m*S) :
    T*S*(Z*((n^2)^T * (2^m*n^m)^S)) ≤ Z*2^(6*L*T) := by
  have ht' : 0 < T := by rw [ht]; positivity
  have h1 : T*S ≤ 2^(2*L*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hm
    apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le : T ≤ 2^T)
      (Nat.lt_two_pow_self.le : S ≤ 2^S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hs',Nat.le_mul_of_pos_left T hl])
  have h2 : (n^2)^T ≤ 2^(2*L*T) := by
    rw [pow_mul 2 (2*L),mul_comm 2 L,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hl' _) _
  have h3 : (2^m*n^m)^S ≤ 2^(2*L*T) := by
    rw [ht,← mul_assoc,pow_mul 2 (2*L*m),pow_mul 2 (2*L),mul_comm 2 L,pow_mul,sq,mul_pow (2^L) (2^L)]
    have hu : 2 ≤ 2^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L from hl)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_left hl' _)) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*L*T = 2*L*T + (2*L*T + 2*L*T) by ring, pow_add, pow_add]
  ring



theorem square_cancel {L : ℕ} (hp : p ≤ 2^L) (hl : 0 < L) (ht : 0 < T)
    (hh : p^w ≤ p^(w/2+1)*2^(6*L*T)) (hp' : 0 < p) : p^w < 2^(16*L*T) := by
  have hleft := Nat.pow_le_pow_left hh 2
  rw [sq (p^w),mul_pow,← pow_mul,← pow_mul] at hleft
  have he : p^((w/2+1)*2) ≤ p^w * 2^(2*L) := by
    rw [mul_comm 2 L,pow_mul 2 L]
    exact (Nat.pow_le_pow_right hp' (by omega : (w/2+1)*2 ≤ w+2)).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2))
  apply Nat.lt_of_mul_lt_mul_left (a := p^w)
  apply lt_of_le_of_lt (hleft.trans (Nat.mul_le_mul_right _ he))
  rw [mul_assoc,← pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [hl,Nat.le_mul_of_pos_right L ht])



theorem short_period_bound {q v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hp : 2 ≤ p) (hpn : p ≤ n) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  let S := 40*d*L
  let R := 6*S
  let m := R^2
  let T := m*S
  let w := min v (16*L*T)
  have hs : 0 < S := by unfold S; positivity
  have hr : 0 < R := by unfold R; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 < T := by unfold T; positivity
  have hp' : 0 < p := by omega
  rw [show 36864000*d^3*L^4 = 16*L*T by unfold T m R S; ring]
  by_cases hmn : m ≤ n
  · obtain ⟨hbig,hsmall⟩ := square_parameters (d := d) (T := T) (R := R) (m := m)
      rfl hs hl rfl rfl rfl (show w ≤ 16*L*T from min_le_right _ _)
    have hc : (p^w)^(d*(T+w)) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right hp hsmall
    have hh := grid_modulus_bound hn hmn hq hqn hq2 hr hp' hd hd' hc hbig
      ((pow_dvd_pow _ (min_le_left v (16*L*T))).trans h)
    have hw := square_cancel (hpn.trans hnL) hl ht (hh.trans
      (square_size hl hnL hs hm rfl)) hp'
    have hw' : w < 16*L*T := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp w).trans_lt hw)
    have hwe : w = v := by unfold w at *; omega
    rwa [hwe] at hw
  · have hu : n < 16*L*T := (lt_of_not_ge hmn).trans_le ((Nat.le_mul_of_pos_right m hs).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
    exact ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
      (Nat.sub_le _ _)).trans_lt (Nat.pow_lt_pow_right (by decide) hu)



theorem power_of_two_case {j v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2^d-1) (hd' : 0 < d) (hn : n = 2^j) (h : p^v ∣ 2^n-n) :
    p^v ≤ (2^d-1)*(n-j) := by
  have hnj : j < n := hn.symm ▸ Nat.lt_two_pow_self
  have he : 2^n-n = 2^j*(2^(n-j)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hnj.le,← hn]
  have hnp : ¬ p ∣ 2 := fun e => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp e).symm
  rw [he] at h
  have hh := (((hp.coprime_iff_not_dvd.mpr hnp).pow_left v).pow_right j).dvd_of_dvd_mul_left h
  have h1 : p^v ∣ (2^d)^(n-j)-1^(n-j) := by
    rw [one_pow,← pow_mul,mul_comm d,pow_mul]
    exact hh.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have : Fact p.Prime := ⟨hp⟩
  have hx : 1 < 2^d := Nat.one_lt_two_pow hd'.ne'
  have hnj' := (Nat.sub_pos_of_lt hnj).ne'
  have hu := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hx hnj')).ne').mp h1
  rw [padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hx hd (fun h => hnp (hp.dvd_of_dvd_pow h))
    hnj'] at hu
  apply (Nat.pow_le_pow_right hp.pos hu).trans
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) pow_padicValNat_dvd)
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hnj) pow_padicValNat_dvd)

theorem period_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    have hdl : d + L < 36864000*d^3*L^4 := by
      have hu : d*L ≤ d^3*L^4 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.le_self_pow (by decide) _)
      have hv := Nat.le_mul_of_pos_left L hd'
      have hw := Nat.le_mul_of_pos_right d hl
      rw [mul_assoc]
      omega
    apply lt_of_le_of_lt (power_of_two_case hp hp2 hd hd' hj h)
    exact (Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans_lt
      (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) hdl)
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  apply short_period_bound hn hl hnL hq hqn hq2 hp.two_le hpn _ hd' h
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  exact h'



theorem odd_prime_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*(p-1)^3*L^4) := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  exact period_bound hn hl hnL hp hp2 hpn
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he) (Nat.sub_pos_of_lt hp.one_lt) h

#print axioms odd_prime_bound
end
end PrimeCollision.ZeroGrid

