import smallpower
import rgrid
namespace PrimeCollision.ZeroGrid
open Finset
noncomputable section

theorem delta_at_mul (d r : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    delta 1 r (fun t => f (d*t)) x = delta d r f (d*x) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [Nat.mul_succ]

theorem poly_class {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (c : Coef T S)
    (hi : ∀ x < T+w, (p:ℤ)^w ∣ polyVal c (d*x) (2^(d*x))) :
    ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  rintro _ ⟨x,rfl⟩
  refine delta_all (r := T+w) (by decide : 0 < 1)
    (fun x => polyVal c (d*x) (2^(d*x))) ?_ (by simpa using hi) x
  intro t
  rw [delta_at_mul d _ (fun x => polyVal c x (2^x))]
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) _) _

theorem class_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hcard : (p^w)^(T+w) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (T+w)) : ZMod (p^w) :=
    (polyVal (liftC a) (d*i.val) (2^(d*i.val)) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_class hd _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩


variable {n p d A J T S Z m w R c : ℕ}

theorem class_modulus_bound {q : ℕ} (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(T+w) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) := by
  obtain ⟨a,hc,hsize,he⟩ := class_exists hp hd hcard
  obtain ⟨i,hi,hi'⟩ := lattice_nonzero hn ha hj hd' hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X a)
      (Nat.mul_le_mul_left _ (bpoly_Y a)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal a (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  obtain ⟨h1,h2,h3⟩ := lat_mem.mp hi
  have hv := he (xx n i) h3
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) a (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  have hx := (grid_upper hn le_rfl (lat_sub ha hj hi)).1
  have hy : yy n i ≤ 2^(A*d)*n^J := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
    (Nat.pow_le_pow_right hn h2.le)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem class_size (hp : 2 ≤ p) (hc : 0 < c) (hn : n ≤ p^c) (_hs : 0 < S)
    (hj : 0 < J) (ht : T = J*S) (hy : 2^(A*d) ≤ p^(c*J)) :
    T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) ≤ Z*p^(6*c*T) := by
  have hp' : 0 < p := by omega
  have h1 : T*S ≤ p^(2*c*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hj
    have hn' (i : ℕ) : i ≤ p^i := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
    apply le_trans (Nat.mul_le_mul (hn' T) (hn' S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp' (by nlinarith only [hs',Nat.le_mul_of_pos_left T hc])
  have h2 : (n^2)^T ≤ p^(2*c*T) := by
    rw [pow_mul p (2*c),mul_comm 2 c,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _
  have h3 : (2^(A*d)*n^J)^S ≤ p^(2*c*T) := by
    rw [ht,← mul_assoc,pow_mul p (2*c*J),show 2*c*J = c*J+c*J by ring,pow_add]
    have hyl : n^J ≤ p^(c*J) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn J
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hy hyl) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*c*T = 2*c*T + (2*c*T + 2*c*T) by ring, pow_add, pow_add]
  ring

theorem class_power {q b v : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hp : 2 ≤ p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hc : 0 < c) (hnc : n ≤ p^c) (hb : 0 < b) (hdb : 2^d ≤ p^(c*b^2))
    (h : p^v ∣ 2^n-n) : v < 36864000*c^4*b^2 := by
  let S := 40*c
  let A := (6*S)^2
  let J := A*b^2
  let R := 6*S*b
  let m := A*b
  let T := J*S
  let w := min v (16*c*T)
  have hp' : 0 < p := by omega
  have hs : 0 < S := by unfold S; positivity
  have ha : 0 < A := by unfold A; positivity
  have hj : 0 < J := by unfold J; positivity
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 < T := by unfold T; positivity
  have hm : A*J = m*m := by unfold J m; ring
  have hy : 2^(A*d) ≤ p^(c*J) := by
    rw [mul_comm A d,pow_mul,show c*J = c*b^2*A by unfold J; ring,pow_mul]
    exact Nat.pow_le_pow_left hdb _
  rw [show 36864000*c^4*b^2 = 16*c*T by unfold T J A S; ring]
  by_cases hfit : A*d ≤ n ∧ J ≤ n
  · have hbig : (2*m+R)*(T+R^2*S) < R*(m*m) := by
      unfold T J m A R
      have hu := Nat.mul_le_mul_right (S^4*b^3) (show 1 ≤ S from hs)
      nlinarith only [hu,show 0 < S^4*b^3 by positivity]
    have hwt : w ≤ 16*c*T := min_le_right _ _
    have hsmall : 2*(T+w) < T*S := by
      unfold S
      nlinarith only [Nat.le_mul_of_pos_left T hc,hwt,ht]
    have hcard : (p^w)^(T+w) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_lt_pow_right hp
      apply lt_of_le_of_lt (Nat.mul_le_mul_right (T+w) (by omega : w ≤ (w/2+1)*2))
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hsmall (by omega)
    have hu := class_modulus_bound hn hfit.1 hfit.2 hm hq hqn hq2 hr hp' hd hd' hcard hbig
      ((pow_dvd_pow _ (min_le_left v (16*c*T))).trans h)
    have hv := hu.trans (class_size hp hc hnc hs hj rfl hy)
    rw [← pow_add] at hv
    have he := (Nat.pow_le_pow_iff_right hp).mp hv
    have : 0 < c*T := by positivity
    have hw : w < 16*c*T := by rw [mul_assoc 6] at he; rw [mul_assoc 16]; omega
    unfold w at hw
    omega
  have he : 2^n ≤ p^(c*J) := by
    by_cases hh : J ≤ n
    · have hdn : n < A*d := by omega
      exact (Nat.pow_le_pow_right (by decide) hdn.le).trans hy
    · exact (Nat.pow_le_pow_left hp n).trans (Nat.pow_le_pow_right hp'
        ((le_of_not_ge hh).trans (Nat.le_mul_of_pos_left _ hc)))
  have hle := ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
    (Nat.sub_le _ _)).trans he
  have hvt := (Nat.pow_le_pow_iff_right hp).mp hle
  exact hvt.trans_lt (by
    have h1 : J ≤ T := Nat.le_mul_of_pos_right _ hs
    nlinarith only [Nat.mul_le_mul_left c h1,show 0 < c*T by positivity])



theorem period_sqrt {L : ℕ} (hl : 0 < L) (d : ℕ) :
    ∃ b : ℕ, 0 < b ∧ d < L*b^2 ∧ L*b^2 ≤ 4*(d+L) := by
  let a := Nat.sqrt (d/L)
  refine ⟨a+1,by omega,?_,?_⟩
  · rw [mul_comm L,← Nat.div_lt_iff_lt_mul hl,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ d/L := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right L he).trans (Nat.div_mul_le_self _ _)
  have hu : (a+1)^2 ≤ 4*(a*a+1) := by nlinarith [Nat.zero_le ((a-1)^2)]
  nlinarith only [Nat.mul_le_mul_left L hu,hd]

theorem linear_period {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (hc : 0 < c) (hpc : 2^L ≤ p^c) (h : p^v ∣ 2^n-n) :
    p^v ≤ 2^(147456000*c^4*(d+L)) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    refine (power_of_two_case hp hp2 hd hd' hj h).trans
      ((Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  obtain ⟨b,hb,hdb,hb'⟩ := period_sqrt hl d
  have he : 2^d ≤ p^(c*b^2) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hdb.le).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hpc _
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  have hv := class_power hn hq hqn hq2 hp.two_le h' hd' hc (hnL.trans hpc) hb he h
  apply (Nat.pow_le_pow_left (hpn.trans hnL) v).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_left L hv.le,Nat.mul_le_mul_left (36864000*c^4) hb']



end
end PrimeCollision.ZeroGrid
