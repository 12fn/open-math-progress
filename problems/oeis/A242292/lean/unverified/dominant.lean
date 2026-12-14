import quot
namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w X Y a : ℕ}

theorem no_large_relation (h : Large n L) (hr : Related n k)
    (hpow : ¬∃ j : ℕ, n = 2^j) (hk : n ≤ 3*k) : False := by
  obtain ⟨t,l,e,ht,htl,hl,he,heq,hpow'⟩ := normalized_relation hr hpow h.up
  have hl' := ht.trans htl
  have hsmall : e ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^e*n^t := Nat.le_mul_of_pos_right _ (pow_pos h.parts.1 _)
      _ = k^l := hpow'.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hr.2.1.le.trans h.up) l).trans
        (Nat.pow_le_pow_right (by positivity) hl)
      _ = _ := by rw [← pow_mul,sq]
  have hlt : l ≤ 4*t := by
    apply Nat.le_of_mul_le_mul_right _ h.parts.1
    have hu := h.lower (by decide : 2 ≤ 63)
    nlinarith only [heq,Nat.mul_le_mul_left l hk,hu,hsmall,Nat.le_mul_of_pos_left n ht]
  have hd : n^t ∣ e^l := by
    have hdv : n^t ∣ k^l := by rw [hpow']; exact dvd_mul_left _ _
    rw [Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne'] at hdv ⊢
    have hdv' := (Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne').mp (Nat.pow_dvd_pow n htl.le)
    rw [show e = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_right hdv' _)
  have h8 : L^8 < n := by
    have := h.lower (by decide : 8 ≤ 63)
    have := h.parts.1
    omega
  apply lt_irrefl (n^t)
  calc
    _ ≤ e^l := Nat.le_of_dvd (by positivity) hd
    _ ≤ (L^2)^l := Nat.pow_le_pow_left hsmall _
    _ ≤ (L^2)^(4*t) := Nat.pow_le_pow_right (he.trans_le hsmall) hlt
    _ = (L^8)^t := by rw [pow_mul,← pow_mul L 2 4]
    _ < n^t := Nat.pow_lt_pow_left h8 ht.ne'

theorem dominant_size (h : Large n L) (he : 2^shift n - rest n = X*Y)
    (hy : Y ≤ X) (ha : X ≤ 2^a) : n ≤ 3*a := by
  obtain ⟨_,_,hn,_,hr⟩ := h.parts
  have h1 := Nat.sub_add_cancel (rest_lt h.parts.1).le
  have hh : 2^shift n ≤ 2^(2*a+L+1) := by
    have h2 : X*Y ≤ 2^(2*a+L) := by
      apply (Nat.mul_le_mul ha (hy.trans ha)).trans
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 2*a+L))
    rw [pow_succ]; omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  have := h.first
  have := h.lo
  omega

theorem old_at (h : ¬∃ p, Prim n p) (hp : p.Prime) (hd : p ∣ 2^n-n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
  by_contra! hn
  exact h ⟨p,hp,hd,hn⟩

theorem dominant_bound (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (he : 2^shift n - rest n = p^v*Y) (hy : Y ≤ p^v) :
    p ≤ 2^(2560*L) := by
  have hd : p^v ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd' := (dvd_pow_self p hv.ne').trans hd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  by_contra! hh
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 32)
    (by omega : n ≤ 32*(n/32+1)) hh hpk hd with ⟨hr,hpk'⟩|hu
  · have h3 := dominant_size h he hy ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk').trans
      (Nat.sub_le _ _))
    apply no_large_relation h hr _ h3
    apply no_power_two_ratio (D := 0) (T := 3) hr _ h3 hpk hd'
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 3).trans_lt (by rw [← pow_mul]; exact
      (Nat.pow_le_pow_right (by decide) (by omega : L*3 ≤ 2560*L)).trans_lt hh)
  · have := dominant_size h he hy hu
    have := h.first
    have := h.lo
    omega

def threshold (n L : ℕ) := 2^(n/L^30+1)*n^(L^30)

theorem height_fit (h : Large n L) (hq : q.Prime) (hsmall : q ≤ threshold n L) :
    16*cost (2560*L) (Nat.log 2 q+1) L + L ≤ shift n := by
  have hl := h.lo
  have hu : threshold n L ≤ 2^(n/L^30+1+L*L^30) := by
    rw [threshold,pow_add 2 (_+1),pow_mul 2 L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)
  have hq' : Nat.log 2 q ≤ n/L^30+1+L*L^30 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_log_le_self _ hq.ne_zero).trans (hsmall.trans hu))
  have h1 : 1024*L^24 ≤ L^30 := by
    exact (Nat.mul_le_mul hl le_rfl).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))
  have h2 := Nat.div_mul_le_self n (L^30)
  have h3 := h.lower (by decide : 55 ≤ 63)
  have h4 := h.lower (by decide : 24 ≤ 63)
  have h5 := h.first
  have h6 := h.parts.2.2.1
  have h7 := cost_upper hl (Nat.log 2 q+1)
  nlinarith only [h2,h3,h4,h5,h6,h7,Nat.mul_le_mul_right (n/L^30) h1,
    Nat.mul_le_mul_left (L^24) hq']

theorem factor_bit {a : ℕ} (hp : p.Prime) (h : p^v ≤ 2^a) :
    v ≤ a ∧ (Nat.log 2 p+1)*v ≤ 2*a := by
  have h1 : v ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le v).trans h)
  have h2 : Nat.log 2 p*v ≤ a := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _).trans h
  rw [add_mul,one_mul]; exact ⟨h1,by omega⟩

theorem small_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v)
    (he : 2^shift n - rest n = p^v*q^w)
    (hn : n ≤ 3*(2560*L*v)) (hsmall : q ≤ threshold n L) : False := by
  have hl := h.lo
  have h1 := height_fit h hq hsmall
  have h2 := h.parts.2.2.2.1
  have h3 := h.parts.2.2.2.2
  have hu := he.symm.trans_le (Nat.sub_le _ _)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans hu)).1
  have hw' := (factor_bit hq ((Nat.le_mul_of_pos_left _ (pow_pos hp.pos v)).trans hu)).2
  apply pair_gap (w := w) (b := Nat.log 2 q+1) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L)
    (by omega) (Nat.lt_pow_succ_log_self (by decide) _).le hv (by omega) (h2.trans h.up)
    (hv'.trans (h2.trans h.up)) (by nlinarith only [h2,hn,show 0 ≤ L*v by positivity])
    (by nlinarith only [hw',h2,hn,show 0 ≤ L*v by positivity]) (by omega)
  constructor
  · rw [Nat.sub_eq_zero_of_le hu,mul_zero]; omega
  · rw [← he,Nat.sub_sub_self (rest_lt h.parts.1).le]
    exact (Nat.mul_le_mul_left _ h3).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem both_impossible (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hw : 0 < w) (he : 2^shift n - rest n = p^v*q^w) (hy : q^w ≤ p^v) : False := by
  have ha := dominant_bound h hbad hp hv he hy
  have hn := dominant_size h he hy (by rw [pow_mul]; exact Nat.pow_le_pow_left ha _ :
    p^v ≤ 2^(2560*L*v))
  by_cases hs : q ≤ threshold n L
  · exact small_impossible h hp hq hp2 hq2 hpq hv he hn hs
  have hd : q^w ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd' := (dvd_pow_self q hw.ne').trans hd
  obtain ⟨k,hk,hkn,hqk⟩ := old_at hbad hq hd'
  have hl := h.lo
  have ht : 0 < L^30 := by positivity
  have hT := h.lower (by decide : 30 ≤ 63)
  have h3 : 3 ≤ n/L^30+1 := Nat.succ_le_succ ((Nat.le_div_iff_mul_le ht).mpr (by omega))
  have hh : n ≤ L^30*(n/L^30+1) := (Nat.div_lt_iff_lt_mul ht).mp
    (Nat.lt_succ_self _) |>.le.trans_eq (mul_comm _ _)
  obtain ⟨hpow,hr,hu⟩ := large_prime_structure hk hkn hqk hd' hh h3 hq (by omega) (lt_of_not_ge hs)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans
    (he.symm.trans_le (Nat.sub_le _ _)))).1
  exact exception_impossible h hp hq hp2 hq2 ha (hv'.trans (h.parts.2.2.2.1.trans h.up)) hr hpow he (hu _ hd)

#print axioms both_impossible
end PrimeCollision.PairGrid
