import oddApi
namespace PrimeCollision.RationalGrid
open PairGrid
variable {m b l t C v N n k u r d e : ℕ}

theorem height_log (hb : 1024 ≤ b) (hm : b^64 ≤ m) : 2^180*(4*b)^20 ≤ m := by
  apply le_trans _ hm
  rw [mul_pow,← mul_assoc]
  have h1 : 2^180*4^20 ≤ b^44 :=
    (by decide : 2^180*4^20 ≤ 1024^44).trans (Nat.pow_le_pow_left hb _)
  exact (Nat.mul_le_mul_right (b^20) h1).trans_eq (by rw [← pow_add])

theorem shift_size (hb : 1024 ≤ b) (hbm : 2^180*(4*b)^20 ≤ m)
    (hn : m ≤ N+5*b+1) (hnv : N ≤ 4*b*v) :
    2^180*(4*b)^18 ≤ v ∧ side (4*b) ≤ N ∧ 32*prec (4*b)+2*b ≤ N := by
  have h1 : 4*b ≤ (4*b)^20 := Nat.le_self_pow (by decide) _
  have h2 : 1024*(4*b)^19 ≤ (4*b)^20 := by
    rw [pow_succ' _ 19]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 2^180*(4*b)^19 ≤ N := by
    have h4 := Nat.mul_le_mul_left (2^180) h2
    omega
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*b)
    exact (show 4*b*(2^180*(4*b)^18) = 2^180*(4*b)^19 by ring).trans_le (h3.trans hnv)
  · exact (Nat.mul_le_mul (by decide : 2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 12 ≤ 19))).trans h3
  · have h4 := Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 15 ≤ 19)
    have h5 : 4*b ≤ (4*b)^19 := Nat.le_self_pow (by decide) _
    unfold prec; omega

theorem quotient_coeff (hb : 0 < b) (hm : m ≤ 2^b) (ht : t ≤ m)
    (hl : 0 < l) (hc : C ≤ m^2) (hv : 0 < v)
    (hu : 2^N*l ≤ C^v*t+m^2) : N ≤ 4*b*v := by
  have h1 : C^v ≤ 2^(b*2*v) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hm _)) _
  have h2 : C^v*t ≤ 2^(b*2*v+b) := by
    rw [pow_add]; exact Nat.mul_le_mul h1 (ht.trans hm)
  have h3 : m^2 ≤ 2^(b*2*v+b) := by
    apply (Nat.pow_le_pow_left hm 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right _ hv).trans (by omega))
  have h4 := (Nat.le_mul_of_pos_right _ hl).trans hu
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b*2*v+b+1 ≤ 4*b*v by nlinarith))
  rw [pow_succ]; omega

theorem near_relation (hb : 1024 ≤ b) (hm : m ≤ 2^b) (hbm : b^64 ≤ m)
    (hN : N ≤ m) (hn : m ≤ N+5*b+1)
    (hc : C ≤ m^2) (hp : 2 ≤ C) (ht : 0 < t) (htl : t < l) (hl : l ≤ m)
    (hv : 0 < v) (hvm : v ≤ m)
    (hlo : C^v*t ≤ 2^N*l) (hhi : 2^N*l ≤ C^v*t+m^2) :
    Near C l t v N (4*b) := by
  have hu := quotient_coeff (by omega) hm (htl.le.trans hl) (ht.trans htl) hc hv hhi
  obtain ⟨h1,h2,h3⟩ := shift_size hb (height_log hb hbm) hn hu
  have h4 := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 4*b))
  refine ⟨by omega,hp,htl,ht,hl.trans h4,hvm.trans h4,hN.trans h4,hu,h1,h2,hlo,?_⟩
  apply (Nat.mul_le_mul_left _ ((show 2^N*l-C^v*t ≤ m^2 by omega).trans
    (Nat.pow_le_pow_left hm 2))).trans
  rw [← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 32*prec (4*b)+b*2 ≤ N)).trans
    (Nat.le_mul_of_pos_right _ (ht.trans htl))

theorem relation_bounds {a : ℕ}
    (he : e < d) (hr : r < u) (hh : a ≤ m^2)
    (hx : l*(2^u*C^e) = t*(2^r*C^d)+a) (hc : 0 < C) :
    C^(d-e)*t ≤ 2^(u-r)*l ∧ 2^(u-r)*l ≤ C^(d-e)*t+m^2 := by
  have hp : 0 < 2^r*C^e := by positivity
  have h1 : 2^r*C^e*(2^(u-r)*l) = l*(2^u*C^e) := by
    rw [show u = r+(u-r) from (Nat.add_sub_of_le hr.le).symm] at *
    simp only [Nat.add_sub_cancel_left,pow_add]; ring
  have h2 : 2^r*C^e*(C^(d-e)*t) = t*(2^r*C^d) := by
    calc
      _ = t*(2^r*(C^e*C^(d-e))) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le he.le]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [h1,h2,hx]; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [h1,mul_add,h2,hx]
  exact Nat.add_le_add_left (hh.trans (Nat.le_mul_of_pos_left _ hp)) _

theorem relation_indices {a : ℕ} (hn : 2^(m-1) ≤ n) (hm : m ≤ 2^b)
    (hk : k = 2^u*C^e) (hc : C^e ≤ m^2)
    (ht : 0 < t) (hl : l ≤ m) (hx : l*k = t*n+a)
    (hru : r < u) (hr : 2^r ≤ m^2) : m ≤ u-r+5*b+1 := by
  have h1 := (Nat.le_mul_of_pos_left n ht).trans (by omega : t*n ≤ l*k)
  have h2 : 2^(m-1) ≤ 2^(b+(u+b*2)) := by
    apply (hn.trans h1).trans
    rw [hk,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (hl.trans hm) (Nat.mul_le_mul_left _ (hc.trans (Nat.pow_le_pow_left hm 2)))
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := hr.trans (Nat.pow_le_pow_left hm 2)
  rw [← pow_mul] at h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

theorem twos_bounds {a : ℕ} (hn : 2^r ∣ n) (hk : 2^u ∣ k) (hx : l*k = t*n+a)
    (ha : 0 < a) (hh : a ≤ m^2) (hu : m^2 < 2^u) :
    r < u ∧ 2^r ≤ m^2 := by
  have hv : 2^min r u ∣ a := by
    rw [show a = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow 2 (min_le_right r u)).trans hk) _)
      (dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 2 (min_le_left r u)).trans hn) _)
  have h := (Nat.le_of_dvd ha hv).trans hh
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt hu)
  have hr : r < u := by omega
  rw [min_eq_left hr.le] at h; exact ⟨hr,h⟩

theorem relation_absurd (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j)
    (hn' : 2^(m-1) ≤ n) (hn : n ≤ 2^m) (hm : 2^1024 ≤ m)
    (hb : 1024 ≤ b) (hm' : m ≤ 2^b) (hbm : b^64 ≤ m) : False := by
  have hpos := hr.1
  have hkn := hr.2.1
  have h0 : 0 < n := by omega
  have hm24 : 24 ≤ m-1 := by omega
  have h5 : m^5 < n := by
    have h := log_fifth_estimate hm24
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact h.trans_le hn'
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness h0 hnp
  obtain ⟨ht,htl,hl,hk,hnr,a,ha,he,hpow⟩ := odd_bounds hr hq hq2 hqn hn (by omega) h5
  have hu := (related_data hr hq hq2 hqn hn (by omega) h5).2.1
  obtain ⟨_,_,a',ha',he',_⟩ := normalize_relation hr hq hq2 hqn
  have ha0 : 0 < a := by omega
  obtain ⟨hru,hr'⟩ := twos_bounds (Nat.ordProj_dvd n 2) (Nat.ordProj_dvd k 2) he ha0 ha hu
  obtain ⟨hmn,hf⟩ := reduced h0 he hpow
  obtain ⟨g,C,d,e,he0,hed,hdm,_,_,_,hE,hF⟩ := common_base ht htl hl hmn hf
  have hnE : n = 2^n.factorization 2 * C^d := by rw [← hE,split_two]
  have hkF : k = 2^k.factorization 2 * C^e := by rw [← hF,split_two]
  have hc : C^e ≤ m^2 := hF.symm.trans_le hk
  have hc' : C ≤ m^2 := (Nat.le_self_pow he0.ne' _).trans hc
  have hqC : q ∣ C := by
    rw [hnE] at hqn
    rcases hq.dvd_mul.mp hqn with h|h
    · exact (hq2 (hq.dvd_of_dvd_pow h)).elim
    exact hq.dvd_of_dvd_pow h
  have hC0 : 0 < C := by
    have h : 0 < C^e := hF ▸ rest_pos (by omega : 0 < k)
    by_contra! h0; rw [show C = 0 by omega,zero_pow he0.ne'] at h; omega
  have hC := hq.two_le.trans (Nat.le_of_dvd hC0 hqC)
  have hkb := factor_bound (by omega : 0 < k) Nat.prime_two (hkn.le.trans hn)
  have hlen := relation_indices hn' hm' hkF hc ht hl he hru hr'
  obtain ⟨hlo,hhi⟩ := relation_bounds hed hru ha
    (by rw [← hkF,← hnE]; exact he :
      n.factorization q*(2^k.factorization 2*C^e) =
        k.factorization q*(2^n.factorization 2*C^d)+a) hC0
  exact rational_impossible (near_relation hb hm' hbm ((Nat.sub_le _ _).trans hkb) hlen
    hc' hC ht htl hl (Nat.sub_pos_of_lt hed) ((Nat.sub_le d e).trans hdm) hlo hhi) hq hqC hq2

theorem no_exception {n k : ℕ} (hn : 2^1024 ≤ Nat.log 2 n+1)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) : False := by
  let m := Nat.log 2 n+1
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h0 : 0 < n := by have := hr.1; have := hr.2.1; omega
  exact relation_absurd hr hnp (by simpa [m] using Nat.pow_log_le_self 2 h0.ne' : 2^(m-1) ≤ n)
    (Nat.lt_pow_succ_log_self (by decide) _).le hn
    (by unfold m; omega : 1024 ≤ Nat.log 2 m + 1)
    (Nat.lt_pow_succ_log_self (by decide) _).le
    ((log_sixtyfour h).trans (Nat.pow_log_le_self 2 (by omega)))

#print axioms no_exception
end PrimeCollision.RationalGrid
