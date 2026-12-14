import delete
namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p A X M : ℕ}

def cut (n L : ℕ) := Nat.sqrt (n/L^32)

theorem cut_iff (hl : 0 < L) (a : ℕ) : a ≤ cut n L ↔ a^2*L^32 ≤ n := by
  rw [cut,Nat.le_sqrt,sq,Nat.le_div_iff_mul_le (by positivity)]

theorem cut_bounds (h : Large n L) :
    L ≤ cut n L ∧ (cut n L)^2*L^32 ≤ n ∧ cut n L ≤ n := by
  have hl : 0 < L := by have := h.lo; omega
  have ha := (cut_iff (n := n) hl (cut n L)).mp le_rfl
  refine ⟨(cut_iff hl L).mpr ?_,ha,?_⟩
  · rw [← pow_add]; exact (Nat.pow_le_pow_right hl (by decide : 2+32 ≤ 64)).trans h.high
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans ha)

theorem small_cube (h : Large n L) (hn : 2^L ≤ n^2) (hp : p^32 < 2^L) :
    p^3*L^4 ≤ cut n L := by
  have hl := h.lo
  have h1 : p^16 ≤ n := by
    by_contra! hx
    have hu := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    rw [← pow_mul] at hu
    exact (hp.trans_le hn).not_ge hu.le
  apply (cut_iff (by omega) _).mpr
  apply le_of_not_gt
  intro hh
  apply (Nat.pow_lt_pow_left hh (by decide : 8 ≠ 0)).not_ge
  calc
    _ = (p^16)^3*(L^64)^5 := by ring
    _ ≤ n^3*n^5 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h.high _)
    _ = _ := by rw [← pow_add]

theorem cut_power (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hpa : p ≤ cut n L) :
    p^(2^n-n).factorization p ≤ 2^(2^49*cut n L) := by
  obtain ⟨hl,_,ha⟩ := cut_bounds h
  have hn0 := h.parts.1
  have hl0 : 0 < L := by have := h.lo; omega
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn0).trans (h.up.trans
      (Nat.pow_le_pow_right (by decide) (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))))
  by_cases hs : p^32 < 2^L
  · apply (ZeroGrid.odd_prime_bound hn0 hl0 h.up hp hp2 (hpa.trans ha)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (small_cube h hn hs))
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp (prime_odd hp hp2)).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn0 hl0 h.up hp hp2 (hpa.trans ha) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 32) (le_of_not_gt hs) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

def aboveExcept (m A p : ℕ) := (m.primeFactors.erase p).filter (fun q => A < q)
def aboveCount (m A p : ℕ) := ∑ q ∈ aboveExcept m A p, m.factorization q

theorem cofactor_cut (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2^49*(cut n L)^2 +
      2*L*rootWidth n L*aboveCount (2^n-n) (cut n L) p := by
  let A := cut n L
  let B := 2*L*rootWidth n L
  let S := X.primeFactors.erase p
  let U := S.filter fun q => ¬ A < q
  let V := S.filter fun q => A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hq {q : ℕ} (hq : q ∈ S) : q.Prime ∧ q ∣ X ∧ X.factorization q ≤ (2^n-n).factorization q := by
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
    exact ⟨hq,hd,(hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)⟩
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(hq hs).1.pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hV : V ⊆ aboveExcept (2^n-n) A p := by
    intro q hq'
    obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
    obtain ⟨hqp,hd,_⟩ := hq hs
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hs).1,
      Nat.mem_primeFactors.mpr ⟨hqp,hd.trans hh.dvd,hz.ne'⟩⟩,hqa⟩
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      obtain ⟨hqp,_,hle⟩ := hq hs
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  have hl : ∏ q ∈ V, q^X.factorization q ≤ 2^(B*aboveCount (2^n-n) A p) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ q ∈ V, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq'
        obtain ⟨hqp,hd,hv⟩ := hq (mem_filter.mp hq').1
        exact (Nat.pow_le_pow_left (hh.limit h hbad hqp hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ V, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hV)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Nat.pow_log_le_self _ hx.ne').trans
  rw [cofactor_product hh.pos hp,pow_add,← prod_filter_mul_prod_filter_not S (fun q => A < q),
    mul_comm (∏ q ∈ V, q^X.factorization q)]
  exact Nat.mul_le_mul hs hl

theorem above_square (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 256*L^53*(aboveCount (2^n-n) (cut n L) p)^2 := by
  obtain ⟨M,X,hh⟩ := h.portion
  have hu := (hh.excess h hbad hp).trans_le (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (cofactor_cut h hn hh hp hbad)))
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := aboveCount (2^n-n) (cut n L) p
  let r := rootWidth n L
  let A := cut n L
  have h3 : 2*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^50 ≤ L^6 := (by decide : 2^50 ≤ 1024^6).trans (Nat.pow_le_pow_left hl _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  have h4 : n < 8*L^27*r*c := by
    change n < L^26*(2^49*A^2+2*L*r*c+1) at hu
    nlinarith only [hu,h1,h3]
  have h5 := Nat.pow_lt_pow_left h4 (by decide : (2:ℕ) ≠ 0)
  have h6 := Nat.mul_le_mul_left (64*L^53*c^2) h2
  change 64*L^53*c^2*(L*r^2) ≤ _ at h6
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(256*L^53*c^2)
  nlinarith only [h5,h6]

set_option exponentiation.threshold 2048 in
theorem log_large (hn : 2^1024 ≤ n) :
    Large n (Nat.log 2 n+1) ∧ 2^(Nat.log 2 n+1) ≤ n^2 := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h1 := Nat.pow_log_le_self 2 hn'.ne'
  refine ⟨⟨by omega,(log_sixtyfour hl).trans h1,(Nat.lt_pow_succ_log_self (by decide) _).le⟩,?_⟩
  rw [pow_succ,sq]
  exact Nat.mul_le_mul h1 ((Nat.le_self_pow (by decide : 1024 ≠ 0) 2).trans hn)

theorem primitive_of_above (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 256*(Nat.log 2 n+1)^53*(aboveCount (2^n-n) (cut n (Nat.log 2 n+1)) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (above_square h hl hp hb).not_ge hc

theorem second_factor (hn : 2^1024 ≤ n) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^n-n ∧ q ≠ p ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  let L := Nat.log 2 n+1
  have hs : (aboveExcept (2^n-n) (cut n L) p).Nonempty := by
    by_contra! hh
    apply hbad
    apply primitive_of_above hn hp
    unfold L at hh
    simp [aboveCount,hh]
  obtain ⟨q,hq⟩ := hs
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨q,hp',hd,hqp,lt_of_not_ge fun h => hq'.not_ge ((cut_iff (Nat.succ_pos _) q).mpr h)⟩

theorem two_large_necessary (hn : 2^1024 ≤ n) (hbad : ¬∃ p, Prim n p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ 2^n-n ∧ q ∣ 2^n-n ∧ p ≠ q ∧
      n < p^2*(Nat.log 2 n+1)^32 ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  obtain ⟨p,hp,hd,_,hh⟩ := second_factor hn Nat.prime_two hbad
  obtain ⟨q,hq,hq',hne,hh'⟩ := second_factor hn hp hbad
  exact ⟨p,q,hp,hq,hd,hq',hne.symm,hh,hh'⟩

#print axioms two_large_necessary
end PrimeCollision
