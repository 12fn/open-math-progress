import above
import composite
namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n k L p q X M A Y T D v : ℕ}

def tailPart (X A p : ℕ) := ∏ q ∈ aboveExcept X A p, q^X.factorization q

theorem tail_dvd (hx : 0 < X) (A p : ℕ) : tailPart X A p ∣ X := by
  have hs : aboveExcept X A p ⊆ X.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
  exact (prod_dvd_prod_of_subset _ _ (fun q => q^X.factorization q) hs).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx.ne').symm)

theorem tail_primes (hq : q.Prime) (hd : q ∣ tailPart X A p) :
    A < q ∧ q ≠ p := by
  obtain ⟨r,hr,hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hr,hra⟩ := mem_filter.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have h := ((Nat.prime_of_mem_primeFactors hr).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqr)
  rw [← h]; exact ⟨hra,hrp⟩

theorem tail_size (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    n < 2*L^26*Nat.log 2 (tailPart X (cut n L) p) := by
  let A := cut n L
  let U := (X.primeFactors.erase p).filter fun q => ¬ A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2).pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      have hqp := Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2
      have hle := (hqp.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  let b := Nat.log 2 (tailPart X A p)
  have hu : cofactor X p ≤ 2^(b+1+2^49*A^2) := by
    rw [cofactor_product hh.pos hp,← prod_filter_mul_prod_filter_not _ (fun q => A < q),
      pow_add 2 (b+1)]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) (tailPart X A p)).le hs
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)
  have h2 := hh.excess h hbad hp
  have h3 := h.lower (by decide : 26 ≤ 63)
  have h4 : 4*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^51 ≤ L^6 := (by decide : 2^51 ≤ 1024^6).trans (Nat.pow_le_pow_left h.lo _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  change n < 2*L^26*b
  nlinarith only [Nat.mul_le_mul_left (L^26) h1,h2,h3,h4]

theorem blocked_transfer (h : Large n L) (hh : Portion n L M X)
    (hp : p.Prime) (hpX : p ∣ X) (hpL : L < p)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) (hpk : p ∣ 2^k-k) : False := by
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have hpp : Above l (p^v) := by
    intro r hr hd
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)]
    exact hl.trans_lt hpL
  apply hh.clean p hp hpX hnp k hr
  exact composite_lift ((hh.odd.of_dvd_right hpX).symm.pow_left v)
    (ht.trans htl) hpp (pow_dvd_pow_of_dvd hpk v) (Nat.ordProj_dvd _ _) h1 h2

def earlierGroup (Y k v : ℕ) := Nat.gcd Y ((2^k-k)^v)

theorem free_group {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
  by_cases hu : M ≤ 2^(max (80*q*L*v) (4*h))
  · exact Or.inr hu
  have hlo : 2^(80*(v*q)*L) < M := by
    rw [show 80*(v*q)*L = 80*q*L*v by ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans_lt (lt_of_not_ge hu)
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hm
    exact hu (hle.trans (Nat.one_le_pow _ _ (by decide)))
  let g := (2^k-k).gcd M
  have hm' : M ∣ g^v := into_gcd_power hm
  have hgm : g ∣ M := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  have hlarge : 2^(80*q*L) < g := by
    have hgv := hlo.trans_le (Nat.le_of_dvd (pow_pos hg v) hm')
    rw [show 80*(v*q)*L = 80*q*L*v by ring,pow_mul] at hgv
    exact lt_of_not_ge (fun h => hgv.not_ge (Nat.pow_le_pow_left h _))
  have hgk : g ∣ 2^k-k := Nat.gcd_dvd_left _ _
  have ha : Above q 1 := fun r hr hd => (hr.not_dvd_one hd).elim
  rcases composite_grid hnL hk hkn (Nat.coprime_one_left _) ha (one_dvd _) hv hq hnq hlarge hgk
    (one_dvd _) (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl ⟨he.1,he.2.1⟩
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hb : 6*(v*q) ≤ n := by nlinarith only [hbn,hel]
  have hnz := hgrid.ne_zero hb hk hkn hnL (by nlinarith only [hel])
  have hlim : M ≤ 2^(40*(v*q)*L+2*h) :=
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (hgrid.dvd_any hc hgk hn hm')).trans
      (hgrid.size hb hkn hnL)).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hlim)
  exact Or.inr (hlim.trans (Nat.pow_le_pow_right (by decide) (le_max_of_le_right
    (by nlinarith only [hh]))))





theorem group_max (h : Large n L) (hh : Portion n L M X) (hk : 0 < k) (hkn : k < n)
    (hy : Y ∣ X) (ha : Above (cut n L) Y) (ht : 0 < T)
    (hd : n ≤ T*D) (v : ℕ) :
    earlierGroup Y k v ≤ 2^(80*T*L*v+4*D) := by
  let G := earlierGroup Y k v
  have hg : G ∣ Y := Nat.gcd_dvd_left _ _
  have hg' : G ∣ (2^k-k)^v := Nat.gcd_dvd_right _ _
  have hgd := hg.trans hy
  have hc := (hh.odd.of_dvd_right hgd).symm
  
  have hl := h.lo
  rcases free_group h.up (by omega) hk hkn hc ht hd hg' (hgd.trans hh.dvd) with
    ⟨hnp,hr⟩|hu
  · by_cases h1 : G = 1
    · change G ≤ _
      rw [h1]; exact Nat.one_le_pow _ _ (by decide)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    exact (blocked_transfer h hh hp (hd.trans hgd)
      ((cut_bounds h).1.trans_lt (ha _ hp (hd.trans hg))) hr hnp (hp.dvd_of_dvd_pow (hd.trans hg'))).elim
  exact hu.trans (Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

def Supplied (n A p : ℕ) (s : Finset ℕ) (R : ℕ → ℕ) : Prop :=
  (∀ k ∈ s, 0 < k ∧ k < n ∧ 0 < R k) ∧
  ∀ q, q.Prime → q ∣ 2^n-n → A < q → q ≠ p →
    ∃ k ∈ s, q^(2^n-n).factorization q ∣ (2^k-k)^R k

variable {s : Finset ℕ} {R : ℕ → ℕ}

theorem tail_groups (h : Supplied n A p s R) (hy : Y ∣ 2^n-n)
    (ha : ∀ q, q.Prime → q ∣ Y → A < q ∧ q ≠ p) :
    Y ≤ ∏ k ∈ s, earlierGroup Y k (R k) := by
  have hu : 0 < ∏ k ∈ s, earlierGroup Y k (R k) := prod_pos fun k _ =>
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hy (Nat.sub_pos_of_lt Nat.lt_two_pow_self))
  apply Nat.le_of_dvd hu
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q v hq hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hq' := (dvd_pow_self q hv.ne').trans hd
  obtain ⟨h1,h2⟩ := ha q hq hq'
  obtain ⟨k,hk,hkq⟩ := h.2 q hq (hq'.trans hy) h1 h2
  have hv' := (hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hd.trans hy)
  exact (Nat.dvd_gcd hd ((Nat.pow_dvd_pow q hv').trans hkq)).trans
    (dvd_prod_of_mem (fun k => earlierGroup Y k (R k)) hk)

theorem supplied_estimate (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R)
    (ht : 0 < T) (hd : n ≤ T*D) :
    n < 2*L^26*(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
  obtain ⟨M,X,hh⟩ := h.portion
  let Y := tailPart X (cut n L) p
  have hx := tail_dvd hh.pos (cut n L) p
  have he := tail_groups hs (hx.trans hh.dvd) (fun _ hq hd => tail_primes hq hd)
  have ha : Above (cut n L) Y := fun q hq hd => (tail_primes (p := p) hq hd).1
  have hY : Y ≤ 2^(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
    apply he.trans
    apply le_trans (b := ∏ k ∈ s, 2^(80*T*L*R k+4*D)) (prod_le_prod' ?_) ?_
    · intro k hk
      obtain ⟨hk0,hkn,_⟩ := hs.1 k hk
      exact group_max h hh hk0 hkn hx ha ht hd _
    rw [prod_pow_eq_pow_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  have hlog := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ (Nat.pos_of_dvd_of_pos hx hh.pos).ne').trans hY)
  exact (tail_size h hn hh hp hbad).trans_le (Nat.mul_le_mul_left _ hlog)

theorem supplied_count (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R) :
    n < 10240*L^53*s.card*(∑ k ∈ s, R k) := by
  have hl := h.lo
  have hpos : 0 < s.card := by
    by_contra! h0
    have hh := supplied_estimate h hn hp hbad hs (by decide : 0 < 1) (by simp : n ≤ 1*n)
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)] at hh
    simp at hh
  let H := 32*L^26*s.card
  have hH : 0 < H := by unfold H; positivity
  have hc : s.card ≤ ∑ k ∈ s, R k := by
    simpa using sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := R)
      (fun k hk => (hs.1 k hk).2.2)
  by_cases hu : n < H
  · apply hu.trans_le
    have hx := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 26 ≤ 53)
    exact (Nat.mul_le_mul_right s.card (Nat.mul_le_mul (by decide : 32 ≤ 10240) hx)).trans
      (Nat.le_mul_of_pos_right _ (hpos.trans_le hc))
  let D := n/H+1
  have hD : n ≤ H*D := (Nat.lt_mul_div_succ n hH).le
  have hD' : H*D ≤ 2*n := by unfold D; rw [mul_add,mul_one]; have := Nat.mul_div_le n H; omega
  have he := supplied_estimate h hn hp hbad hs hH hD
  unfold H at hD' he
  nlinarith only [hD',he]

theorem primitive_from_supply (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hs : Supplied n (cut n (Nat.log 2 n+1)) p s R)
    (hsize : 10240*(Nat.log 2 n+1)^53*s.card*(∑ k ∈ s, R k) ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (supplied_count h hl hp hb hs).not_ge hsize

#print axioms primitive_from_supply

end PrimeCollision
