import fraction
namespace PrimeCollision.PairGrid
open Finset OMA.S_oeis_a242292
variable {n L A q X M p : ℕ}

structure Window (n L A : ℕ)  : Prop extends Large n L where
  log : 2^L ≤ n^2
  low : L ≤ A
  highCut : A ≤ n
  cube : n * L^32 ≤ A^4
  mass : 2^51*L^26*A^2 ≤ n

theorem Window.small_cube (h : Window n L A) (hq : q^32 < 2^L) :
    q^3*L^4 ≤ A := by
  have h1 : q^16 ≤ n := by
    by_contra! hx
    have hu := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    rw [← pow_mul] at hu
    exact (hq.trans_le h.log).not_ge hu.le
  apply le_of_not_gt
  intro hh
  apply (Nat.pow_lt_pow_left hh (by decide : 4 ≠ 0)).not_ge
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · simp at hh
  have hl := h.lo
  calc
    _ = q^12*L^16 := by ring
    _ ≤ n*L^32 := Nat.mul_le_mul ((Nat.pow_le_pow_right hp (by decide)).trans h1)
      (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := h.cube

theorem Window.power_cap (h : Window n L A) (hp : p.Prime) (hpa : p ≤ A) :
    p^(2^n-n).factorization p ≤ 2^(2^49*A) := by
  have hn0 := h.parts.1
  have hl0 : 0 < L := by have := h.lo; omega
  have hl := h.low
  have ha := h.highCut
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn0).trans (h.up.trans
      (Nat.pow_le_pow_right (by decide) (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))))
  by_cases hs : p^32 < 2^L
  · apply (ZeroGrid.odd_prime_bound hn0 hl0 h.up hp hp2 (hpa.trans ha)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (h.small_cube hs))
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp (prime_odd hp hp2)).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn0 hl0 h.up hp hp2 (hpa.trans ha) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 32) (le_of_not_gt hs) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

theorem Window.product_cap (h : Window n L A) (hd : X ∣ 2^n-n)
    {s : Finset ℕ} (hs : s ⊆ X.primeFactors) (hc : ∀ q ∈ s, q ≤ A) :
    ∏ q ∈ s, q^X.factorization q ≤ 2^(2^49*A^2) := by
  have hu : s ⊆ Icc 1 A := fun q hq => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors (hs hq)).pos,hc q hq⟩
  have hcard : s.card ≤ A := by simpa using card_le_card hu
  apply le_trans (b := ∏ _q ∈ s, 2^(2^49*A)) (prod_le_prod' ?_) ?_
  · intro q hq
    have hp := Nat.prime_of_mem_primeFactors (hs hq)
    have he := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
      ((Nat.ordProj_dvd X q).trans hd)
    exact (Nat.pow_le_pow_right hp.pos he).trans (h.power_cap hp (hc q hq))
  rw [prod_const,← pow_mul,sq A,← mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hcard)

def highPrimes (X A : ℕ) := X.primeFactors.filter (A < ·)

theorem Window.another (h : Window n L A) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    ∃ q ∈ highPrimes X A, q ≠ p := by
  by_contra! hs
  have hq : cofactor X p ≤ 2^(2^49*A^2) := by
    rw [cofactor_product hh.pos hp]
    exact h.product_cap hh.dvd (erase_subset _ _) (fun q hq => le_of_not_gt
      fun he => (mem_erase.mp hq).1 (hs q (mem_filter.mpr ⟨(mem_erase.mp hq).2,he⟩)))
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hq)
  have h2 := hh.excess h.toLarge hbad hp
  nlinarith only [Nat.mul_le_mul_left (L^26) h1,h2,h.mass,h.lower (by decide : 26 ≤ 63)]

theorem Window.two (h : Window n L A) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hs : (highPrimes X A).card ≤ 2) :
    ∃ p q, p ≠ q ∧ highPrimes X A = {p,q} := by
  obtain ⟨p,hp,_⟩ := h.another hh hbad Nat.prime_two
  obtain ⟨q,hq,hqp⟩ := h.another hh hbad (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  have hsub : ({p,q} : Finset ℕ) ⊆ highPrimes X A := insert_subset hp (singleton_subset_iff.mpr hq)
  exact ⟨p,q,hqp.symm,(eq_of_subset_of_card_le hsub (by simpa [hqp.symm] using hs)).symm⟩

theorem high_split (hx : 0 < X) (hpq : p ≠ q) (hs : highPrimes X A = {p,q}) :
    X = p^X.factorization p * q^X.factorization q * smallPart X A := by
  have he := Nat.prod_primeFactors_pow_factorization hx.ne'
  rw [← prod_filter_mul_prod_filter_not _ (A < ·)] at he
  simp only [not_lt] at he
  unfold highPrimes at hs
  rw [hs,prod_insert (by simpa using hpq),prod_singleton] at he
  exact he

theorem Window.each (h : Window n L A) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hq : q.Prime) (h1 : q ∣ X)
    (he : X = p^X.factorization p*q^X.factorization q*smallPart X A) :
    q ≤ 2^(5120*L^27) ∧ n < 2^16*L^53*X.factorization q := by
  let w := X.factorization q
  have hw : 0 < w := (hq.dvd_iff_one_le_factorization hh.pos.ne').mp h1
  have hU : smallPart X A ≤ 2^(2^49*A^2) :=
    h.product_cap hh.dvd (filter_subset _ _) (fun r hr => (mem_filter.mp hr).2)
  have hx : cofactor X p = q^w*smallPart X A := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (X.factorization p))
    rw [show p^X.factorization p * cofactor X p = X from Nat.ordProj_mul_ordCompl_eq_self X p,
      ← mul_assoc]
    exact he
  have hlog : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  have hu : Nat.log 2 (cofactor X p) ≤ Nat.log 2 (q^w)+1+2^49*A^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply (Nat.pow_log_le_self _ hlog.ne').trans
    rw [hx,pow_add _ (_+1)]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) _).le hU
  have h2 := hh.excess h.toLarge hbad hp
  have h3 : n < 4*L^26*(Nat.log 2 (q^w)+1) := by
    nlinarith only [Nat.mul_le_mul_left (L^26) hu,h2,h.mass,h.lower (by decide : 26 ≤ 63)]
  have hq' := hh.secondary_cap h.toLarge hbad hq hw (Nat.ordProj_dvd X q) h3
  refine ⟨hq',?_⟩
  have h4 : Nat.log 2 (q^w) ≤ 5120*L^27*w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_log_le_self _ (pow_pos hq.pos w).ne').trans (Nat.pow_le_pow_left hq' _)
  change n < 2^16*L^53*w
  nlinarith only [h3,Nat.mul_le_mul_left (L^26) h4,h.lower (by decide : 26 ≤ 63),
    show 0 ≤ L^53*w by positivity]
