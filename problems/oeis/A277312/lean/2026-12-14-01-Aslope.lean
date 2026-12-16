import Asupport
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma Ordinary.odd_of_dvd {R Y k q : ℕ} (h : Ordinary R Y k) (hd : q ∣ k) : q ≠ 2 := by
  have ho := Nat.odd_iff.mp h.ho
  rintro rfl
  omega

lemma Ordinary.gcd_cap {R Y k m q : ℕ} (h : Ordinary R Y k)
    (hd : m*q ∣ k) (hp : q.Prime) :
    Nat.gcd (carmichael m) (q-1) ≤ capG R := by
  have hdm := (dvd_mul_right ..).trans hd
  have hdq := (dvd_mul_left ..).trans hd
  have hs := h.hs.squarefree_of_dvd hd
  have hq : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdq,h.hs.ne_zero⟩
  have h0 : 0 < q-1 := by have := hp.one_lt; omega
  have ht (p : ℕ) (hpm : p ∈ m.primeFactors) :
      Nat.gcd (q-1) (carmichael p) ≤ threshold R := by
    have hpk := Nat.primeFactors_mono hdm h.hs.ne_zero hpm
    have hne : q ≠ p := by
      intro he
      subst p
      exact disjoint_left.mp (Nat.coprime_of_squarefree_mul hs).disjoint_primeFactors hpm
        (by simp [hp.primeFactors])
    rw [lam_prime (Nat.prime_of_mem_primeFactors hpk)
      (h.odd_of_dvd (Nat.dvd_of_mem_primeFactors hpk))]
    exact le_of_not_gt fun hg => h.hov (mem_overlap (Nat.pos_of_ne_zero h.hs.ne_zero)
      h.hy hq hpk hne hg)
  have hn := (card_le_card (Nat.primeFactors_mono hdm h.hs.ne_zero)).trans h.hc
  rw [Nat.gcd_comm,sqfree_lcm hs.of_mul_left]
  refine le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h0)
    (Nat.gcd_dvd_gcd_of_dvd_right _ (lcm_dvd_prod ..))) ((gcd_prod_bound h0 ht).trans ?_)
  refine (Nat.pow_le_pow_right (by unfold threshold; positivity : 0 < threshold R) hn).trans ?_
  rw [threshold,← pow_mul,capG,show 20*R*(40*R) = 800*R^2 by ring]

lemma lam_le_self {m : ℕ} (hm : 0 < m) : carmichael m ≤ m :=
  (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (carmichael_dvd_totient m)).trans (Nat.totient_le m)

lemma Ordinary.slope_support {R Y k m g : ℕ} (h : Ordinary R Y k) (hd : m ∣ k)
    (hm : 1 < m) (hg : g ∈ Icc 1 (capG R)) :
    (shortPrimes R (g*m-carmichael m)).card ≤ baseCap R + 800*R^2 + J R := by
  obtain ⟨hg1,hgcap⟩ := mem_Icc.mp hg
  have hL := lam_lt hm
  have hp : 0 < g*m - carmichael m := by have := Nat.le_mul_of_pos_left m hg1; omega
  by_cases hq : ∃ r ∈ m.primeFactors, Z R ^ J R ≤ r
  · obtain ⟨r,hr,hz⟩ := hq
    obtain ⟨u,hu⟩ := Nat.dvd_of_mem_primeFactors hr
    rw [mul_comm] at hu
    subst m
    have hdu := (dvd_mul_right ..).trans hd
    have hdr := (dvd_mul_left ..).trans hd
    have hk := Nat.pos_of_ne_zero h.hs.ne_zero
    have hu0 := Nat.pos_of_dvd_of_pos hdu hk
    have hrp := Nat.prime_of_mem_primeFactors hr
    let d := Nat.gcd (carmichael u) (r-1)
    let l := carmichael u/d
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (lam_pos hu0)
    have hdL : d ∣ carmichael u := Nat.gcd_dvd_left ..
    have hdl : d*l = carmichael u := Nat.mul_div_cancel' hdL
    have hlpos : 0 < l := Nat.div_pos (Nat.le_of_dvd (lam_pos hu0) hdL) hdpos
    have hld : l ∣ carmichael u := by rw [← hdl]; exact dvd_mul_left ..
    have hlc := (card_le_card (short_mono hld (lam_pos hu0).ne' R)).trans (h.lam_support hdu)
    have hg' : l ≤ g*u := (Nat.div_le_self _ _).trans
      ((lam_le_self hu0).trans (Nat.le_mul_of_pos_left _ hg1))
    let A := g*u-l
    let b := g*(u*r)-carmichael (u*r)
    have he : b = A*r+l := by
      have hL' : carmichael (u*r) = l*(r-1) := by
        rw [carmichael_mul (Nat.coprime_of_squarefree_mul (h.hs.squarefree_of_dvd hd)),
          lam_prime hrp (h.odd_of_dvd hdr)]
        apply Nat.eq_of_mul_eq_mul_left hdpos
        rw [show d = Nat.gcd (carmichael u) (r-1) from rfl,Nat.gcd_mul_lcm,← mul_assoc,hdl]
      have hh : g*(u*r) = A*r + l + l*(r-1) := by
        rw [← mul_assoc,show g*u = A+l from (Nat.sub_add_cancel hg').symm,add_mul,
          Nat.mul_sub,mul_one]
        have := Nat.le_mul_of_pos_right l hrp.pos
        omega
      unfold b
      rw [hh,hL',Nat.add_sub_cancel]
    have hcount : ((shortPrimes R b).filter (fun p => ¬p ∣ A)).card < J R := by
      by_contra! hbad
      apply h.h2
      refine rare_mem hk h.hy hu0 hg (mem_Icc.mpr ⟨hdpos,h.gcd_cap hd hrp⟩) hd ?_
      refine large_support hrp.pos ((Nat.le_of_dvd hk hdr).trans h.hy) hz ?_ hbad
      exact Nat.modEq_zero_iff_dvd.mpr (show b ∣ A*r+l by rw [he])
    have hsub : shortPrimes R b ⊆ shortPrimes R l ∪
        (shortPrimes R b).filter (fun p => ¬p ∣ A) := by
      intro p hp
      by_cases hpa : p ∣ A
      · obtain ⟨hp',hz'⟩ := mem_filter.mp hp
        have hpb := Nat.dvd_of_mem_primeFactors hp'
        rw [he] at hpb
        have hpl := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpa r)).mpr hpb
        exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp',hpl,hlpos.ne'⟩,hz'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hpa⟩)
    exact ((card_le_card hsub).trans (card_union_le ..)).trans
      (Nat.add_le_add (hlc.trans (Nat.le_add_right ..)) hcount.le)
  · push Not at hq
    have hcard := (card_le_card (Nat.primeFactors_mono hd h.hs.ne_zero)).trans h.hc
    have hm' : m ≤ 2^baseCap R := calc
      m = ∏ q ∈ m.primeFactors, q :=
        (Nat.prod_primeFactors_of_squarefree (h.hs.squarefree_of_dvd hd)).symm
      _ ≤ (Z R ^ J R)^m.primeFactors.card := prod_le_pow_card m.primeFactors id _
        fun q h => (hq q h).le
      _ ≤ (Z R ^ J R)^(40*R) :=
        Nat.pow_le_pow_right (by unfold Z; positivity) hcard
      _ = _ := by unfold Z baseCap smallExp; rw [← pow_mul,← pow_mul,mul_comm _ (40*R)]; ring_nf
    apply le_trans (card_filter_le ..)
    apply small_prime_count hp
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul hgcap hm').trans ?_)
    rw [capG,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms Ordinary.slope_support

lemma Ordinary.total_support {R Y k m g : ℕ} (h : Ordinary R Y k) (hd : m ∣ k)
    (hm : 2 < m) (hg : g ∈ Icc 1 (capG R)) (hdg : g ∣ carmichael m) :
    (shortPrimes R (2*g*(g*m-carmichael m)*carmichael m)).card ≤ upperCap R := by
  have h1 := h.lam_support hd
  have h2 := h.slope_support hd (by omega) hg
  have hg0 : 0 < g := (mem_Icc.mp hg).1
  have h3 := (card_le_card (short_mono hdg (lam_pos (by omega : 0 < m)).ne' R)).trans h1
  have h4 : (shortPrimes R 2).card ≤ 2 :=
    (card_filter_le ..).trans (small_prime_count (by decide) (by decide))
  have hb : 0 < g*m-carmichael m := by
    have := Nat.le_mul_of_pos_left m hg0
    have := lam_lt (show 1 < m by omega)
    omega
  have h5 := short_mul (R := R) (a := 2) (by decide) hg0
  have h6 := short_mul (R := R) (by positivity : 0 < 2*g) hb
  have h7 := short_mul (R := R) (by positivity : 0 < 2*g*(g*m-carmichael m))
    (lam_pos (by omega : 0 < m))
  unfold upperCap
  omega

#print axioms Ordinary.total_support
