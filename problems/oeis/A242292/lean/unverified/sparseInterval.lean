
def oddPart (n : ℕ) := n / 2^n.factorization 2

theorem odd_witness {n : ℕ} (hn : 0 < n) (h : ¬∃ j : ℕ, n = 2^j) :
    ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
  by_contra! hh
  refine h ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hq hd
  exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh'; exact hh q hq hh' hd)).symm

theorem odd_transfer {n k q : ℕ} (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ k) : q ∣ n := by
  obtain ⟨_,_,a,b,e,ha,_,_,_,h⟩ := hr
  have hqk := hd.trans (dvd_pow_self k ha.ne')
  rw [h] at hqk
  rcases hq.dvd_mul.mp hqk with h1|h1
  · exact (hq2 (hq.dvd_of_dvd_pow h1)).elim
  · exact hq.dvd_of_dvd_pow h1

theorem odd_bounds {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ l ≤ L ∧ oddPart k ≤ L^2 ∧ L^3 < oddPart n ∧
    ∃ h : ℕ, h ≤ L^2 ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hk3 := hr.1
  have hkn := hr.2.1
  have hk : 0 < k := by omega
  have hn := hk.trans hkn
  have hl : 0 < l := ht.trans htl
  have hlL : l ≤ L := factor_bound hn hq (hL.trans (Nat.pow_le_pow_left hq.two_le _))
  have hmax : h ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
      _ = k^l := h2.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hkn.le.trans hL) l).trans
        (Nat.pow_le_pow_right (by positivity) hlL)
      _ = _ := by rw [← pow_mul, sq]
  have hdiv {d : ℕ} (hd1 : d ∣ k) (hd2 : d ∣ n) : d ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  refine ⟨ht,htl,hlL,?_,?_,h,hmax,h1,h2⟩
  · have hw : oddPart k ∣ k := Nat.ordCompl_dvd k 2
    have hcop : (oddPart k).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
    have hdn : oddPart k ∣ n := by
      have hh' := pow_dvd_pow_of_dvd hw l
      rw [h2] at hh'
      have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
      exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
    exact (Nat.le_of_dvd hh (hdiv hw hdn)).trans hmax
  · have hi := (related_data hr hq hq2 hd hL hL2 hbig).2.1
    have hx : 2^n.factorization 2 ≤ L^2 := by
      have hm := hdiv
        ((Nat.pow_dvd_pow 2 (min_le_left (k.factorization 2) (n.factorization 2))).trans
          (Nat.ordProj_dvd k 2))
        ((Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd n 2))
      have hb := (Nat.le_of_dvd hh hm).trans hmax
      rcases le_total (k.factorization 2) (n.factorization 2) with hle|hle
      · rw [min_eq_left hle] at hb; exact (hi.not_ge hb).elim
      · rwa [min_eq_right hle] at hb
    by_contra! hsmall
    apply hbig.not_ge
    calc
      n = 2^n.factorization 2 * oddPart n := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
      _ ≤ L^2*L^3 := Nat.mul_le_mul hx hsmall
      _ = _ := by ring


theorem related_rev_le {n m k q L : ℕ} (hr : Related n k) (hs : Related m k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hd' : q ∣ m)
    (hL : n ≤ 2^L) (hL' : m ≤ 2^L) (hL2 : 2 ≤ L)
    (hbig : L^5 < n) (hbig' : L^5 < m)
    (hle : n.factorization q ≤ m.factorization q) : n = m := by
  let l := n.factorization q
  let s := m.factorization q
  let t := k.factorization q
  obtain ⟨ht,htl,hll,_,ha,h,hh,h1,h2⟩ := odd_bounds hr hq hq2 hd hL hL2 hbig
  obtain ⟨_,_,hsl,_,_,g,hg,g1,g2⟩ := odd_bounds hs hq hq2 hd' hL' hL2 hbig'
  have hl : 0 < l := ht.trans htl
  have hs0 : 0 < s := hl.trans_le hle
  have hn : 0 < n := by omega
  have han : oddPart n ∣ n := Nat.ordCompl_dvd n 2
  have ham : oddPart n ∣ m := by
    have hcop : (oddPart n).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hn.ne').symm
    have hdiv : (oddPart n)^t ∣ k^l := by
      rw [h2]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd han t) _
    have hdiv' := hdiv.trans (Nat.pow_dvd_pow k hle)
    rw [g2] at hdiv'
    exact (Nat.pow_dvd_pow_iff ht.ne').mp (((hcop.pow_left t).pow_right g).dvd_of_dvd_mul_left hdiv')
  have hh' : s*h < oddPart n := ((Nat.mul_le_mul hsl hh).trans (by
    rw [← pow_succ'] : L*L^2 ≤ L^3)).trans_lt ha
  have hg' : l*g < oddPart n := ((Nat.mul_le_mul hll hg).trans (by
    rw [← pow_succ'] : L*L^2 ≤ L^3)).trans_lt ha
  change l*k = t*n+h at h1
  change s*k = t*m+g at g1
  have hb : t*(s*n) + s*h = t*(l*m) + l*g := by
    calc
      _ = s*(t*n+h) := by ring
      _ = l*(t*m+g) := by rw [← h1,← g1]; ring
      _ = _ := by ring
  have he : s*h = l*g := by
    have h3 := congrArg (fun u => u % oddPart n) hb
    rw [Nat.add_mod, Nat.add_mod (t*(l*m)),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right han s) t),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ham l) t),
      zero_add, zero_add, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hh', Nat.mod_eq_of_lt hg'] at h3
    exact h3
  rw [he] at hb
  have he' := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel hb)
  change s*n = l*m at he'
  have hpow : n^s = m^l := by
    apply (Nat.pow_left_strictMono ht.ne').injective
    change (n^s)^t = (m^l)^t
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(s*h))
    change k^l = 2^h*n^t at h2
    change k^s = 2^g*m^t at g2
    calc
      _ = (k^l)^s := by rw [h2,mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm h,mul_comm s t]
      _ = (k^s)^l := by rw [← pow_mul,← pow_mul, mul_comm]
      _ = _ := by rw [g2,mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm g, he,mul_comm l t]
  have hpow' : n^m = m^n := by
    apply (Nat.pow_left_strictMono hs0.ne').injective
    change (n^m)^s = (m^n)^s
    rw [← pow_mul, mul_comm m s, pow_mul, hpow, ← pow_mul, ← he', ← pow_mul m n, mul_comm n s]
  have hn3 := hr.1.trans hr.2.1.le
  have hm3 := hs.1.trans hs.2.1.le
  rcases lt_trichotomy n m with hlt|he|hgt
  · exact ((power_ratio hn3 hlt).ne hpow'.symm).elim
  · exact he
  · exact ((power_ratio hm3 hgt).ne hpow').elim


theorem related_reverse {n m k L : ℕ} (hr : Related n k) (hs : Related m k)
    (hpow : ¬∃ j : ℕ, n = 2^j)
    (hL : n ≤ 2^L) (hL' : m ≤ 2^L) (hL2 : 2 ≤ L)
    (hbig : L^5 < n) (hbig' : L^5 < m) : n = m := by
  obtain ⟨q,hq,hq2,hd⟩ := odd_witness (by omega) hpow
  have ht := (normalize_relation hr hq hq2 hd).1
  have hqk : q ∣ k := (dvd_pow_self q ht.ne').trans (Nat.ordProj_dvd k q)
  have hd' := odd_transfer hs hq hq2 hqk
  rcases le_total (n.factorization q) (m.factorization q) with h|h
  · exact related_rev_le hr hs hq hq2 hd hd' hL hL' hL2 hbig hbig' h
  · exact (related_rev_le hs hr hq hq2 hd' hd hL' hL hL2 hbig' hbig h).symm


open scoped Classical in
noncomputable def exceptional (L : ℕ) :=
  (Ioc (L^5) (2^L)).filter fun n => (¬∃ j : ℕ, n = 2^j) ∧ ∃ k : ℕ, Related n k

theorem exceptional_sparse {L : ℕ} (hL2 : 2 ≤ L) :
    (exceptional L).card ≤ (L+1)*L^2 := by
  classical
  let S := exceptional L
  have hw : ∀ n ∈ S, ∃ k, Related n k :=
    fun _ h => (mem_filter.mp h).2.2
  choose! f hf using hw
  let g := fun n => ((f n).factorization 2, oddPart (f n))
  let R := range (L+1) ×ˢ Icc 1 (L^2)
  have hmap : Set.MapsTo g S R := by
    intro n hn
    obtain ⟨hx,hpow,_⟩ := mem_filter.mp hn
    obtain ⟨hbig,hL⟩ := mem_Ioc.mp hx
    obtain ⟨q,hq,hq2,hd⟩ := odd_witness (by omega) hpow
    have hr := hf n hn
    have hk : 0 < f n := lt_of_lt_of_le (by decide) hr.1
    have hi := factor_bound hk Nat.prime_two (hr.2.1.le.trans hL)
    have hb := (odd_bounds hr hq hq2 hd hL hL2 hbig).2.2.2.1
    have ha : 0 < oddPart (f n) := Nat.pos_of_mul_pos_left (a := 2^(f n).factorization 2) (by
      change 0 < 2^(f n).factorization 2 * (f n / 2^(f n).factorization 2)
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm ▸ hk)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_Icc.mpr ⟨ha,hb⟩⟩
  have hinj : Set.InjOn g S := by
    intro n hn m hm he
    obtain ⟨hx,hpow,_⟩ := mem_filter.mp hn
    obtain ⟨hbig,hL⟩ := mem_Ioc.mp hx
    obtain ⟨hbig',hL'⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    have hfm : f n = f m := by
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      calc
        f n = 2^(f n).factorization 2 * oddPart (f n) :=
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
        _ = 2^(f m).factorization 2 * oddPart (f m) := by rw [h1,h2]
        _ = _ := Nat.ordProj_mul_ordCompl_eq_self _ _
    exact related_reverse (hfm ▸ hf n hn) (hf m hm) hpow hL hL' hL2 hbig hbig'
  simpa [R,Nat.card_Icc] using card_le_card_of_injOn (s := S) (t := R) g hmap hinj

theorem outside_exceptional {n L D T p : ℕ} (hbig : L^5 < n) (hL : n ≤ 2^L)
    (hgood : n ∉ exceptional L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hp : p.Prime) (hpn : p ∣ 2^n-n) (hpB : 2^D*n^T < p) : Prim n p := by
  classical
  refine ⟨hp,hpn,?_⟩
  intro k hk hkn hpk
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn hpk hpn hN hD hpB
  exact hgood (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbig,hL⟩,hpow,k,hr⟩)



