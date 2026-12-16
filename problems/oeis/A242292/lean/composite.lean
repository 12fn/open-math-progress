import base2
namespace PrimeCollision
open Finset OMA.S_oeis_a242292

def Above (A M : ℕ) := ∀ p, p.Prime → p ∣ M → A < p

theorem Above.coprime {M A i : ℕ} (ha : Above A M) (hi : 0 < i) (hi' : i ≤ A) :
    M.Coprime i := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpi
  exact (ha _ hp hpm).not_ge ((Nat.le_of_dvd hi hpi).trans hi')

theorem into_gcd_power {M u v : ℕ} (h : M ∣ u^v) : M ∣ (u.gcd M)^v :=
  (Nat.dvd_gcd h (dvd_refl M)).trans (gcd_pow_left_dvd_pow_gcd (a := u) (b := M))

theorem composite_lift {M k n a b e v : ℕ} (hc : M.Coprime 2)
    (ha : 0 < a) (ha' : Above a M) (hM : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n)
    (hr : a*k = b*n+e) (he : k^a = 2^e * n^b) :
    M ∣ 2^k-k := by
  have hm : k^a ≡ (2^k)^a [MOD M] := by
    rw [he, ← pow_mul, mul_comm k, hr, add_comm, pow_add, mul_comm b, pow_mul]
    exact ((pow_congr hn).pow b).mul_left _
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left Nat.lt_two_pow_self.le a)).mp hm
  rw [← geom_sum₂_mul_of_ge Nat.lt_two_pow_self.le a, mul_comm] at hdiv
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_of_dvd ?_) hdiv
  intro p hp hpm
  have hd := hp.dvd_of_dvd_pow (hpm.trans hM)
  have hs : (∑ i ∈ range a, (2^k)^i * k^(a-1-i)) ≡
      ∑ _i ∈ range a, k^(a-1) [MOD p] := by
    apply Nat.ModEq.sum
    intro i hi
    have hi' := mem_range.mp hi
    calc
      _ ≡ k^i * k^(a-1-i) [MOD p] := ((pow_congr hd).symm.pow i).mul_right _
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ a-1)]
  rw [sum_const, card_range, smul_eq_mul] at hs
  intro hv
  have hx := (hs.dvd_iff (dvd_refl _)).mp hv
  rcases hp.dvd_mul.mp hx with h|h
  · exact (ha' p hp hpm).not_ge (Nat.le_of_dvd ha h)
  · have hd' := hp.dvd_of_dvd_pow h
    have hh := dvd_add hd hd'
    rw [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at hh
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (hp.dvd_of_dvd_pow hh)) hc

theorem IGrid.dvd_any {n k v B H A W M g : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}
    (hg : IGrid n k v B H A W D f t) (hp : M.Coprime 2) (hk : g ∣ 2^k-k)
    (hn : M ∣ 2^n-n) (hM : M ∣ g^v) :
    M ∣ (iaux B D k n f t).natAbs := by
  have h : (M:ℤ) ∣ isum B D 0 (2^k) k := by
    apply (Int.natCast_dvd_natCast.mpr hM).trans
    rw [Int.natCast_pow]
    have hcard := hg.cards
    exact ((pow_dvd_pow _ (by omega : v ≤ B-D.card)).trans
      (pow_dvd_pow_of_dvd (int_exp_dvd hk) _)).trans (isum_dvd _ _ _ _ _)
  have hd := Int.modEq_zero_iff_dvd.mp ((hg.modEq hn).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)))
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hh
  exact (hp.pow_right _).dvd_of_dvd_mul_left hh

theorem composite_grid {n k M p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hc : M.Coprime 2) (haM : Above q M) (hM : M ∣ (2^k-k)^v) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : M ∣ 2^n-n) (hpn' : p ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩
    have hnqk : n ≤ q*k :=
      (Nat.le_mul_of_pos_left _ hb).trans ((by omega : b*n ≤ a*k).trans (Nat.mul_le_mul_right k haq))
    exact ⟨no_power_two_ratio hrel hub hnqk hpk hpn',hrel,
      composite_lift hc ha (fun r hr hd => haq.trans_lt (haM r hr hd)) hM hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim






theorem group_bound {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2) (ha : Above q M)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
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
  rcases composite_grid hnL hk hkn hc ha hm hv hq hnq hlarge hgk hn (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl he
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





open scoped Classical
noncomputable def suppliedPrimes (n A k : ℕ) : Finset ℕ :=
  (2^n-n).primeFactors.filter fun p => A < p ∧ Prim k p

noncomputable def suppliedPart (n A k : ℕ) : ℕ :=
  ∏ p ∈ suppliedPrimes n A k, p^(2^n-n).factorization p

def exponentRatio (n k p : ℕ) : ℕ :=
  ((2^n-n).factorization p-1) / (2^k-k).factorization p + 1

noncomputable def growth (n A k : ℕ) : ℕ :=
  (suppliedPrimes n A k).sup (exponentRatio n k)

theorem supplied_dvd (n A k : ℕ) : suppliedPart n A k ∣ 2^n-n := by
  let z := 2^n-n
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'
  exact (prod_dvd_prod_of_subset (suppliedPrimes n A k) z.primeFactors
    (fun p => p^z.factorization p) (filter_subset _ _)).trans (dvd_of_eq he.symm)

theorem prime_supplied {n A k p : ℕ} (hp : p.Prime) (h : p ∣ suppliedPart n A k) :
    p ∈ suppliedPrimes n A k := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hq' := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  rw [← (hq'.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)]
  exact hq

theorem supplied_above (n A k : ℕ) : Above A (suppliedPart n A k) := by
  intro p hp h
  exact (mem_filter.mp (prime_supplied hp h)).2.1

theorem growth_ge {n A k p : ℕ} (hp : p ∈ suppliedPrimes n A k) :
    (2^n-n).factorization p ≤ growth n A k * (2^k-k).factorization p := by
  have hprim := (mem_filter.mp hp).2.2
  have hu : 0 < (2^k-k).factorization p :=
    (hprim.1.dvd_iff_one_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hprim.2.1
  have hlo : exponentRatio n k p ≤ growth n A k := le_sup hp
  have he := Nat.lt_mul_div_succ ((2^n-n).factorization p-1) hu
  apply le_trans _ (Nat.mul_le_mul_right _ hlo)
  rw [mul_comm]
  unfold exponentRatio
  omega

theorem supplied_power (n A k : ℕ) : suppliedPart n A k ∣ (2^k-k)^growth n A k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  have hs := prime_supplied hp ((dvd_pow_self p ha.ne').trans hpa)
  have he := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hpa.trans (supplied_dvd n A k))
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),Nat.factorization_pow]
  exact he.trans (growth_ge hs)

theorem supplied_pos (n A k : ℕ) : 0 < suppliedPart n A k :=
  Nat.pos_of_dvd_of_pos (supplied_dvd n A k) (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

open scoped Classical in
noncomputable def sourceSet (n A : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun k => (suppliedPrimes n A k).Nonempty

theorem supplied_cover {n A : ℕ} (hn : 0 < n) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ (∏ k ∈ sourceSet n A, suppliedPart n A k)*smallPart (2^n-n) A := by
  apply cover_part (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (prod_pos fun k _ => supplied_pos n A k)
  intro p v hp ha hpn hpv
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩)
    fun he => h ⟨p,he ▸ hprim⟩
  have hs : p ∈ suppliedPrimes n A k := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,ha,hprim⟩
  have hK : k ∈ sourceSet n A := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,hs⟩
  exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hpv)).trans
      ((dvd_prod_of_mem (fun p => p^(2^n-n).factorization p) hs).trans
        (dvd_prod_of_mem (suppliedPart n A) hK))




theorem bit_choice {b v n A L : ℕ} (hb : b ≤ n) (hv : 0 < v) (hl : 2 ≤ L)
    (ha : n ≤ A^2) (hbig : 2048*n*L*v < b^2) :
    ∃ q h : ℕ, 0 < q ∧ q ≤ A ∧ n ≤ q*h ∧ max (80*q*L*v) (4*h) < b := by
  have hbn : 2048*n < b^2 := lt_of_le_of_lt
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (Nat.le_mul_of_pos_right _ hv)) hbig
  have hb16 : 16 ≤ b := by nlinarith
  let h := b/8
  let q := n/h+1
  have hh : 0 < h := by unfold h; omega
  have hq : 0 < q := Nat.succ_pos _
  have hqh : n ≤ q*h := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hh).le
  have hqb : q*b ≤ 17*n := by
    have he : q*h ≤ n+h := by
      unfold q
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h1 : b ≤ 16*h := by unfold h; omega
    have h2 : 8*h ≤ b := by unfold h; omega
    nlinarith only [he,h2,hb,Nat.mul_le_mul_left q h1]
  have hqA : q ≤ A := by
    have hn : 0 < n := by omega
    have h1 : q^2*n ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2048)
      have h2 := Nat.pow_le_pow_left hqb 2
      nlinarith only [h2,Nat.mul_le_mul_left (q^2) hbn.le,sq_nonneg n]
    rw [sq n] at h1
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
      ((Nat.le_of_mul_le_mul_right h1 hn).trans ha))
  refine ⟨q,h,hq,hqA,hqh,max_lt ?_ (by unfold h; omega)⟩
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  nlinarith only [Nat.mul_le_mul_right (80*L*v) hqb,hbig,Nat.zero_le (n*L*v)]



noncomputable def sourceBits (n A k : ℕ) := Nat.log 2 (suppliedPart n A k) + 1

noncomputable def lightSources (n A L : ℕ) :=
  (sourceSet n A).filter fun k => sourceBits n A k ^ 2 ≤ 2048*n*L*growth n A k

theorem heavy_source {n A k L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hk : k ∈ sourceSet n A) (h : k ∉ lightSources n A L) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k ∧ suppliedPart n A k ∣ 2^k-k := by
  have hbig : 2048*n*L*growth n A k < sourceBits n A k ^ 2 :=
    lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hk,he⟩))
  obtain ⟨hk',p,hp⟩ := mem_filter.mp hk
  obtain ⟨hk0,hkn⟩ := mem_Ico.mp hk'
  have hpos := supplied_pos n A k
  have hb : sourceBits n A k ≤ n := by
    have he := (Nat.pow_log_le_self 2 hpos.ne').trans
      (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (supplied_dvd n A k))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans_lt (Nat.sub_lt (by positivity) (by omega)))
  have hv : 0 < growth n A k :=
    lt_of_lt_of_le (show 0 < exponentRatio n k p from Nat.succ_pos _) (le_sup hp)
  obtain ⟨q,h,hq,hqa,hqn,hmax⟩ := bit_choice hb hv hl ha hbig
  have hc := (supplied_above n A k).coprime (by decide : 0 < 2) ha2
  have hq' : Above q (suppliedPart n A k) := fun p hp hd => hqa.trans_lt (supplied_above n A k p hp hd)
  rcases group_bound hnL hl hk0 hkn hc hq' hq hqn (supplied_power n A k) (supplied_dvd n A k)
    with he|hle
  · exact he
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 hpos.ne').trans hle)
  unfold sourceBits at hmax
  -- Equality with the exact power of two must be excluded by oddness.
  have heq : max (80*q*L*growth n A k) (4*h) = Nat.log 2 (suppliedPart n A k) := by omega
  rw [heq] at hle
  have hp2 : 0 < Nat.log 2 (suppliedPart n A k) := by
    rw [← heq]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpow := le_antisymm hle (Nat.pow_log_le_self 2 hpos.ne')
  have hd : 2 ∣ suppliedPart n A k := hpow.symm ▸ dvd_pow_self 2 hp2.ne'
  exact ((supplied_above n A k 2 Nat.prime_two hd).not_ge ha2).elim



noncomputable def lightBits (n A L : ℕ) := ∑ k ∈ lightSources n A L, sourceBits n A k

noncomputable def growthTotal (n A : ℕ) := ∑ k ∈ sourceSet n A, growth n A k

theorem light_bits_square (n A L : ℕ) :
    (lightBits n A L)^2 ≤ 2048*n*L*(sourceSet n A).card*growthTotal n A := by
  let S := lightSources n A L
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hsq : (lightBits n A L)^2 ≤ S.card * ∑ k ∈ S, (sourceBits n A k)^2 := by
    simpa [lightBits,S] using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (sourceBits n A)
  have hsum : ∑ k ∈ S, (sourceBits n A k)^2 ≤ 2048*n*L*growthTotal n A := by
    unfold growthTotal
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset hsub)
    exact sum_le_sum fun k hk => (mem_filter.mp hk).2
  exact (hsq.trans (Nat.mul_le_mul (card_le_card hsub) hsum)).trans_eq (by ring)

theorem growth_cover (hc : okRelations = true) {n A L : ℕ}
    (hn : 0 < n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ 2^(n/2 + lightBits n A L) * smallPart (2^n-n) A := by
  let S := lightSources n A L
  let E := sourceSet n A \ S
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hE (k) (hk : k ∈ E) := heavy_source hl hnL ha ha2
    (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  have hsum : 2*(∑ k ∈ E,k) ≤ n := by
    rcases E.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    exact sum_bound hc hn (hE i hi).1 (fun k hk => (hE k hk).2.1)
  have he : ∏ k ∈ E, suppliedPart n A k ≤ 2^(n/2) := by
    calc
      _ ≤ ∏ k ∈ E, 2^k := prod_le_prod' fun k hk =>
        (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (hE k hk).2.2).trans (Nat.sub_le _ _)
      _ = _ := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : ∏ k ∈ S, suppliedPart n A k ≤ 2^lightBits n A L := by
    calc
      _ ≤ ∏ k ∈ S, 2^sourceBits n A k := prod_le_prod' fun k _ =>
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (suppliedPart n A k)).le
      _ = _ := prod_pow_eq_pow_sum _ _ _
  refine (supplied_cover hn h).trans (Nat.mul_le_mul_right _ ?_)
  rw [← prod_sdiff hsub, pow_add]
  exact Nat.mul_le_mul he hs


end PrimeCollision

