import First
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e d r s : ℕ}

def Via (l s q d : ℕ) : Prop :=
  s.Prime ∧ s ∣ d ∧ q*d ≤ s^l ∧ ∃ j, Shared s j ∧ a (j+1) = q*d

lemma entered_before (_hW : 35 ≤ W) (hw : W^l < q) (hq : 35 < q)
    (hc : ∀ n ≥ W, Control n (n^l)) (hp : q.Prime) (hai : a i = q)
    (hk : 1 ≤ k) (hki : k ≤ i) (hd : 2 ≤ d) (hak : a k = q*d) :
    ∃ s, W < s ∧ Via l s q d := by
  have hkd : q < a k := by rw [hak]; exact lt_mul_of_one_lt_right hp.pos hd
  have hk3 : 3 ≤ k := by
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hs⟩ := has_shared j (by omega)
  have hsw : W < s := by
    by_contra! hle
    exact (hw.trans hkd).not_ge (hc W le_rfl _ hs.1 _ hs.2.1 hs.2.2.1 hle)
  have hne : s ≠ q := by
    intro h
    have hdq : s ∣ a i := by rw [hai,h]
    have hle := later_ge hs.1 hki hs.2.1 hs.2.2.1 hdq
    omega
  have hsd : s ∣ d := (hs.2.1.dvd_mul.mp (hak ▸ hs.2.2.2 : s ∣ q*d)).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs.2.1 hp).mp h))
  exact ⟨s,hsw,hs.2.1,hsd,hak.ge.trans (hc _ hsw.le _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl),
    j,hs,hak⟩

lemma prior_multipliers (hW : 35 ≤ W) (hw : W^l < q) (hq : 35 < q)
    (hc : ∀ n ≥ W, Control n (n^l)) (hp : q.Prime) (hi : 2 ≤ i) (hai : a i = q)
    (hai' : a (i+1) = q*c) (hd : 2 ≤ d) (hdc : d < c) (hpp : (q*d-32).Prime) :
    ∃ s, W < s ∧ Via l s q d := by
  have hge := hpp.two_le
  have hsub : q*d-32+32 = q*d := by omega
  obtain ⟨k,hk,hki,hak⟩ := saturated hi hp (by rw [hai]) hpp
    (by rw [hsub]; exact dvd_mul_right _ _)
    (by rw [hsub,hai']; exact Nat.mul_lt_mul_of_pos_left hdc hp.pos)
  exact entered_before hW hw hq hc hp hai hk hki hd (hak.trans hsub)


def TwoBelow (A q : ℕ) : Prop :=
  q.Prime ∧ (q-32).Prime ∧ ∃ i ≥ 3, a i = q ∧
    ∃ d c, 2 ≤ d ∧ d < c ∧ c < q ∧ a (i-1) = q*d ∧ a (i+1) = q*c ∧
      (q*d-32).Prime ∧ (q*c-32).Prime ∧ ClearTo A q (q*c) ∧
      (∀ j ≥ 2, q ∣ a j → a (j+1) < q^2)

lemma classify_spill (sc : Scale A U V W) (hw : W ≤ X)
    (hd : SpillPrime X (X^l) q) (hcq : Control q (q^l))
    (h : ¬Spoiled U V l q) (hno : ¬HighTest A l q) : TwoBelow A q := by
  obtain ⟨hqx,hqy,hp,i,⟨hi,hprev,hcur,hnex⟩,hmin⟩ := hd
  have hi2 : 2 ≤ i := by omega
  have hd : q ∣ a i := hmin.symm ▸ Nat.minFac_dvd _
  have hcl {j : ℕ} := clear_unspoiled (i := j) sc (hw.trans_lt hqx) hp hcq h
  have hbound := hcq _ hi2 q hp hd le_rfl
  have haq := (sc.nu.trans (sc.uv.trans (sc.vw.trans hw))).trans_lt hqx
  have hai : a i = q := by
    by_contra hne
    have hg := (a_odd_and_ge_35 hi2).2
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < a i)
      (fun h => hne (hmin.trans h.minFac_eq).symm)
    rw [← hmin] at hsq
    obtain ⟨c,he⟩ := hd
    have hqc : q ≤ c := Nat.le_of_mul_le_mul_left
      (by rw [← he,← pow_two]; exact hsq) hp.pos
    have hlt := hcur.trans hnex.le
    apply hno
    refine ⟨hp,c,haq.trans_le hqc,he.ge.trans (hlt.trans hbound),?_,?_⟩
    · rw [← he]
      exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
    rw [← he,max_eq_left hsq]
    exact (hcl hi2 ⟨c,he⟩).mono hlt
  obtain ⟨s,hs⟩ := has_shared _ hi2
  have hsq := (Nat.prime_dvd_prime_iff_eq hs.2.1 hp).mp (hai ▸ hs.2.2.1)
  obtain ⟨c,he⟩ : q ∣ a (i+1) := hsq ▸ hs.2.2.2
  have hclc : ClearTo A q (q*c) := he ▸ hcl hi2 hd
  have hpc : (q*c-32).Prime := by
    rw [← he]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  have hqc := hqy.trans_lt (hnex.trans_eq he)
  have hc : 1 < c := Nat.lt_of_mul_lt_mul_left (by rwa [mul_one] : q*1 < q*c)
  have hac : A < c := by
    by_contra! hle
    have := hpc.two_le
    have heq : q*c-32+32 = q*c := by omega
    apply hclc _ hpc (by rw [heq]; exact dvd_mul_right _ _) heq.le
    rw [heq]
    exact ⟨c.minFac,Nat.minFac_prime (by omega),(Nat.minFac_le (by omega)).trans hle,
      (Nat.minFac_dvd _).trans (dvd_mul_left _ _)⟩
  have hsmall (j : ℕ) (hj : 2 ≤ j) (hdj : q ∣ a j) : a (j+1) < q^2 := by
    by_contra! hge
    apply hno
    refine ⟨hp,c,hac,he.ge.trans hbound,hpc,?_⟩
    rcases le_total (q*c) (q^2) with hh|hh
    · rw [max_eq_right hh]
      exact (hcl hj hdj).mono hge
    rw [max_eq_left hh]
    exact hclc
  have hcq' : c < q := Nat.lt_of_mul_lt_mul_left
    ((he.ge.trans_lt (hsmall i hi2 hd)).trans_eq (pow_two q))
  obtain ⟨r,hr⟩ := has_shared (i-1) (by omega)
  have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr.2.1 hp).mp (by
    have := hr.2.2.2
    rwa [Nat.sub_add_cancel (by omega),hai] at this)
  obtain ⟨d,he'⟩ : q ∣ a (i-1) := hrq ▸ hr.2.2.1
  have hdc : d < c := Nat.lt_of_mul_lt_mul_left
    (he'.ge.trans_lt (hprev.trans_lt (hnex.trans_eq he)))
  have hd2 : 2 ≤ d := by
    have hg := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    by_contra! hlt
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · rw [mul_zero] at he'; omega
    rw [mul_one] at he'
    exact a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i) (he'.trans hai.symm)
  refine ⟨hp,?_,i,hi,hai,d,c,hd2,hdc,hcq',he',he,?_,hpc,hclc,hsmall⟩
  · rw [← hai]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
  rw [← he']
  exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i-1))


def Ray (A l s q : ℕ) : Prop :=
  s.Prime ∧ s < q ∧ q < s^l ∧ TwoBelow A q ∧ Desert l q ∧
  ∃ d c, 2 ≤ d ∧ d < c ∧ c < q ∧ Via l s q d ∧ (q*d-32).Prime ∧ (q*c-32).Prime ∧
    ∀ v ≥ 2, v < c → (q*v-32).Prime → ∃ t > A, Via l t q v

lemma get_ray (sc : Scale A U V W) (hw : W^l < q) (hwq : W < q)
    (hc : ∀ n ≥ W, Control n (n^l)) (h : TwoBelow A q) :
    ∃ s > W, Ray A l s q := by
  have haw := sc.nu.trans (sc.uv.trans sc.vw)
  have hW := sc.start.trans haw
  obtain ⟨hp,_,i,hi,hai,d,c,hd,hdc,hcq,_,he,hpd,hpc,_⟩ := id h
  have hv (v : ℕ) (hv2 : 2 ≤ v) (hvc : v < c) (hvp : (q*v-32).Prime) :=
    prior_multipliers hW hw (hW.trans_lt hwq) hc hp (by omega : 2 ≤ i) hai he hv2 hvc hvp
  obtain ⟨s,hs,hvia⟩ := hv d hd hdc hpd
  have hsd := Nat.le_of_dvd (by omega : 0 < d) hvia.2.1
  have hlt (v : ℕ) (hv2 : 2 ≤ v) (hvc : v < c) (hvp : (q*v-32).Prime) :
      q < v^l := by
    obtain ⟨t,_,ht⟩ := hv v hv2 hvc hvp
    have htv := Nat.le_of_dvd (by omega : 0 < v) ht.2.1
    exact (lt_mul_of_one_lt_right hp.pos hv2).trans_le (ht.2.2.1.trans (Nat.pow_le_pow_left htv _))
  have hdes : Desert l q := by
    intro v hv2 hvq hvp
    have hvl : v < c := by
      by_contra! hle
      exact (hlt d hd hdc hpd).not_ge ((Nat.pow_le_pow_left (hdc.le.trans hle) _).trans hvq)
    exact (hlt v hv2 hvl hvp).not_ge hvq
  refine ⟨s,hs,hvia.1,by omega,(lt_mul_of_one_lt_right hp.pos hd).trans_le hvia.2.2.1,
    h,hdes,d,c,hd,hdc,hcq,hvia,hpd,hpc,?_⟩
  intro v hv2 hvc hvp
  obtain ⟨t,ht,hv'⟩ := hv v hv2 hvc hvp
  exact ⟨t,haw.trans_lt ht,hv'⟩

lemma ray_charged (sc : Scale A U V W) (hs : W < s)
    (hc : Control s (s^l)) (hno : ¬HighTest A l s)
    (h : Ray A l s q) : Spoiled U V l s := by
  by_contra hn
  obtain ⟨hp,hsq,_,_,_,d,c,hd,hdc,hcq,⟨_,hsd,hle,j,hj,he⟩,hpd,_⟩ := h
  obtain ⟨v,hdv⟩ := hsd
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero] at hdv; omega)
  have he' : s*(q*v) = q*d := by rw [hdv,mul_left_comm]
  have hsqv := hsq.trans_le (Nat.le_mul_of_pos_right q hv)
  have haws := (sc.nu.trans (sc.uv.trans sc.vw)).trans_lt hs
  have hqv : s^2 ≤ q*d := by rw [← he',pow_two]; exact Nat.mul_le_mul_left _ hsqv.le
  apply hno
  refine ⟨hp,q*v,haws.trans hsqv,he'.le.trans hle,by rwa [he'],?_⟩
  rw [he',max_eq_left hqv,← he]
  exact clear_unspoiled sc hs hp hc hn hj.1 hj.2.2.1


lemma rays_count (A W : ℕ)
    (S : Finset ℕ) (hs : (k+1)*l*Nat.card (Returns U V) < S.card)
    (hp : ∀ q ∈ S, Nat.Prime q)
    (h : ∀ q ∈ S, ¬Spoiled U V l q → ∃ s, Spoiled U V l s ∧ W < s ∧ Ray A l s q) :
    ∃ s > W, ∃ T : Finset ℕ, k ≤ T.card ∧ ∀ q ∈ T, Ray A l s q := by
  classical
  have hex (q : ℕ) (hq : q ∈ S) : ∃ s, Spoiled U V l s ∧ Nat.Prime s ∧
      (s = q ∨ (W < s ∧ Ray A l s q)) := by
    by_cases hh : Spoiled U V l q
    · exact ⟨q,hh,hp q hq,Or.inl rfl⟩
    obtain ⟨s,h1,h2,h3⟩ := h q hq hh
    exact ⟨s,h1,h3.1,Or.inr ⟨h2,h3⟩⟩
  choose! f hf using hex
  have him (s : ℕ) (hs' : s ∈ S.image f) : Spoiled U V l s ∧ Nat.Prime s := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs'
    exact ⟨(hf q hq).1,(hf q hq).2.1⟩
  have hle := count_spoiled (U := U) (V := V) (e := l) (S.image f)
    (fun s hs' => (him s hs').2)
  rw [Finset.filter_true_of_mem (fun s hs' => (him s hs').1)] at hle
  have hc : ∃ s ∈ S.image f, k+1 < (S.filter (fun q => f q = s)).card := by
    by_contra! hh
    rw [mul_assoc] at hs
    exact hs.not_ge ((Finset.card_le_mul_card_image (f := f) S (k+1) hh).trans
      (Nat.mul_le_mul_left _ hle))
  obtain ⟨s,_,hbig⟩ := hc
  let T := (S.filter (fun q => f q = s)).erase s
  have ht : k < T.card := by
    unfold T
    by_cases hh : s ∈ S.filter (fun q => f q = s)
    · rw [Finset.card_erase_of_mem hh]; omega
    rw [Finset.erase_eq_of_notMem hh]; omega
  have hr (q : ℕ) (hq : q ∈ T) : W < s ∧ Ray A l s q := by
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqs,he⟩ := Finset.mem_filter.mp hq'
    have hh := (hf q hqs).2.2
    rw [he] at hh
    exact hh.resolve_left (Ne.symm hne)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht)
  exact ⟨s,(hr q hq).1,T,ht.le,fun q hq => (hr q hq).2⟩


def PrimeStars (l : ℕ) : Prop :=
  ∀ D k, ∃ A ≥ D, 35 ≤ A ∧ ∃ s > A^(l^3), ∃ S : Finset ℕ,
    k ≤ S.card ∧ ∀ q ∈ S, Ray A l s q

lemma build_stars (hl : 1 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (hno : ∀ e > 0, ¬SquareOften l e) : PrimeStars l := by
  classical
  intro D k
  let n := (k+1)*l
  let e := l^(3+2*n)*l
  have he : 0 < e := Nat.mul_pos (pow_pos hl _) hl
  have hn := hno e he
  unfold SquareOften at hn
  push Not at hn
  obtain ⟨M,hM⟩ := hn
  let P (m : ℕ) := ∃ X ≥ max 35 (max B (max M D)), retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,hret⟩ := Nat.find_spec hex
  let W := A^(l^3)
  let Y := A^l
  have hC (X : ℕ) (hx : A ≤ X) := hc X (by omega)
  have sc := power_scale (by omega : 35 ≤ A) hC
  have haw : A ≤ W := sc.nu.trans (sc.uv.trans sc.vw)
  have hw : W ≤ W^l := (hC W haw).1
  have hy : A ≤ Y := sc.nu
  have hmin (X : ℕ) (hx : Y ≤ X) : retCount l A ≤ retCount l X :=
    hret.le.trans (Nat.find_min' hex ⟨X,ha.trans (hy.trans hx),rfl⟩)
  obtain ⟨S,hs,hq⟩ := sample_spills hl (sc.start.trans hy)
    (fun X hx => hC X (hy.trans hx)) hmin n
  have hw' : Y^(l^3) = W^l := by
    unfold W Y
    rw [← pow_mul,← pow_mul,mul_comm l]
  have he' : Y^(l^(3+2*n)) = A^e := by
    unfold e Y
    rw [← pow_mul,mul_comm l]
  rw [hw',he'] at hq
  have hp (q : ℕ) (hq' : q ∈ S) : Nat.Prime q := by
    obtain ⟨_,_,_,hd⟩ := hq q hq'
    exact hd.2.2.1
  have hlt : n*retCount l A < S.card :=
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos (Nat.succ_pos k) hl)).trans_le hs
  refine ⟨A,by omega,sc.start,rays_count (U := A^l) (V := (A^l)^l) A W S hlt hp ?_⟩
  intro q hqs hclean
  obtain ⟨X,hx,hx',hd⟩ := hq q hqs
  have hwq := hx.trans_lt hd.1
  have hq' := hw.trans_lt hwq
  have hq'' := hd.2.1.trans hx'
  have h2 := classify_spill sc (hw.trans hx) hd (hC _ (haw.trans hq'.le)).2 hclean
    (hM _ (by omega) sc.start _ hq' hq'')
  obtain ⟨s,hsw,hr⟩ := get_ray sc hwq hq' (fun t ht => (hC _ (haw.trans ht)).2) h2
  have hno' := hM _ (by omega) sc.start _ hsw (hr.2.1.le.trans hq'')
  exact ⟨s,ray_charged sc hsw (hC _ (haw.trans hsw.le)).2 hno' hr,hsw,hr⟩

theorem square_or_stars (h : ¬Perm) : ∃ l ≥ 1, (∃ e > 0, SquareOften l e) ∨ PrimeStars l := by
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨l,hl,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  push Not at hn
  exact build_stars hl hB hn

#print axioms square_or_stars

