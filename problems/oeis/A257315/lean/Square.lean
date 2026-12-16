import Terms
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A U V W X Y q c l i j k m e : ℕ}

lemma saturated_incl (hi : 2 ≤ i) (hp : q.Prime) (hd : q ∣ a i)
    {p : ℕ} (h : p.Prime) (hdp : q ∣ p+32) (hlt : p+32 ≤ a (i+1)) :
    ∃ k ≥ 1, a k = p+32 := by
  rcases hlt.eq_or_lt with he|hl
  · exact ⟨i+1,by omega,he.symm⟩
  obtain ⟨k,hk,_,he⟩ := saturated hi hp hd h hdp hl
  exact ⟨k,hk,he⟩

lemma return_of_dirty (sc : Scale A U V W) (hk : 1 ≤ k)
    (hh : W < a k) (hsm : Small A (a k)) :
    ∃ j : Returns U V, a (j.val+1) = a k := by
  have hbase := sc.start.trans (sc.nu.trans (sc.uv.trans sc.vw))
  have hk3 : 3 ≤ k := by
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact hh.not_ge ((by decide : a 1 ≤ 35).trans hbase)
    · exact hh.not_ge hbase
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hj,hp,hd,_⟩ := has_shared j (by omega)
  have hg := (a_odd_and_ge_35 hj).2
  have hprev : V < a j := by
    by_contra! hle
    exact hh.not_ge (sc.c3 j hj s hp hd ((Nat.le_of_dvd (by omega) hd).trans hle))
  obtain ⟨b,hb,hba,hbd⟩ := hsm
  exact ⟨⟨j,hj,hprev,sc.vw.trans_lt hh,sc.c1 (j+1) (by omega) b hb hbd hba⟩,rfl⟩



lemma count_big_divisors (hm : 0 < m) (S : Finset ℕ)
    (h : ∀ q ∈ S, q.Prime ∧ q ∣ m ∧ m ≤ q^e) :
    S.card ≤ e := by
  rcases S.eq_empty_or_nonempty with h0|hs
  · simp [h0]
  let d := S.min' hs
  have hd := h d (S.min'_mem hs)
  have hsub : S ⊆ m.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨(h q hq).1,(h q hq).2.1,hm.ne'⟩
  have hle : d^S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun q hq => S.min'_le q hq)
  apply (Nat.pow_le_pow_iff_right hd.1.one_lt).mp
  exact hle.trans ((Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset S _ id hsub).trans
    (Nat.prod_primeFactors_dvd m))).trans hd.2.2)

def Spoiled (U V e q : ℕ) : Prop :=
  ∃ j : Returns U V, q ∣ a (j.val+1) ∧ a (j.val+1) ≤ q^e

open scoped Classical in
lemma count_spoiled (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) :
    (S.filter (Spoiled U V e)).card ≤ e * Nat.card (Returns U V) := by
  classical
  let _ := Fintype.ofFinite (Returns U V)
  let T := (Finset.univ : Finset (Returns U V)).image (fun j => a (j.val+1))
  have ht : T.card ≤ Nat.card (Returns U V) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact Finset.card_image_le
  let S' := S.filter (Spoiled U V e)
  have hex (q : ℕ) (hq : q ∈ S') : ∃ m ∈ T, q ∣ m ∧ m ≤ q^e := by
    obtain ⟨j,hd,hle⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hd,hle⟩
  choose! f hf using hex
  refine le_trans ?_ (Nat.mul_le_mul_left e ht)
  apply Finset.card_le_mul_card_image_of_maps_to (f := f) (fun q hq => (hf q hq).1)
  intro m hm
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
  apply count_big_divisors (Nat.zero_lt_of_lt j.property.2.2.1)
  intro q hq
  obtain ⟨hqs,he⟩ := Finset.mem_filter.mp hq
  exact ⟨hp q (Finset.mem_filter.mp hqs).1,he ▸ (hf q hqs).2⟩


def Door (X Y q : ℕ) : Prop :=
  X < q ∧ q ≤ Y ∧ q.Prime ∧ ∃ i, Exit Y i ∧ q = (a i).minFac

lemma door_of_exit (hc : Control X Y) (hx : Exit Y i) :
    Door X Y (a i).minFac := by
  have hg := (a_odd_and_ge_35 hx.1).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  refine ⟨?_,(Nat.minFac_le (by omega : 0 < a i)).trans hx.2.1,hp,i,hx,rfl⟩
  exact lt_of_not_ge (fun h => hx.2.2.1.not_ge
    (hc _ hx.1 _ hp (Nat.minFac_dvd _) h))

lemma door_inj (hx : Exit Y i) (hy : Exit Y j)
    (he : (a i).minFac = (a j).minFac) : i = j := by
  have hg := (a_odd_and_ge_35 hx.1).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hd : (a i).minFac ∣ a j := he.symm ▸ Nat.minFac_dvd _
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (hx.2.2.1.not_ge ((later_ge hx.1 hl hp (Nat.minFac_dvd _) hd).trans hy.2.1)).elim
  · exact hl
  exact (hy.2.2.1.not_ge ((later_ge hy.1 hl hp hd (Nat.minFac_dvd _)).trans hx.2.1)).elim

lemma count_doors (h : Scale A U V W) :
    ∃ S : Finset ℕ, Nat.card (Returns U V)+1 ≤ S.card ∧ ∀ q ∈ S, Door U V q := by
  classical
  -- Recover exit indices directly from the return times, including the last exit.
  have ex (x : Returns U V) : ∃ i, Exit V i ∧ i < x.val ∧
      ∀ k, i < k → k ≤ x.val → V < a k :=
    return_exit (h.start.trans (h.nu.trans h.uv))
      ⟨x.property.1,x.property.2.1,x.property.2.2.1,x.property.2.2.2.trans h.uv⟩
  choose i hi using ex
  obtain ⟨j,hj,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  have hsep (x y : Returns U V) (hlt : x.val < y.val) : i x ≠ i y := by
    intro he
    have hlow := x.property.2.2.2.trans h.uv
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact hh.not_ge hlow
    exact ((hi y).2.2 (x.val+2) (by have := (hi x).2.1; omega) ht).not_ge hlow
  have hne (x : Returns U V) : i x ≠ j :=
    fun he => (hl (x.val+2) (by have := (hi x).2.1; omega)).not_ge
      (x.property.2.2.2.trans h.uv)
  let J : Option (Returns U V) → ℕ := fun x => x.elim j i
  have hh (x : Option (Returns U V)) : Exit V (J x) := by
    cases x with
    | none => exact hj
    | some x => exact (hi x).1
  have hJ : Function.Injective J := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hne _ hxy.symm).elim
    · exact (hne _ hxy).elim
    rename_i x y
    rcases lt_trichotomy x.val y.val with hlt|he|hlt
    · exact (hsep x y hlt hxy).elim
    · exact congrArg some (Subtype.ext he)
    exact (hsep y x hlt hxy.symm).elim
  let _ := Fintype.ofFinite (Returns U V)
  let F := fun x => (a (J x)).minFac
  have hinj : Function.Injective F :=
    fun x y he => hJ (door_inj (hh x) (hh y) he)
  refine ⟨Finset.univ.image F,?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ,Fintype.card_option,
      Nat.card_eq_fintype_card]
  intro q hq
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
  exact door_of_exit h.c2 (hh x)


lemma door_witness (hd : Door X Y q) (hc : Control X Y) :
    ∃ i c, Exit Y i ∧ q ∣ a i ∧ X < c ∧ q*c ≤ a (i+1) ∧ (q*c-32).Prime ∧
       ¬Small X (q*c) ∧ (q ≤ c ∨ ((q-32).Prime ∧ a i = q ∧ a (i+1) = q*c)) := by
  obtain ⟨hqx,hqy,hp,i,he,hmin⟩ := hd
  have hd : q ∣ a i := hmin.symm ▸ Nat.minFac_dvd _
  have hg := (a_odd_and_ge_35 he.1).2
  by_cases h : (a i).Prime
  · have hq : q = a i := hmin.trans h.minFac_eq
    obtain ⟨s,hs⟩ := has_shared _ he.1
    have hsq := (Nat.prime_dvd_prime_iff_eq hs.2.1 hp).mp (hq.symm ▸ hs.2.2.1)
    obtain ⟨c,hc'⟩ : q ∣ a (i+1) := hsq ▸ hs.2.2.2
    have hbig := (exit_product hc he (hsq ▸ hs : Shared q i)).2.2
    rw [hc'] at hbig
    refine ⟨i,c,he,hd,Nat.lt_of_mul_lt_mul_left hbig,hc'.ge,?_,?_,Or.inr ⟨?_,hq.symm,hc'⟩⟩
    · rw [← hc']
      exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
    · rw [← hc']
      rintro ⟨d,hdp,hx,hdd⟩
      exact he.2.2.2.not_ge (hc _ (Nat.le_succ_of_le he.1) _ hdp hdd hx)
    · rw [hq]
      exact sub_32_mapsTo (Set.mem_Ici.mpr (by have := he.1; omega : 1 ≤ i))
  obtain ⟨c,hc'⟩ := hd
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < a i) h
  rw [← hmin,pow_two,hc'] at hsq
  have hqc := Nat.le_of_mul_le_mul_left hsq hp.pos
  refine ⟨i,c,he,⟨c,hc'⟩,hqx.trans_le hqc,hc'.ge.trans (he.2.1.trans he.2.2.1.le),
    ?_,?_,Or.inl hqc⟩
  · rw [← hc']
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by have := he.1; omega : 1 ≤ i))
  rw [← hc']
  rintro ⟨d,hdp,hx,hdd⟩
  exact he.2.2.1.not_ge (hc i he.1 _ hdp hdd hx)


def Rich (A l q : ℕ) : Prop :=
  q.Prime ∧ ∃ c, A < c ∧ q*c ≤ q^l ∧ (q*c-32).Prime ∧
    (∀ d : ℕ, d.Prime → d ∣ q*c → q < d^l) ∧
    (q ≤ c ∨ (q-32).Prime) ∧ ClearTo A q (q*c)

lemma door_rich (sc : Scale A U V W) (hw : W ≤ X)
    (hd : Door X (X^l) q) (hc : Control X (X^l)) (hcq : Control q (q^l))
    (h : ¬Spoiled U V l q) : Rich A l q := by
  obtain ⟨i,c,he,hdiv,hxc,hlt,hp',hsm,hpair⟩ := door_witness hd hc
  have hp := hd.2.2.1
  have hlt' := hlt.trans (hcq i he.1 _ hp hdiv le_rfl)
  have haw := sc.nu.trans (sc.uv.trans sc.vw)
  refine ⟨hp,c,(haw.trans hw).trans_lt hxc,hlt',hp',?_,hpair.imp_right And.left,?_⟩
  · intro d hdp hdd
    have hxd : X < d := lt_of_not_ge (fun hle => hsm ⟨d,hdp,hle,hdd⟩)
    have hX := sc.start.trans (haw.trans hw)
    have hl : l ≠ 0 := by
      intro hz
      have := hd.2.1
      rw [hz,pow_zero] at this
      have := hp.two_le
      omega
    exact hd.2.1.trans_lt (Nat.pow_lt_pow_left hxd hl)
  intro p hpp hpd hple hps
  obtain ⟨k,hk,hke⟩ := saturated_incl he.1 hp hdiv hpp hpd (hple.trans hlt)
  have hh : W < a k := by
    rw [hke]
    exact (hw.trans_lt hd.1).trans_le (Nat.le_of_dvd (by omega) hpd)
  obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hps)
  apply h
  exact ⟨j,by rw [hj,hke]; exact hpd,by rw [hj,hke]; exact hple.trans hlt'⟩


def BandPoint (l W R q : ℕ) : Prop :=
  ∃ X, W ≤ X ∧ X^l ≤ R ∧ Door X (X^l) q

lemma sample_doors (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hctrl : ∀ X ≥ A, X ≤ X^l ∧ Control X (X^l))
    (hmin : ∀ X ≥ A, m ≤ retCount l X) (n : ℕ) :
    ∃ S : Finset ℕ, n*(m+1) ≤ S.card ∧
      ∀ q ∈ S, BandPoint l (A^(l^3)) (A^(l^(3+2*n))) q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hp⟩ := ih
    let Z := A^(l^(3+2*n))
    have haz : A ≤ Z := Nat.le_self_pow (pow_pos hl _).ne' _
    have hwz : A^(l^3) ≤ Z :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hl (by omega))
    obtain ⟨h1,c1⟩ := hctrl Z haz
    obtain ⟨h2,c2⟩ := hctrl _ (haz.trans h1)
    obtain ⟨h3,c3⟩ := hctrl _ ((haz.trans h1).trans h2)
    obtain ⟨T,ht,hpt⟩ := count_doors ⟨ha.trans haz,h1,h2,h3,c1,c2,c3⟩
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨X,_,hX,h⟩ := hp q hq
      exact (hpt q hq').1.not_ge (h.2.1.trans (hX.trans h1))
    have he : A^(l^(3+2*(n+1))) = (Z^l)^l := by
      rw [show 3+2*(n+1) = 3+2*n+1+1 by omega,pow_succ l,pow_succ l,pow_mul A,pow_mul A]
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul]
      exact Nat.add_le_add hs ((Nat.add_le_add_right (hmin _ haz) 1).trans ht)
    intro q hq
    rw [he]
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨X,hx,hX,h⟩ := hp q hq
      exact ⟨X,hx,hX.trans (h1.trans h2),h⟩
    exact ⟨_,hwz.trans h1,le_rfl,hpt _ hq⟩


def RichBand (l e n : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ S : Finset ℕ, n ≤ S.card ∧
    ∀ q ∈ S, A^(l^3) < q ∧ q ≤ A^e ∧ Rich A l q

theorem rich_bands (h : ¬Perm) : ∃ l ≥ 1, ∀ n, RichBand l (l^(3+2*(n+l))) n := by
  classical
  obtain ⟨l,hl,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  refine ⟨l,hl,?_⟩
  intro n D
  let P (m : ℕ) := ∃ A ≥ max 35 (max B D), retCount l A = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hc (X : ℕ) (hx : A ≤ X) := hB X (by omega)
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  obtain ⟨S,hs,hq⟩ := sample_doors hl (by omega : 35 ≤ A) hc hmin (n+l)
  have hp (q : ℕ) (hq' : q ∈ S) : Nat.Prime q := by
    obtain ⟨_,_,_,hd⟩ := hq q hq'
    exact hd.2.2.1
  let U := A^l
  let V := U^l
  let W := V^l
  have hw : W = A^(l^3) := by simp [W,V,U,pow_succ l 2,pow_two,pow_mul]
  obtain ⟨h1,c1⟩ := hc A le_rfl
  obtain ⟨h2,c2⟩ := hc U h1
  obtain ⟨h3,c3⟩ := hc V (h1.trans h2)
  have sc : Scale A U V W := ⟨by omega,h1,h2,h3,c1,c2,c3⟩
  refine ⟨A,by omega,by omega,S.filter (fun q => ¬Spoiled U V l q),?_,?_⟩
  · have hle := count_spoiled (U := U) (V := V) (e := l) S hp
    have ht := Finset.card_filter_add_card_filter_not (s := S) (Spoiled U V l)
    change (S.filter (Spoiled U V l)).card ≤ l * retCount l A at hle
    rw [add_mul,mul_add l,mul_one] at hs
    have := Nat.le_mul_of_pos_right n (by omega : 0 < retCount l A + 1)
    omega
  intro q hmem
  obtain ⟨hqs,hn⟩ := Finset.mem_filter.mp hmem
  obtain ⟨X,hx,hx',hd⟩ := hq q hqs
  have hwx := hw.le.trans hx
  have hax := ((h1.trans h2).trans h3).trans hwx
  exact ⟨hx.trans_lt hd.1,hd.2.1.trans hx',door_rich sc hwx hd (hc _ hax).2
    (hc _ (hax.trans hd.1.le)).2 hn⟩

#print axioms rich_bands

