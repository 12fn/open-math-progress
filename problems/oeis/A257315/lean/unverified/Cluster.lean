import Polynomial
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Recorded (N U V q : ℕ) : Prop :=
  q.Prime ∧ V < q ∧ ∃ j ≥ 2, V < a j ∧ V < a (j+1) ∧ a (j+2) ≤ U ∧
    ∃ c ≤ N, 2 ≤ c ∧ a (j+1) = q*c

def Records (N U V : ℕ) := {q // Recorded N U V q}

variable {N U V W A q r i j t : ℕ}

lemma recorded_unique {c d : ℕ} (hp : q.Prime) (hd : 0 < d)
    (hle : d < q) (he : q*c = r*d) (hr : r.Prime) : q = r := by
  have hdiv : q ∣ r*d := he ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
  exact (hle.not_ge (Nat.le_of_dvd hd h)).elim

lemma finite_records (hnv : N ≤ V) : Finite (Records N U V) := by
  have hrec (x : Records N U V) := x.property.2.2
  choose j hj using hrec
  let f (x : Records N U V) : Fin (U+1) := ⟨a (j x+2),Nat.lt_succ_of_le (hj x).2.2.2.1⟩
  apply Finite.of_injective f
  intro x y h
  have he : j x+2 = j y+2 :=
    a_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (congrArg Fin.val h)
  obtain ⟨c,_,_,hc⟩ := (hj x).2.2.2.2
  obtain ⟨d,hd,hd',he'⟩ := (hj y).2.2.2.2
  apply Subtype.ext
  apply recorded_unique (c := c) (d := d) x.property.1 (by omega)
    (hd.trans_lt (hnv.trans_lt x.property.2.1)) _ y.property.1
  rw [← hc,← he',Nat.add_right_cancel he]

def Launches (N q : ℕ) : Prop :=
  ∃ i, Shared q i ∧ q*N < a (i+1)

def Hit (A q : ℕ) : Prop := ∃ c ≤ A, Makes q c

lemma launch_record (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
    (ctrl : Control A U) (han : A ≤ N) (hq : V < q)
    (hla : Launches N q) (hh : Hit A q) : Recorded A U V q := by
  obtain ⟨i,⟨hi,hp,hd,_⟩,hbig⟩ := hla
  obtain ⟨c,hc,hc',p,hpp,he⟩ := hh
  obtain ⟨k,hk,_,he'⟩ := saturated hi hp hd hpp
    (by rw [← he]; exact dvd_mul_right _ _)
    (by rw [← he]; exact (Nat.mul_le_mul_left q (hc.trans han)).trans_lt hbig)
  have hkc := he'.trans he.symm
  have hkt : V < a k := by
    rw [hkc]
    exact hq.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hk3 : 3 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hj,hsp,hds,hds'⟩ := has_shared j (by omega)
  rw [hkc] at hds'
  have hjt : V < a j := by
    rcases hsp.dvd_mul.mp hds' with hsq | hsc
    · have hge := (a_odd_and_ge_35 hj).2
      have he' := (Nat.prime_dvd_prime_iff_eq hsp hp).mp hsq
      exact (hq.trans_le he'.symm.le).trans_le (Nat.le_of_dvd (by omega) hds)
    exact (hkt.not_ge ((ctrl j hj s hsp hds
      ((Nat.le_of_dvd (by omega) hsc).trans hc)).trans huv)).elim
  have hdm : c.minFac ∣ a (j+1) := by
    rw [hkc]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hv := ctrl (j+1) (by omega) _ (Nat.minFac_prime (by omega)) hdm
    ((Nat.minFac_le (by omega)).trans hc)
  exact ⟨hp,hq,j,hj,hjt,hkt,hv,c,hc,hc',hkc⟩

structure Companions (N W q r : ℕ) : Prop where
  qlarge : N < q
  rlarge : N < r
  prime : q.Prime
  prime' : r.Prime
  odd : Odd q
  odd' : Odd r
  ne : q ≠ r
  joined : ∃ p : ℕ, p.Prime ∧ q*r ∣ p+32 ∧ p+32 ≤ W
  start : Launches N q
  start' : Launches N r
  hook : ∃ x, Shared r x ∧ q ∣ a (x+1) ∧ q ∣ a (x+2) ∧ a (x+1) ≤ W ∧
    a (x+2) ≤ W ∧ ¬ Small N (a (x+1))

lemma before_high_pair (ht : 2 ≤ t) (hat : a t ≤ V) (htj : t < j)
    (ha : V < a j) (hb : V < a (j+1)) (ctrl : Control V W) (hvw : V ≤ W) :
    ∃ i, t ≤ i ∧ i < j ∧ Exit V i ∧ ∀ u, t ≤ u → u ≤ i → a u ≤ W := by
  classical
  let P (x : ℕ) := t ≤ x ∧ V < a (x+1) ∧ V < a (x+2)
  have hex : ∃ x, P x := by
    refine ⟨j-1,by omega,?_,?_⟩
    · simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using ha
    · rw [show j-1+2 = j+1 by omega]
      exact hb
  let i := Nat.find hex
  obtain ⟨hti,h1,h2⟩ : P i := Nat.find_spec hex
  have hij : i < j := by
    by_contra! hle
    exact Nat.find_min hex (show j-1 < i by omega)
      ⟨by omega,by rw [show j-1+1 = j by omega]; exact ha,
        by rw [show j-1+2 = j+1 by omega]; exact hb⟩
  have hprev (u : ℕ) (hu : t < u) (hui : u ≤ i)
      (hu' : V < a (u+1)) : a u ≤ V := by
    by_contra! hv
    exact Nat.find_min hex (show u-1 < i by omega)
      ⟨by omega,by rw [show u-1+1 = u by omega]; exact hv,
        by rw [show u-1+2 = u+1 by omega]; exact hu'⟩
  have hi : a i ≤ V := by
    rcases hti.eq_or_lt with he|hl
    · exact he ▸ hat
    exact hprev i hl le_rfl h1
  refine ⟨i,hti,hij,⟨by omega,hi,h1,h2⟩,?_⟩
  intro u hu hui
  rcases le_or_gt (a u) V with h | h
  · exact h.trans hvw
  have htu : t < u := lt_of_le_of_ne hu (by intro he; subst u; omega)
  obtain ⟨v,rfl⟩ : ∃ v, u = v+1 := ⟨u-1,by omega⟩
  have hv : a v ≤ V := by
    rcases (show t ≤ v by omega).eq_or_lt with he|hl
    · exact he ▸ hat
    exact hprev v hl (by omega) h
  obtain ⟨s,hs,hp,hd,_⟩ := has_shared v (by omega)
  have hg := (a_odd_and_ge_35 hs).2
  exact ctrl v hs s hp hd ((Nat.le_of_dvd (by omega) hd).trans hv)


lemma exit_companion (hnu : N ≤ U) (h1 : Control N U) (h2 : Control U V)
    (h3 : Control V W) (ht : 2 ≤ t) (hat : a t ≤ U) (hti : t ≤ i)
    (hi : Exit V i) (hh : ∀ u, t ≤ u → u ≤ i → a u ≤ W) :
    ∃ q r, Shared q i ∧ Companions N W q r := by
  obtain ⟨q,hs⟩ := has_shared i hi.1
  obtain ⟨hg,hqv,hbig⟩ := exit_product h2 hi hs
  have hnt : ¬ q ∣ a t := by
    have := (a_odd_and_ge_35 ht).2
    intro hd
    exact hg.not_ge ((Nat.le_of_dvd (by omega) hd).trans hat)
  have hti' : t < i := lt_of_le_of_ne hti (by
    intro he; subst i; exact hnt hs.2.2.1)
  obtain ⟨x,htx,hxi,hnx,hall⟩ := final_before (P := fun u => ¬ q ∣ a u) hnt hti'
  have hd : q ∣ a (x+1) := by
    rcases (show x+1 ≤ i from hxi).eq_or_lt with he|hl
    · rw [he]; exact hs.2.2.1
    exact not_not.mp (hall _ (by omega) hl)
  obtain ⟨r,hr⟩ := has_shared x (by omega)
  have hne : q ≠ r := by intro he; exact hnx (he.symm ▸ hr.2.2.1)
  have hdiv := ((Nat.coprime_primes hs.2.1 hr.2.1).mpr hne).mul_dvd_of_dvd_of_dvd
    hd hr.2.2.2
  obtain ⟨ho,ha⟩ := a_odd_and_ge_35 (by omega : 2 ≤ x+1)
  have hrn : N < r := by
    by_contra! hle
    exact hg.not_ge ((Nat.le_of_dvd (by omega) hd).trans (h1 x hr.1 r hr.2.1 hr.2.2.1 hle))
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ x+1)
  have hdx : q ∣ a (x+2) := by
    rcases (show x+1 ≤ i from hxi).eq_or_lt with he'|hl
    · rw [show x+2 = i+1 by omega]; exact hs.2.2.2
    rcases (show x+2 ≤ i from hl).eq_or_lt with he'|hl'
    · rw [he']; exact hs.2.2.1
    exact not_not.mp (hall _ (by omega) hl')
  have hfree : ¬Small N (a (x+1)) := by
    rintro ⟨b,hb,hbn,hbd⟩
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ x+2)).2
    exact hg.not_ge ((Nat.le_of_dvd (by omega) hdx).trans (h1 (x+1) (by omega) b hb hbd hbn))
  refine ⟨q,r,hs,by omega,hrn,hs.2.1,hr.2.1,ho.of_dvd_nat hd,ho.of_dvd_nat hr.2.2.2,hne,
    ⟨p,hp,he ▸ hdiv,he ▸ hh (x+1) (by omega) hxi⟩,
    ⟨i,hs,(Nat.mul_le_mul_left _ hnu).trans_lt hbig⟩,⟨x,hr,?_⟩,x,hr,hd,hdx,hh (x+1) (by omega) hxi,
    h3 (x+1) (by omega) _ hs.2.1 hd hqv,hfree⟩
  rw [mul_comm r]
  exact (Nat.mul_lt_mul_of_pos_right (hnu.trans_lt hg) hr.2.1.pos).trans_le
    (Nat.le_of_dvd (by omega) hdiv)

structure Scale (N U V W : ℕ) : Prop where
  start : 35 ≤ N
  nu : N ≤ U
  uv : U ≤ V
  vw : V ≤ W
  c1 : Control N U
  c2 : Control U V
  c3 : Control V W

lemma choice_before (h : Scale N U V W) (hj : 2 ≤ j)
    (ha : V < a j) (hb : V < a (j+1)) :
    ∃ i q r, Exit V i ∧ Shared q i ∧ Companions N W q r ∧
      i < j ∧ ∀ s, i < s → s ≤ j → U < a s := by
  have hu := h.start.trans h.nu
  have huv := h.uv
  have hj' : 2 < j := by
    by_contra! hle
    have : a j = 35 := by rw [show j = 2 by omega]; rfl
    omega
  obtain ⟨t,ht,htj,hat,hs⟩ := final_before (P := fun x => a x ≤ U) (i := 2) hu hj'
  obtain ⟨i,hti,hij,he,hh⟩ := before_high_pair ht (hat.trans huv) htj ha hb h.c3 h.vw
  obtain ⟨q,r,hq,hr⟩ := exit_companion h.nu h.c1 h.c2 h.c3 ht hat hti he hh
  refine ⟨i,q,r,he,hq,hr,hij,?_⟩
  intro s his hsj
  rcases hsj.eq_or_lt with rfl|hl
  · exact huv.trans_lt ha
  exact lt_of_not_ge (hs s (by omega) hl)


lemma choice_centers (h : Scale N U V W) :
    ∃ f g : Option (Records N U V) → ℕ,
      Function.Injective f ∧ ∀ x, Companions N W (f x) (g x) := by
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  have hj (x : Records N U V) := x.property.2.2
  choose j hj' using hj
  let J : Option (Records N U V) → ℕ := fun x => x.elim (m+1) j
  have hjs (x : Records N U V) : j x < m+1 := by
    have hxu := (hj' x).2.2.2.1
    have huv := h.uv
    by_contra! hle
    exact (hl (j x+2) (by omega)).not_ge (hxu.trans huv)
  have hinj : Function.Injective J := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact ((hjs _).ne he.symm).elim
    · exact ((hjs _).ne he).elim
    rename_i x y
    change j x = j y at he
    obtain ⟨c,_,_,hc⟩ := (hj' x).2.2.2.2
    obtain ⟨d,hd,hd',he'⟩ := (hj' y).2.2.2.2
    apply congrArg some
    apply Subtype.ext
    apply recorded_unique (c := c) (d := d) x.property.1 (by omega)
      (hd.trans_lt (h.nu.trans_lt (h.uv.trans_lt x.property.2.1))) _ y.property.1
    rw [← hc,← he',he]
  have hp (x : Option (Records N U V)) :
      2 ≤ J x ∧ V < a (J x) ∧ V < a (J x+1) := by
    cases x with
    | none => exact ⟨Nat.le_succ_of_le hm.1,hm.2.2⟩
    | some x => exact ⟨(hj' x).1,(hj' x).2.1,(hj' x).2.2.1⟩
  have hret (x y : Option (Records N U V)) (hxy : J x < J y) : a (J x+2) ≤ U := by
    cases x with
    | some x => exact (hj' x).2.2.2.1
    | none =>
      cases y with
      | some y => exact ((hjs y).asymm hxy).elim
      | none => exact (lt_irrefl _ hxy).elim
  have he (x : Option (Records N U V)) :=
    choice_before h (hp x).1 (hp x).2.1 (hp x).2.2
  choose i f g hi using he
  have hsep (x y : Option (Records N U V)) (hxy : J x < J y) : i x ≠ i y := by
    have hlt := (hi x).2.2.2.1
    have hx := hret x y hxy
    have huv := h.uv
    rcases (show J x+1 ≤ J y from hxy).eq_or_lt with he' | hl'
    · have hy := (hp y).2.2
      rw [← he'] at hy
      exact (hy.not_ge (hx.trans huv)).elim
    intro he'
    exact ((hi y).2.2.2.2 (J x+2) (by omega) hl').not_ge hx
  refine ⟨f,g,?_,fun x => (hi x).2.2.1⟩
  intro x y hxy
  have heq := exit_unique (hi x).1 (hi y).1 (hi x).2.1 (hxy.symm ▸ (hi y).2.1)
  rcases lt_trichotomy (J x) (J y) with hl' | he' | hg'
  · exact (hsep x y hl' heq).elim
  · exact hinj he'
  exact (hsep y x hg' heq.symm).elim

