import Gate
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m e d r s t K C N p u v : ℕ}

def TightEntry (m U t i q : ℕ) : Prop :=
  ∃ u, t ≤ u ∧ u ≤ i ∧ ∃ s, s ≤ U ∧ s.Prime ∧ s ≠ q ∧ q^m ≤ s^(m+2) ∧ a u = q*s

lemma GateScale.tight_entry (h : GateScale l m A X U) (ht : 2 ≤ t) (hlo : a t ≤ Z)
    (hz : Z^2 ≤ U) (hc : Control X Z)
    (hx : X < q) (hu : U^m ≤ q^(m+2)) (hti : t ≤ i)
    (he : joint i = q)
    (hp : ∀ j, t ≤ j → j < i → joint j ≤ U ∧
      (X < joint j → a (j+1)^m ≤ joint j^(2*m+2))) :
    TightEntry m U t i q := by
  have hq : q.Prime := he ▸ (joint_spec (ht.trans hti)).2.1
  have hzq : Z < q := by
    have hl := h.power
    have hm := h.width
    by_contra! hbad
    have hle := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hbad 2).trans hz) m).trans hu
    rw [← pow_mul] at hle
    exact (Nat.pow_lt_pow_right hq.one_lt (by omega : m+2 < 2*m)).not_ge hle
  induction i, hti using Nat.le_induction with
  | base =>
    have hs : Shared q t := he ▸ joint_spec ht
    have hg := (a_odd_and_ge_35 ht).2
    exact (hzq.not_ge ((Nat.le_of_dvd (by omega) hs.2.2.1).trans hlo)).elim
  | succ i hi ih =>
    by_cases hne : joint i = q
    · obtain ⟨u,hut,hui,hs⟩ := ih hne (fun j hj hj' => hp j hj (by omega))
      exact ⟨u,hut,by omega,hs⟩
    have hs : Shared q (i+1) := he ▸ joint_spec (by omega : 2 ≤ i+1)
    obtain ⟨hpu,hp'⟩ := hp i hi (by omega)
    have hsi := joint_spec (ht.trans hi)
    have hg := (a_odd_and_ge_35 hs.1).2
    have hbig : X < joint i := by
      by_contra! hbad
      exact hzq.not_ge ((Nat.le_of_dvd (by omega) hs.2.2.1).trans
        (hc _ hsi.1 _ hsi.2.1 hsi.2.2.1 hbad))
    obtain ⟨s,hsu,hs',heq⟩ := h.source hs hx hu
      (Or.inr ⟨joint i,hsi.2.1,hpu,hne,hsi.2.2.2,hp' hbig⟩)
    have hd := hsi.2.2.2
    rw [heq] at hd
    have hd' := (hsi.2.1.dvd_mul.mp hd).resolve_left (fun he =>
      hne ((Nat.prime_dvd_prime_iff_eq hsi.2.1 hq).mp he))
    rcases hs' with rfl|⟨hspr,_⟩
    · exact (hsi.2.1.not_dvd_one hd').elim
    have he' := (Nat.prime_dvd_prime_iff_eq hsi.2.1 hspr).mp hd'
    subst s
    refine ⟨i+1,by omega,le_rfl,joint i,hpu,hsi.2.1,hne,?_,heq⟩
    apply stripped_power hsi.2.1.pos
    rw [mul_comm,← heq]
    exact hp' hbig



def TightMark (m X U t i : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ i ∧ X < joint i ∧ joint i ≤ U ∧
    (a (i+1)^m ≤ joint i^(2*m+2) →
      U < joint (i+1) ∧ a (i+1) = joint i * joint (i+1) ∧ TightEntry m U t i (joint i))

lemma GateScale.tight_before (h : GateScale l m A X U) (sc : Scale X Z V W) (hz : Z^2 ≤ U) (hc : Control U V)
    (hj : 2 ≤ j) (hh : V < a j) :
    ∃ i t, TightMark m X U t i ∧ i < j ∧ ∀ k, t < k → k ≤ j → Z < a k := by
  classical
  have hu := sc.start.trans sc.nu
  have hzu := (Nat.le_self_pow (by decide : 2 ≠ 0) Z).trans hz
  have hj' : 2 < j := by
    rcases hj.eq_or_lt with he|hl
    · subst j; exact (hh.not_ge (hu.trans sc.uv)).elim
    exact hl
  obtain ⟨t,ht,htj,hat,hrest⟩ := final_before (P := fun x => a x ≤ Z) (i := 2) hu hj'
  have claim (u : ℕ) (htu : t ≤ u) (hu' : u ≤ j-1) (hqu : joint u ≤ U)
      (hprev : ∀ v, t ≤ v → v < u → joint v ≤ U ∧
        (X < joint v → a (v+1)^m ≤ joint v^(2*m+2))) :
      ∃ i, TightMark m X U t i ∧ i < j := by
    induction hu' using Nat.decreasingInduction with
    | self =>
      have hs := joint_spec (by omega : 2 ≤ j-1)
      have hb := hc _ hs.1 _ hs.2.1 hs.2.2.1 hqu
      rw [Nat.sub_add_cancel (by omega)] at hb
      exact (hh.not_ge hb).elim
    | of_succ u hul ih =>
      have hs := joint_spec (by omega : 2 ≤ u)
      have hr := joint_spec (by omega : 2 ≤ u+1)
      by_cases hhi : X < joint u ∧ joint u^(2*m+2) < a (u+1)^m
      · exact ⟨u,⟨ht,htu,hhi.1,hqu,fun hle => (hhi.2.not_ge hle).elim⟩,by omega⟩
      have hlo (hx : X < joint u) := le_of_not_gt fun hgt => hhi ⟨hx,hgt⟩
      by_cases hur : U < joint (u+1)
      · have hx : X < joint u := by
          by_contra! hbad
          have hle := sc.c1 _ hs.1 _ hs.2.1 hs.2.2.1 hbad
          have hg := (a_odd_and_ge_35 hr.1).2
          exact hur.not_ge ((Nat.le_of_dvd (by omega) hr.2.2.1).trans (hle.trans hzu))
        obtain ⟨_,hpow,he⟩ := h.up hs hr hqu hur (hlo hx)
        exact ⟨u,⟨ht,htu,hx,hqu,fun _ =>
          ⟨hur,he,h.tight_entry ht hat hz sc.c1 hx hpow htu rfl hprev⟩⟩,by omega⟩
      apply ih (by omega) (by omega)
      intro v htv hv
      rcases (Nat.le_of_lt_succ hv).eq_or_lt with rfl|hlt
      · exact ⟨hqu,hlo⟩
      exact hprev v htv hlt
  have hs := joint_spec ht
  have hg := (a_odd_and_ge_35 ht).2
  obtain ⟨i,hi,hij⟩ := claim t le_rfl (by omega) ((Nat.le_of_dvd (by omega) hs.2.2.1).trans (hat.trans hzu))
    (fun _ _ _ => by omega)
  refine ⟨i,t,hi,hij,?_⟩
  intro k htk hkj
  rcases hkj.eq_or_lt with rfl|hl
  · exact sc.uv.trans_lt hh
  exact lt_of_not_ge (hrest k htk hl)


lemma TightMark.big (h : TightMark m X U t i) : joint i * joint i < a (i+1) := by
  have hs := joint_spec (h.1.trans h.2.1)
  by_contra! hle
  have hlo : a (i+1)^m ≤ joint i^(2*m+2) := by
    have hh := Nat.pow_le_pow_left hle m
    rw [← pow_two,← pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_right hs.2.1.pos (by omega))
  obtain ⟨hr,he,_⟩ := h.2.2.2.2 hlo
  rw [he] at hle
  exact hr.not_ge ((Nat.le_of_mul_le_mul_left hle hs.2.1.pos).trans h.2.2.2.1)

lemma TightMark.distinct (h : TightMark m X U t i) (h' : TightMark m X U u j)
    (hsep : i < u) (hlo : a (i+1)^m ≤ joint i^(2*m+2))
    (hlo' : a (j+1)^m ≤ joint j^(2*m+2)) : joint i ≠ joint j := by
  intro he
  obtain ⟨hr,hy,_⟩ := h.2.2.2.2 hlo
  obtain ⟨_,_,v,huv,_,s,hs,_,_,_,hv⟩ := h'.2.2.2.2 hlo'
  rw [← he] at hv
  have hq := joint_spec (h.1.trans h.2.1)
  have hh := later_ge hq.1 (by omega : i+1 ≤ v) hq.2.1 hq.2.2.1
    (by rw [hv]; exact dvd_mul_right _ _)
  rw [hy,hv] at hh
  exact hr.not_ge ((Nat.le_of_mul_le_mul_left hh hq.2.1.pos).trans hs)


lemma GateScale.tight_positions (h : GateScale l m A X U) (sc : Scale X Z V W) (hz : Z^2 ≤ U) (hc : Control U V) :
    ∃ S : Finset ℕ, Nat.card (Returns Z V) ≤ S.card ∧
      (∀ i ∈ S, ∃ t, TightMark m X U t i) ∧
      Set.InjOn joint (↑(S.filter fun i => ¬joint i^(2*m+2) < a (i+1)^m) : Set ℕ) := by
  classical
  have ex (x : Returns Z V) := h.tight_before sc hz hc x.property.1 x.property.2.1
  choose f g hf using ex
  have hsep (x y : Returns Z V) (hlt : x.val < y.val) : f x < g y := by
    have hx := (hf x).2.1
    have hlow := x.property.2.2.2
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact (hh.not_ge (hlow.trans sc.uv)).elim
    by_contra! hbad
    exact ((hf y).2.2 (x.val+2) (by omega) ht).not_ge hlow
  have hinj : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hlt|heq|hlt
    · exact ((hsep x y hlt).not_ge ((hf y).1.2.1.trans he.ge)).elim
    · exact Subtype.ext heq
    exact ((hsep y x hlt).not_ge ((hf x).1.2.1.trans he.le)).elim
  let _ := Fintype.ofFinite (Returns Z V)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Nat.card_eq_fintype_card]
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨g x,(hf x).1⟩
  intro i hi j hj he
  obtain ⟨hix,hlo⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjy,hlo'⟩ := Finset.mem_filter.mp hj
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hix
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hjy
  rcases lt_trichotomy x.val y.val with hlt|heq|hlt
  · exact ((hf x).1.distinct (hf y).1 (hsep x y hlt)
      (le_of_not_gt hlo) (le_of_not_gt hlo') he).elim
  · exact congrArg f (Subtype.ext heq)
  exact ((hf y).1.distinct (hf x).1 (hsep y x hlt)
    (le_of_not_gt hlo') (le_of_not_gt hlo) he.symm).elim


def TightPair (l m A U q : ℕ) : Prop :=
  A^(l^3) < q ∧ q ≤ U ∧ q.Prime ∧
    ∃ s r : ℕ, 1 ≤ s ∧ s ≤ U ∧ U < r ∧ r^m ≤ q^(m+2) ∧ (q*s-32).Prime ∧ (q*r-32).Prime ∧
      ClearTo A q (q*r) ∧ r.Prime ∧ s.Prime ∧ s ≠ q ∧ q^m ≤ s^(m+2)

def ManyTight (l m : ℕ) : Prop :=
  ∀ D C d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ U ≤ A^(l^6),
    ∃ S : Finset ℕ, C*(Nat.log 2 A)^d < S.card ∧ ∀ q ∈ S, TightPair l m A U q

lemma TightMark.pair (h : TightMark m X U t i) (hw : A^(l^3) < joint i)
    (hlo : a (i+1)^m ≤ joint i^(2*m+2)) (hcl : ClearTo A (joint i) (a (i+1))) :
    TightPair l m A U (joint i) := by
  have hi := h.1.trans h.2.1
  have hp := (joint_spec hi).2.1
  obtain ⟨hr,he,u,htu,_,s,hs,hs',hne,hpow,hu⟩ := h.2.2.2.2 hlo
  have hsp : 1 ≤ s := hs'.pos
  refine ⟨hw,h.2.2.2.1,hp,s,joint (i+1),hsp,hs,hr,
    stripped_power hp.pos (by rwa [← he]),?_,?_,he ▸ hcl,
    (joint_spec (by omega : 2 ≤ i+1)).2.1,hs',hne,hpow⟩
  · rw [← hu]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by have := h.1; omega))
  rw [← he]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))

def RichTight (l m : ℕ) : Prop :=
  ∀ D b k d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^6) ∧ q.Prime ∧
    ∃ Y, q^(2*m+2) < Y^m ∧ Y ≤ q^l ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k ∧ (Nat.log 2 q)^d < (allSet q Y).card

structure TightBudget (l m B K C d : ℕ) : Prop where
  power : 2 ≤ l
  testing : l ≤ m
  wide : 16*l ≤ m
  big : 35 ≤ B
  ctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)
  tall : ∀ n ≥ B, Control (n^(2*l)) ((n^l)^l)
  free : ∀ A ≥ B, ∀ U ≤ A^(l^6), ∀ S : Finset ℕ, (∀ q ∈ S, TightPair l m A U q) → S.card ≤ C*(Nat.log 2 A)^d
  count : ∀ A ≥ B, ∀ i ≥ 2, ∀ q : ℕ, q.Prime → q ∣ a i → A^(l^3) < q → q ≤ A^(l^6) →
    q^(2*m+2) < a (i+1)^m → (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card

lemma TightBudget.toll (h : TightBudget l m B K C d) (ha : B ≤ A) (hu : U ≤ A^(l^6)) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧
      (Spoiled (A^l) ((A^l)^l) l q ∨ TightPair l m A U q)) :
    S.card ≤ l * retCount l A + C*(Nat.log 2 A)^d := by
  classical
  let P := Spoiled (A^l) ((A^l)^l) l
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) S (fun q hq => (hs q hq).1)
  have hf := h.free A ha U hu (S.filter fun q => ¬ P q) (by
    intro q hq
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
    exact (hs q hm).2.resolve_left hn)
  exact (Finset.card_filter_add_card_filter_not (s := S) P).symm.le.trans (Nat.add_le_add ht hf)

lemma TightBudget.low (h : TightBudget l m B K C d) (ha : B ≤ A)
    {t : ℕ} (hj : TightMark m X (X^(2*l)) t i)
    (hb : A^(l^3) < joint i ∧ joint i ≤ A^(l^6) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1))
    (hlow : ¬ joint i^(2*m+2) < a (i+1)^m) :
    Spoiled (A^l) ((A^l)^l) l (joint i) ∨ TightPair l m A (X^(2*l)) (joint i) := by
  classical
  obtain ⟨hw,hq,hs,hbig⟩ := hb
  by_cases hc : ClearTo A (joint i) (a (i+1))
  · exact Or.inr (hj.pair hw (le_of_not_gt hlow) hc)
  have hpos := Nat.pos_of_ne_zero (mt smallSet_empty_iff.mp hc)
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hpos
  have sc := power_scale (h.big.trans ha) (fun n hn => h.ctrl n (ha.trans hn))
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
  obtain ⟨⟨j,hj⟩,_,hdiv,hu⟩ := blemish_small sc hw hs
    ((h.ctrl _ (ha.trans haq.le)).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl) hm
  exact Or.inl ⟨j,by rw [hj]; exact hdiv,by rw [hj]; exact hu⟩


lemma TightBudget.return_bound (h : TightBudget l m B K C d) (ha : B ≤ A)
    (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    retCount l X ≤ (K+2)*l*retCount l A + C*(Nat.log 2 A)^d := by
  classical
  have hl := h.power
  have hA := h.big.trans ha
  have hax := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans hx
  have hbx := ha.trans hax
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have sx := power_scale (hA.trans hax) (fun n hn => h.ctrl n (hbx.trans hn))
  have hbase : A^(2*l) ≤ X := (Nat.pow_le_pow_right (by omega : 0 < A)
    (show 2*l ≤ l^3 by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) l)))).trans hx
  have hw := h.wide
  have gate : GateScale (2*l) m A X (X^(2*l)) := by
    refine ⟨by omega,by omega,hbase,hax,rfl,?_⟩
    intro n hn
    obtain ⟨ha',hc'⟩ := h.ctrl n (ha.trans hn)
    have hle := Nat.pow_le_pow_right (by omega : 0 < n) (by omega : l ≤ 2*l)
    exact ⟨ha'.trans hle,fun i hi q hp hd hq => (hc' i hi q hp hd hq).trans hle⟩
  have hz : (X^l)^2 ≤ X^(2*l) := by rw [← pow_mul,Nat.mul_comm l 2]
  obtain ⟨S,hs,hS,hinj⟩ := gate.tight_positions sx hz (h.tall X hbx)
  have hx'' : X^(2*l) ≤ A^(l^6) := by
    have hle := Nat.pow_le_pow_left hx' (2*l)
    rw [← pow_mul] at hle
    apply hle.trans
    apply Nat.pow_le_pow_right (by omega)
    rw [show l^6=l^4*l^2 by ring]
    exact Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ hl)
  by_contra! hlt
  have hband (i : ℕ) (hi : i ∈ S) :
      A^(l^3) < joint i ∧ joint i ≤ A^(l^6) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1) := by
    obtain ⟨t,ht⟩ := hS i hi
    exact ⟨hx.trans_lt ht.2.2.1,ht.2.2.2.1.trans hx'',joint_spec (ht.1.trans ht.2.1),
      by rw [pow_two]; exact ht.big⟩
  let High (i : ℕ) := joint i^(2*m+2) < a (i+1)^m
  let T := S.filter fun i => ¬ High i
  change Set.InjOn joint (↑T : Set ℕ) at hinj
  have hh (q : ℕ) (hq : q ∈ T.image joint) :
      Nat.Prime q ∧ (Spoiled (A^l) ((A^l)^l) l q ∨ TightPair l m A (X^(2*l)) q) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hh := hband i (Finset.mem_filter.mp hi).1
    obtain ⟨t,ht⟩ := hS i (Finset.mem_filter.mp hi).1
    exact ⟨hh.2.2.1.2.1,h.low ha ht hh (Finset.mem_filter.mp hi).2⟩
  have ht := h.toll ha hx'' _ hh
  rw [Finset.card_image_of_injOn hinj] at ht
  have hsum := Finset.card_filter_add_card_filter_not (s := S) High
  change (S.filter High).card + T.card = S.card at hsum
  have hbig : (K+1)*l*retCount l A < (S.filter High).card := by
    have hlt' := hlt.trans_le hs
    rw [show K+2=K+1+1 by omega,add_mul,one_mul,add_mul] at hlt'
    omega
  obtain ⟨i,hi,hsur⟩ := concentrated_on sc (fun n hn => h.ctrl n (ha.trans hn)) _
    hbig (e := l^6) (fun i hi => hband i (Finset.mem_filter.mp hi).1)
  obtain ⟨his,hhi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hw,hq,hsh,hbig⟩ := hband i his
  exact hsur.not_ge ((Finset.card_le_card (clean_subset_all _ _ _)).trans
    (h.count _ ha _ hsh.1 _ hsh.2.1 hsh.2.2.1 hw hq hhi))


lemma TightBudget.log_returns (h : TightBudget l m B K C d) :
    ∃ M e : ℕ, ∀ X ≥ 2, retCount l X ≤ M * (Nat.log 2 X)^e := by
  let N := B^(l^3)
  let M := C + ∑ i ∈ Finset.range N, retCount l i
  let e := (K+2)*l + 1 + d
  have he : (K+2)*l+1 ≤ 2^e := (Nat.le_add_right _ d).trans Nat.lt_two_pow_self.le
  refine ⟨M,e,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hx
    rcases lt_or_ge X N with hlt|hge
    · have hsum : retCount l X ≤ M := (Finset.single_le_sum (f := retCount l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)).trans (Nat.le_add_left _ _)
      exact hsum.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.log_pos (by decide) hx) _))
    obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3) hge
    have hA := h.big.trans ha
    have hl := h.power
    have hsq := (Nat.pow_le_pow_right (by omega : 0 < A)
      (hl.trans (Nat.le_self_pow (by decide : 3 ≠ 0) l))).trans hw
    have hc := h.return_bound ha hw hup
    have hex : C*(Nat.log 2 A)^d ≤ M*(Nat.log 2 A)^e :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right
        (Nat.log_pos (by decide) (by omega : 2 ≤ A)) (Nat.le_add_left _ _))
    calc
      retCount l X ≤ (K+2)*l*retCount l A + C*(Nat.log 2 A)^d := hc
      _ ≤ ((K+2)*l+1)*(M*(Nat.log 2 A)^e) := by
        rw [add_mul _ 1,one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih A hax (by omega))) hex
      _ ≤ 2^e * (M*(Nat.log 2 A)^e) := Nat.mul_le_mul_right _ he
      _ = M*(2*Nat.log 2 A)^e := by rw [mul_pow]; ring
      _ ≤ M*(Nat.log 2 X)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (log_double (by omega) hsq) _)


lemma TightBudget.log_progressions (h : TightBudget l m B K C d) :
    ∃ C d D : ℕ, ∀ q > D, ∀ i, 2 ≤ i → q.Prime → q ∣ a i → q^(2*m+2) < a (i+1)^m →
      (allSet q (a (i+1))).card ≤ C * (Nat.log 2 q)^d := by
  obtain ⟨C,d,hC⟩ := h.log_returns
  refine ⟨K*C,d,B^(l^3),?_⟩
  intro q hq i hi hp hd hhi
  obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3)
    (by omega : B^(l^3) ≤ q-1)
  have hl := h.power
  have hA := h.big.trans ha
  have hpos := hp.pos
  have hupper : q ≤ A^(l^6) := by
    have hgt := Nat.pow_lt_pow_right (by omega : 1 < A)
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by omega : 3+1 < 6))
    omega
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have hsmall := small_bound_at sc (by omega : A^(l^3) < q) hi hp hd
  have hlogs := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (by omega : A ≠ 0)).trans (by omega : A ≤ q))
  rw [mul_assoc]
  exact (h.count _ ha i hi _ hp hd (by omega) hupper hhi).trans (Nat.mul_le_mul_left _
    (hsmall.trans ((hC A (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogs _)))))



lemma TightBudget.late (h : TightBudget l m B K C d) (hn : ¬Perm) (ht : ¬ ThinHigh m) :
    ∃ N ≥ 2, LateBound m N := by
  obtain ⟨M,r,D,hD⟩ := h.log_progressions
  unfold ThinHigh at ht
  push Not at ht
  obtain ⟨E,b,hE⟩ := ht M r
  obtain ⟨L,hL⟩ := small_factor_bound hn b
  obtain ⟨N,hN,hf⟩ := tail hn (max D (max B (max E L)))
  refine ⟨N,hN,?_⟩
  intro i hi q hp hd
  have hq := (hf i hi).trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
  have hi' := hN.trans hi
  by_contra! hhi
  have hy := (h.ctrl _ (by omega : B ≤ q)).2 i hi' q hp hd le_rfl
  have hy' := hy.trans (Nat.pow_le_pow_right hp.pos h.testing)
  have hgt := hE q (by omega) hp _ hhi hy' (sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)))
    (clear_departure hL hi' hp hd (by omega))
  exact hgt.not_ge (hD q (by omega) i hi' hp hd hhi)


lemma make_tight_budget (hn : ¬Perm) (hl : 2 ≤ l) (hm : 16*l ≤ m)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (htall : ∀ n ≥ B, Control (n^(2*l)) ((n^l)^l))
    (ht : ¬ThinHigh m) (hd : ¬RichTight l m) (he : ¬ManyTight l m) :
    ∃ T K C d, TightBudget l m T K C d := by
  unfold ThinHigh at ht
  unfold RichTight at hd
  unfold ManyTight at he
  push Not at ht hd he
  obtain ⟨D,b,K,r,hr⟩ := hd
  obtain ⟨E,c,hs⟩ := ht 1 r
  obtain ⟨F,C,d,hf⟩ := he
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨P,hP⟩ := small_factor_bound hn c
  let T := max 35 (max B (max F (max D (max E (max M P)))))
  have ht35 : 35 ≤ T := le_max_left _ _
  have hc' (n : ℕ) (h : T ≤ n) := hc n (by unfold T at h; omega)
  refine ⟨T,K,C,d,hl,by omega,hm,ht35,hc',fun n hn => htall n (by unfold T at hn; omega),?_,?_⟩
  · intro A ha U hu S hs'
    unfold T at ha
    by_contra! hgt
    obtain ⟨q,hq,hno⟩ := hf A (by omega) (by omega) U hu S hgt
    exact hno (hs' q hq)
  intro A ha i hi q hp hdiv hw hq hhi
  have hqa := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hw
  have hle := (hc' q (ha.trans hqa.le)).2 i hi q hp hdiv le_rfl
  have hp' := sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  unfold T at ha
  have hgt := hs q (by omega) hp _ hhi (hle.trans (Nat.pow_le_pow_right hp.pos (by omega))) hp' (clear_departure hP hi hp hdiv (by omega))
  rw [one_mul] at hgt
  by_contra! hrat
  exact hgt.not_ge (hr A (by omega) (by omega) q hw hq hp _ hhi hle hp'
    (clear_departure hM hi hp hdiv (by omega)) hrat)



theorem tight_alternative (hn : ¬Perm) :
    ∃ l ≥ 2, ∀ m ≥ 16*l, ManyTight l m ∨ RichTight l m ∨ ThinHigh m ∨ ∃ N ≥ 2, LateBound m N := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow hn
  let l := 2*L
  have hl : 2 ≤ l := by unfold l; omega
  refine ⟨l,hl,?_⟩
  intro m hm
  by_cases he : ManyTight l m
  · exact Or.inl he
  by_cases hd : RichTight l m
  · exact Or.inr (Or.inl hd)
  by_cases ht : ThinHigh m
  · exact Or.inr (Or.inr (Or.inl ht))
  have hc (n : ℕ) (h : max 35 B ≤ n) : n ≤ n^l ∧ Control n (n^l) := by
    obtain ⟨h1,h2⟩ := hB n (by omega)
    have hle : n^L ≤ n^l := Nat.pow_le_pow_right (by omega) (by unfold l; omega)
    exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩
  have htall (n : ℕ) (h : max 35 B ≤ n) : Control (n^(2*l)) ((n^l)^l) := by
    have hle := Nat.le_self_pow (by omega : 2*l ≠ 0) n
    have heq : (n^l)^l = (n^(2*l))^L := by rw [← pow_mul,← pow_mul]; unfold l; ring
    rw [heq]
    exact (hB _ (by omega : B ≤ n^(2*l))).2
  obtain ⟨_,_,_,_,hb⟩ := make_tight_budget hn hl hm hc htall ht hd he
  exact Or.inr (Or.inr (Or.inr (hb.late hn ht)))

#print axioms tight_alternative



lemma lower_ratio_power {n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (hp : q.Prime)
    (hr : r^m ≤ q^(m+2)) : r^n ≤ q^(n+2) := by
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : m ≠ 0)).not_ge
  calc
    (r^n)^m = (r^m)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm n]
    _ ≤ (q^(m+2))^n := Nat.pow_le_pow_left hr _
    _ ≤ (q^(n+2))^m := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by nlinarith)

lemma ManyTight.lower {n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (h : ManyTight l m) : ManyTight l n := by
  intro D C d
  obtain ⟨A,ha,hA,U,hu,S,hs,hq⟩ := h D C d
  refine ⟨A,ha,hA,U,hu,S,hs,?_⟩
  intro q hqs
  obtain ⟨hx,hqu,hp,s,r,hs',hsu,hur,hr,h1,h2,hc,hpr,hps,hne,hlo⟩ := hq q hqs
  exact ⟨hx,hqu,hp,s,r,hs',hsu,hur,lower_ratio_power hn hm hp hr,h1,h2,hc,hpr,hps,hne,
    lower_ratio_power hn hm hps hlo⟩

theorem tight_alternatives (hn : ¬Perm) :
    ∃ l ≥ 2, (∃ m ≥ 16*l, ThinHigh m ∨ RichTight l m) ∨
      (∀ m ≥ 16*l, ManyTight l m) ∨ (∀ k n : ℕ, NearPure k n ∧ NearAbove k n) := by
  obtain ⟨l,hl,ha⟩ := tight_alternative hn
  refine ⟨l,hl,?_⟩
  by_cases hh : ∃ m ≥ 16*l, ThinHigh m ∨ RichTight l m
  · exact Or.inl hh
  by_cases hp : ∀ m ≥ 16*l, ManyTight l m
  · exact Or.inr (Or.inl hp)
  right
  right
  push Not at hp
  obtain ⟨u,hu,hfail⟩ := hp
  intro k n
  let d := 3 + (2^(n+5)-1)*4 + (2^(n+5)-1)*k
  have hd : 3 ≤ d := by unfold d; omega
  let m := max u (2*d)
  have hm : u ≤ m := le_max_left _ _
  have hm' : 2*d ≤ m := le_max_right _ _
  have ht : ∃ N ≥ 2, LateBound m N := by
    rcases ha m (by omega) with h|h|h|h
    · exact (hfail (h.lower (by omega) hm)).elim
    · exact (hh ⟨m,by omega,Or.inr h⟩).elim
    · exact (hh ⟨m,by omega,Or.inl h⟩).elim
    exact h
  obtain ⟨N,hN,ht⟩ := ht
  obtain ⟨H,C,w,hw⟩ := ht.ramp hn hd hm'
  have hc : (2^(n+5)-1)*4 ≤ d := by unfold d; omega
  have hk : (2^(n+5)-1)*k ≤ d := by unfold d; omega
  constructor
  · intro D
    obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_pure (by omega) hw hc D
    exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hw (by omega) (by omega) hk,S,hs,hq⟩
  intro D
  obtain ⟨A,ha,hA,S,hs,hq⟩ := w.local_above (by omega) hw hc D
  exact ⟨A,ha,hA,H^[n+5] A,narrow_iter hw (by omega) (by omega) hk,S,hs,hq⟩

#print axioms tight_alternatives

