import RampTail
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t K C N : ℕ}

lemma high_transfer (hl : 2 ≤ l) (hm : l ≤ m) (hp : q.Prime)
    (hu : Y^m ≤ q^(2*m+2)) : Y^l ≤ q^(2*l+2) := by
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : m ≠ 0)).not_ge
  calc
    (Y^l)^m = (Y^m)^l := by rw [← pow_mul,← pow_mul,Nat.mul_comm l]
    _ ≤ (q^(2*m+2))^l := Nat.pow_le_pow_left hu _
    _ ≤ (q^(2*l+2))^m := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by nlinarith)

lemma JointPos.high_source {Z : ℕ} (haz : A ≤ Z)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hj : JointPos Z l j) (hlt : joint j * Z^l < a j) :
    (joint j)^(2*l+2) < a (j+1)^l := by
  obtain ⟨h',_⟩ := hj
  have hp := (joint_spec h'.1).2.1
  have hhigh : (joint j)^2 < a (j+1) := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ h'.2.1).trans_lt h'.2.2.1
  have hd := (joint_spec h'.1).2.2.1
  rcases h'.2.2.2 with hlow|⟨r,hr,hrz,v,hv,hrv⟩
  · exact (hlt.not_ge (hlow.trans (Nat.le_mul_of_pos_left _ hp.pos))).elim
  rw [hrv] at hlt hd
  have hne : joint j ≠ r := by
    intro he'
    rw [he'] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_left _ hv)
  have hdiv := (hp.dvd_mul.mp hd).resolve_left (fun hh => hne
    ((Nat.prime_dvd_prime_iff_eq hp hr).mp hh))
  obtain ⟨u,rfl⟩ := hdiv
  have hu : u ≠ 1 := by
    rintro rfl
    rw [mul_one,mul_comm r] at hlt
    exact hlt.not_ge (Nat.mul_le_mul_left _ hrz)
  have hge := (a_odd_and_ge_35 h'.1).2
  have hpos : 0 < u := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero,mul_zero] at hrv; omega)
  have hu' : u.minFac ∣ a j := by
    rw [hrv]
    exact ((Nat.minFac_dvd _).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  have hzu : Z < u.minFac := by
    by_contra! hle
    exact h'.2.2.1.not_ge (((hc Z haz).2 _ h'.1 _ (Nat.minFac_prime hu) hu' hle).trans
      (Nat.le_mul_of_pos_left _ hp.pos))
  have hlu := (hc u (haz.trans (hzu.le.trans (Nat.minFac_le hpos)))).2
    _ h'.1 _ (Nat.minFac_prime hu) hu' (Nat.minFac_le hpos)
  have hle := Nat.mul_le_mul_left (joint j) hv
  rw [← mul_assoc] at hle
  calc
    (joint j)^(2*l+2) = ((joint j)^2)^l * (joint j)^2 := by rw [pow_add,pow_mul]
    _ < ((joint j)^2)^l * u^l :=
      Nat.mul_lt_mul_of_pos_left (hhigh.trans_le hlu) (by have := hp.pos; positivity)
    _ = (joint j * joint j * u)^l := by rw [← mul_pow,pow_two]
    _ ≤ a (j+1)^l := Nat.pow_le_pow_left (hle.trans h'.2.2.1.le) _



def PairAt (l m A U q : ℕ) : Prop :=
  A^(l^3) < q ∧ q ≤ U ∧ q.Prime ∧
    ∃ s r, 1 ≤ s ∧ s ≤ U ∧ U < r ∧ r^m ≤ q^(m+2) ∧ (q*s-32).Prime ∧ (q*r-32).Prime ∧
      ClearTo A q (q*r) ∧ ∀ t : ℕ, t.Prime → t ∣ s → q*r ≤ t^l

def ManyPairs (l m : ℕ) : Prop :=
  ∀ D C d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ U ≤ A^(l^5),
    ∃ S : Finset ℕ, C*(Nat.log 2 A)^d < S.card ∧ ∀ q ∈ S, PairAt l m A U q


lemma JointPos.pair (hl : 2 ≤ l) (hm : l ≤ m) (ha : A ≤ X)
    (hc : ∀ n ≥ A, n ≤ n^l ∧ Control n (n^l))
    (hj : JointPos X l i) (hw : A^(l^3) < joint i)
    (hlo : a (i+1)^m ≤ joint i^(2*m+2)) (hcl : ClearTo A (joint i) (a (i+1))) :
    PairAt l m A (X^l) (joint i) := by
  have hi := hj.1.1
  have hs := joint_spec hi
  have hp := hs.2.1
  have hlt := hj.1.2.2.1
  have hle : a i ≤ joint i * X^l :=
    le_of_not_gt fun hgt => (hj.high_source ha hc hgt).not_ge (high_transfer hl hm hp hlo)
  obtain ⟨s,he⟩ := hs.2.2.1
  obtain ⟨r,hr⟩ := hs.2.2.2
  have hh := (a_odd_and_ge_35 hi).2
  have hsp : 1 ≤ s := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
  have hsr := Nat.le_of_mul_le_mul_left (he.ge.trans hle) hp.pos
  have hxr := Nat.lt_of_mul_lt_mul_left (hlt.trans_eq hr)
  have hpow : r^m ≤ joint i^(m+2) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos m)
    rw [← mul_pow,← pow_add,← hr,show m+(m+2) = 2*m+2 by omega]
    exact hlo
  refine ⟨hw,hj.1.2.1,hp,s,r,hsp,hsr,hxr,hpow,?_,?_,hr ▸ hcl,?_⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega))
  · rw [← hr]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  intro t ht hd
  have hdiv : t ∣ a i := by rw [he]; exact hd.trans (dvd_mul_left _ _)
  have hxt : X < t := by
    by_contra! hbad
    exact hlt.not_ge (((hc X ha).2 _ hi _ ht hdiv hbad).trans (Nat.le_mul_of_pos_left _ hp.pos))
  rw [← hr]
  exact (hc _ (ha.trans hxt.le)).2 _ hi _ ht hdiv le_rfl



structure PairBudget (l m B K C d : ℕ) : Prop where
  power : 2 ≤ l
  testing : l ≤ m
  big : 35 ≤ B
  ctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)
  free : ∀ A ≥ B, ∀ U ≤ A^(l^5), ∀ S : Finset ℕ, (∀ q ∈ S, PairAt l m A U q) → S.card ≤ C*(Nat.log 2 A)^d
  count : ∀ A ≥ B, ∀ i ≥ 2, ∀ q : ℕ, q.Prime → q ∣ a i → A^(l^3) < q → q ≤ A^(l^5) →
    q^(2*m+2) < a (i+1)^m → (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card

lemma PairBudget.toll (h : PairBudget l m B K C d) (ha : B ≤ A) (hu : U ≤ A^(l^5)) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧
      (Spoiled (A^l) ((A^l)^l) l q ∨ PairAt l m A U q)) :
    S.card ≤ l * retCount l A + C*(Nat.log 2 A)^d := by
  classical
  let P := Spoiled (A^l) ((A^l)^l) l
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) S (fun q hq => (hs q hq).1)
  have hf := h.free A ha U hu (S.filter fun q => ¬ P q) (by
    intro q hq
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
    exact (hs q hm).2.resolve_left hn)
  exact (Finset.card_filter_add_card_filter_not (s := S) P).symm.le.trans (Nat.add_le_add ht hf)

lemma PairBudget.low (h : PairBudget l m B K C d) (ha : B ≤ A)
    (hax : A ≤ X) (hj : JointPos X l i)
    (hb : A^(l^3) < joint i ∧ joint i ≤ A^(l^5) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1))
    (hlow : ¬ joint i^(2*m+2) < a (i+1)^m) :
    Spoiled (A^l) ((A^l)^l) l (joint i) ∨ PairAt l m A (X^l) (joint i) := by
  classical
  obtain ⟨hw,hq,hs,hbig⟩ := hb
  by_cases hc : ClearTo A (joint i) (a (i+1))
  · exact Or.inr (hj.pair h.power h.testing hax (fun n hn => h.ctrl n (ha.trans hn))
      hw (le_of_not_gt hlow) hc)
  have hpos := Nat.pos_of_ne_zero (mt smallSet_empty_iff.mp hc)
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hpos
  have sc := power_scale (h.big.trans ha) (fun n hn => h.ctrl n (ha.trans hn))
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
  obtain ⟨⟨j,hj⟩,_,hdiv,hu⟩ := blemish_small sc hw hs
    ((h.ctrl _ (ha.trans haq.le)).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl) hm
  exact Or.inl ⟨j,by rw [hj]; exact hdiv,by rw [hj]; exact hu⟩


lemma PairBudget.return_bound (h : PairBudget l m B K C d) (ha : B ≤ A)
    (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    retCount l X + 1 ≤ (K+2)*l*retCount l A + C*(Nat.log 2 A)^d := by
  classical
  have hl := h.power
  have hA := h.big.trans ha
  have hax := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans hx
  have hbx := ha.trans hax
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have sx := power_scale (hA.trans hax) (fun n hn => h.ctrl n (hbx.trans hn))
  obtain ⟨S,hs,hS⟩ := count_joint_positions sx
  have hx'' : X^l ≤ A^(l^5) := by
    have hle := Nat.pow_le_pow_left hx' l
    rw [← pow_mul,← pow_succ] at hle
    exact hle.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  by_contra! hlt
  have hband (i : ℕ) (hi : i ∈ S) :
      A^(l^3) < joint i ∧ joint i ≤ A^(l^5) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1) := by
    obtain ⟨hq,hq'⟩ := joint_gate sx.c1 (hS _ hi)
    exact ⟨hx.trans_lt hq,hq'.trans hx'',joint_spec (hS _ hi).1,
      by rw [pow_two]; exact (Nat.mul_le_mul_left _ hq').trans_lt (hS _ hi).2.2.1⟩
  let High (i : ℕ) := joint i^(2*m+2) < a (i+1)^m
  let T := S.filter fun i => ¬ High i
  have uniq (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j) (he : joint i = joint j) :
      False := by
    have hp (u : ℕ) (hu : u ∈ T) : JointPos X l u :=
      ⟨hS u (Finset.mem_filter.mp hu).1,(joint_gate sx.c1 (hS u (Finset.mem_filter.mp hu).1)).1⟩
    apply (JointPos.high_repeat hbx h.ctrl (hp i hi) (hp j hj) hij he).not_ge
    exact high_transfer hl h.testing (joint_spec (hp j hj).1.1).2.1
      (le_of_not_gt (Finset.mem_filter.mp hj).2)
  have hinj : Set.InjOn joint (↑T : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt|heq|hlt
    · exact (uniq i j hi hj hlt he).elim
    · exact heq
    exact (uniq j i hj hi hlt he.symm).elim
  have hh (q : ℕ) (hq : q ∈ T.image joint) :
      Nat.Prime q ∧ (Spoiled (A^l) ((A^l)^l) l q ∨ PairAt l m A (X^l) q) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hh := hband i (Finset.mem_filter.mp hi).1
    exact ⟨hh.2.2.1.2.1,h.low ha hax ⟨hS i (Finset.mem_filter.mp hi).1,
      (joint_gate sx.c1 (hS i (Finset.mem_filter.mp hi).1)).1⟩ hh (Finset.mem_filter.mp hi).2⟩
  have ht := h.toll ha hx'' _ hh
  rw [Finset.card_image_of_injOn hinj] at ht
  have hsum := Finset.card_filter_add_card_filter_not (s := S) High
  change (S.filter High).card + T.card = S.card at hsum
  have hbig : (K+1)*l*retCount l A < (S.filter High).card := by
    have hlt' := hlt.trans_le hs
    rw [show K+2=K+1+1 by omega,add_mul,one_mul,add_mul] at hlt'
    omega
  obtain ⟨i,hi,hsur⟩ := concentrated_on sc (fun n hn => h.ctrl n (ha.trans hn)) _
    hbig (e := l^5) (fun i hi => hband i (Finset.mem_filter.mp hi).1)
  obtain ⟨his,hhi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hw,hq,hsh,hbig⟩ := hband i his
  exact hsur.not_ge ((Finset.card_le_card (clean_subset_all _ _ _)).trans
    (h.count _ ha _ hsh.1 _ hsh.2.1 hsh.2.2.1 hw hq hhi))


lemma PairBudget.log_returns (h : PairBudget l m B K C d) :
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
      retCount l X ≤ (K+2)*l*retCount l A + C*(Nat.log 2 A)^d := (Nat.le_succ _).trans hc
      _ ≤ ((K+2)*l+1)*(M*(Nat.log 2 A)^e) := by
        rw [add_mul _ 1,one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih A hax (by omega))) hex
      _ ≤ 2^e * (M*(Nat.log 2 A)^e) := Nat.mul_le_mul_right _ he
      _ = M*(2*Nat.log 2 A)^e := by rw [mul_pow]; ring
      _ ≤ M*(Nat.log 2 X)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (log_double (by omega) hsq) _)


lemma PairBudget.log_progressions (h : PairBudget l m B K C d) :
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
  have hupper : q ≤ A^(l^5) := by
    have hgt := Nat.pow_lt_pow_right (by omega : 1 < A)
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by omega : 3+1 < 5))
    omega
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have hsmall := small_bound_at sc (by omega : A^(l^3) < q) hi hp hd
  have hlogs := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (by omega : A ≠ 0)).trans (by omega : A ≤ q))
  rw [mul_assoc]
  exact (h.count _ ha i hi _ hp hd (by omega) hupper hhi).trans (Nat.mul_le_mul_left _
    (hsmall.trans ((hC A (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogs _)))))



def RichHigh (l m : ℕ) : Prop :=
  ∀ D b k d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^5) ∧ q.Prime ∧
    ∃ Y, q^(2*m+2) < Y^m ∧ Y ≤ q^l ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k ∧ (Nat.log 2 q)^d < (allSet q Y).card

lemma PairBudget.late (h : PairBudget l m B K C d) (hn : ¬Perm) (ht : ¬ ThinHigh m) :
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


lemma make_pair_budget (hn : ¬Perm) (hl : 2 ≤ l) (hm : l ≤ m)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (ht : ¬ThinHigh m) (hd : ¬RichHigh l m) (he : ¬ManyPairs l m) :
    ∃ T K C d, PairBudget l m T K C d := by
  unfold ThinHigh at ht
  unfold RichHigh at hd
  unfold ManyPairs at he
  push Not at ht hd he
  obtain ⟨D,b,K,r,hr⟩ := hd
  obtain ⟨E,c,hs⟩ := ht 1 r
  obtain ⟨F,C,d,hf⟩ := he
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨P,hP⟩ := small_factor_bound hn c
  let T := max 35 (max B (max F (max D (max E (max M P)))))
  have ht35 : 35 ≤ T := le_max_left _ _
  have hc' (n : ℕ) (h : T ≤ n) := hc n (by unfold T at h; omega)
  refine ⟨T,K,C,d,hl,hm,ht35,hc',?_,?_⟩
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
  have hgt := hs q (by omega) hp _ hhi (hle.trans (Nat.pow_le_pow_right hp.pos hm)) hp' (clear_departure hP hi hp hdiv (by omega))
  rw [one_mul] at hgt
  by_contra! hrat
  exact hgt.not_ge (hr A (by omega) (by omega) q hw hq hp _ hhi hle hp'
    (clear_departure hM hi hp hdiv (by omega)) hrat)



theorem pair_alternative (hn : ¬Perm) :
    ∃ l ≥ 2, ∀ m ≥ l, ManyPairs l m ∨ RichHigh l m ∨ ThinHigh m ∨ ∃ N ≥ 2, LateBound m N := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow hn
  let l := L+1
  have hl : 2 ≤ l := by unfold l; omega
  refine ⟨l,hl,?_⟩
  intro m hm
  by_cases he : ManyPairs l m
  · exact Or.inl he
  by_cases hd : RichHigh l m
  · exact Or.inr (Or.inl hd)
  by_cases ht : ThinHigh m
  · exact Or.inr (Or.inr (Or.inl ht))
  have hc (n : ℕ) (h : max 35 B ≤ n) : n ≤ n^l ∧ Control n (n^l) := by
    obtain ⟨h1,h2⟩ := hB n (by omega)
    have hle : n^L ≤ n^l := Nat.pow_le_pow_right (by omega) (by unfold l; omega)
    exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩
  obtain ⟨_,_,_,_,hb⟩ := make_pair_budget hn hl hm hc ht hd he
  exact Or.inr (Or.inr (Or.inr (hb.late hn ht)))

#print axioms pair_alternative


lemma ManyPairs.lower {n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (h : ManyPairs l m) : ManyPairs l n := by
  intro D C d
  obtain ⟨A,ha,hA,U,hu,S,hs,hq⟩ := h D C d
  refine ⟨A,ha,hA,U,hu,S,hs,?_⟩
  intro q hqs
  obtain ⟨hx,hqu,hp,s,r,hs',hsu,hur,hr,hrest⟩ := hq q hqs
  refine ⟨hx,hqu,hp,s,r,hs',hsu,hur,?_,hrest⟩
  by_contra! hlt
  apply (Nat.pow_lt_pow_left hlt (by omega : m ≠ 0)).not_ge
  calc
    (r^n)^m = (r^m)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm n]
    _ ≤ (q^(m+2))^n := Nat.pow_le_pow_left hr _
    _ ≤ (q^(n+2))^m := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by nlinarith)

theorem fixed_alternatives (hn : ¬Perm) :
    ∃ l ≥ 2, (∃ m ≥ l, ThinHigh m ∨ RichHigh l m) ∨
      (∀ m ≥ l, ManyPairs l m) ∨ (∀ k n : ℕ, NearPure k n ∧ NearAbove k n) := by
  obtain ⟨l,hl,ha⟩ := pair_alternative hn
  refine ⟨l,hl,?_⟩
  by_cases hh : ∃ m ≥ l, ThinHigh m ∨ RichHigh l m
  · exact Or.inl hh
  by_cases hp : ∀ m ≥ l, ManyPairs l m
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

#print axioms fixed_alternatives

