import Split
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t K C N : ℕ}

def CleanPrime (l A q : ℕ) : Prop :=
  A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^2 < Y ∧ Y^l ≤ q^(2*l+2) ∧ q ∣ Y ∧ (Y-32).Prime ∧ ClearTo A q Y

def Numerous (l : ℕ) : Prop :=
  ∀ D C d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ S : Finset ℕ, C*(Nat.log 2 A)^d < S.card ∧
    ∀ q ∈ S, CleanPrime l A q

structure Budget (l B K C d : ℕ) : Prop where
  power : 2 ≤ l
  big : 35 ≤ B
  ctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)
  free : ∀ A ≥ B, ∀ S : Finset ℕ, (∀ q ∈ S, CleanPrime l A q) → S.card ≤ C*(Nat.log 2 A)^d
  count : ∀ A ≥ B, ∀ i ≥ 2, ∀ q : ℕ, q.Prime → q ∣ a i → A^(l^3) < q → q ≤ A^(l^(l+5)) →
    q^(2*l+2) < a (i+1)^l → (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card

lemma Budget.toll (h : Budget l B K C d) (ha : B ≤ A) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧
      (Spoiled (A^l) ((A^l)^l) l q ∨ CleanPrime l A q)) :
    S.card ≤ l * retCount l A + C*(Nat.log 2 A)^d := by
  classical
  let P := Spoiled (A^l) ((A^l)^l) l
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) S (fun q hq => (hs q hq).1)
  have hf := h.free A ha (S.filter fun q => ¬ P q) (by
    intro q hq
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
    exact (hs q hm).2.resolve_left hn)
  exact (Finset.card_filter_add_card_filter_not (s := S) P).symm.le.trans (Nat.add_le_add ht hf)

lemma Budget.low (h : Budget l B K C d) (ha : B ≤ A)
    (hb : A^(l^3) < joint i ∧ joint i ≤ A^(l^(l+5)) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1))
    (hlow : ¬ joint i^(2*l+2) < a (i+1)^l) :
    Spoiled (A^l) ((A^l)^l) l (joint i) ∨ CleanPrime l A (joint i) := by
  classical
  obtain ⟨hw,hq,hs,hbig⟩ := hb
  by_cases hc : ClearTo A (joint i) (a (i+1))
  · exact Or.inr ⟨hw,hq,hs.2.1,a (i+1),hbig,le_of_not_gt hlow,hs.2.2.2,
      sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),hc⟩
  have hpos := Nat.pos_of_ne_zero (mt smallSet_empty_iff.mp hc)
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hpos
  have sc := power_scale (h.big.trans ha) (fun n hn => h.ctrl n (ha.trans hn))
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
  obtain ⟨⟨j,hj⟩,_,hdiv,hu⟩ := blemish_small sc hw hs
    ((h.ctrl _ (ha.trans haq.le)).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl) hm
  exact Or.inl ⟨j,by rw [hj]; exact hdiv,by rw [hj]; exact hu⟩


lemma Budget.return_bound (h : Budget l B K C d) (ha : B ≤ A)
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
  have hx'' : X^l ≤ A^(l^(l+5)) := by
    have hle := Nat.pow_le_pow_left hx' l
    rw [← pow_mul,← pow_succ] at hle
    exact hle.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  by_contra! hlt
  have hband (i : ℕ) (hi : i ∈ S) :
      A^(l^3) < joint i ∧ joint i ≤ A^(l^(l+5)) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1) := by
    obtain ⟨hq,hq'⟩ := joint_gate sx.c1 (hS _ hi)
    exact ⟨hx.trans_lt hq,hq'.trans hx'',joint_spec (hS _ hi).1,
      by rw [pow_two]; exact (Nat.mul_le_mul_left _ hq').trans_lt (hS _ hi).2.2.1⟩
  let High (i : ℕ) := joint i^(2*l+2) < a (i+1)^l
  let T := S.filter fun i => ¬ High i
  have uniq (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j) (he : joint i = joint j) :
      False := by
    have hp (u : ℕ) (hu : u ∈ T) : JointPos X l u :=
      ⟨hS u (Finset.mem_filter.mp hu).1,(joint_gate sx.c1 (hS u (Finset.mem_filter.mp hu).1)).1⟩
    exact (Finset.mem_filter.mp hj).2 (JointPos.high_repeat hbx h.ctrl (hp i hi) (hp j hj) hij he)
  have hinj : Set.InjOn joint (↑T : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt|heq|hlt
    · exact (uniq i j hi hj hlt he).elim
    · exact heq
    exact (uniq j i hj hi hlt he.symm).elim
  have hh (q : ℕ) (hq : q ∈ T.image joint) :
      Nat.Prime q ∧ (Spoiled (A^l) ((A^l)^l) l q ∨ CleanPrime l A q) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hh := hband i (Finset.mem_filter.mp hi).1
    exact ⟨hh.2.2.1.2.1,h.low ha hh (Finset.mem_filter.mp hi).2⟩
  have ht := h.toll ha _ hh
  rw [Finset.card_image_of_injOn hinj] at ht
  have hsum := Finset.card_filter_add_card_filter_not (s := S) High
  change (S.filter High).card + T.card = S.card at hsum
  have hbig : (K+1)*l*retCount l A < (S.filter High).card := by
    have hlt' := hlt.trans_le hs
    rw [show K+2=K+1+1 by omega,add_mul,one_mul,add_mul] at hlt'
    omega
  obtain ⟨i,hi,hsur⟩ := concentrated_on sc (fun n hn => h.ctrl n (ha.trans hn)) _
    hbig (e := l^(l+5)) (fun i hi => hband i (Finset.mem_filter.mp hi).1)
  obtain ⟨his,hhi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hw,hq,hsh,hbig⟩ := hband i his
  exact hsur.not_ge ((Finset.card_le_card (clean_subset_all _ _ _)).trans
    (h.count _ ha _ hsh.1 _ hsh.2.1 hsh.2.2.1 hw hq hhi))


lemma Budget.log_returns (h : Budget l B K C d) :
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


lemma small_bound_at (sc : Scale A U V W) (hw : W < q) (hi : 2 ≤ i) (hp : q.Prime)
    (hd : q ∣ a i) : (smallSet A q (a (i+1))).card ≤ Nat.card (Returns U V) := by
  classical
  let S := smallSet A q (a (i+1))
  have hex (x : ↥S) : ∃ j : Returns U V, a (j.val+1) = x.val := by
    obtain ⟨hr,hdv,hp',hsm⟩ := Finset.mem_filter.mp x.property
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have := hp'.two_le
    have he : x.val-32+32 = x.val := by omega
    obtain ⟨k,hk,hke⟩ := saturated_incl hi hp hd hp' (by rwa [he]) (by rwa [he])
    rw [he] at hke
    have hh : W < a k := by
      rw [hke]
      exact hw.trans_le (Nat.le_of_dvd (by omega) hdv)
    obtain ⟨j,hj⟩ := return_of_dirty sc hk hh (hke.symm ▸ hsm)
    exact ⟨j,hj.trans hke⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (hf x).symm.trans ((congrArg (fun j : Returns U V => a (j.val+1)) he).trans (hf y))
  let _ := Fintype.ofFinite (Returns U V)
  simpa only [S,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hinj


lemma Budget.log_progressions (h : Budget l B K C d) :
    ∃ C d D : ℕ, ∀ q > D, ∀ i, 2 ≤ i → q.Prime → q ∣ a i → q^(2*l+2) < a (i+1)^l →
      (allSet q (a (i+1))).card ≤ C * (Nat.log 2 q)^d := by
  obtain ⟨C,d,hC⟩ := h.log_returns
  refine ⟨K*C,d,B^(l^3),?_⟩
  intro q hq i hi hp hd hhi
  obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3)
    (by omega : B^(l^3) ≤ q-1)
  have hl := h.power
  have hA := h.big.trans ha
  have hpos := hp.pos
  have hupper : q ≤ A^(l^(l+5)) := by
    have hgt := Nat.pow_lt_pow_right (by omega : 1 < A)
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by omega : 3+1 < l+5))
    omega
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have hsmall := small_bound_at sc (by omega : A^(l^3) < q) hi hp hd
  have hlogs := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (by omega : A ≠ 0)).trans (by omega : A ≤ q))
  rw [mul_assoc]
  exact (h.count _ ha i hi _ hp hd (by omega) hupper hhi).trans (Nat.mul_le_mul_left _
    (hsmall.trans ((hC A (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogs _)))))



def ThinHigh (l : ℕ) : Prop :=
  ∃ C d : ℕ, ∀ D b : ℕ, ∃ q > D, q.Prime ∧ ∃ Y,
    q^(2*l+2) < Y^l ∧ Y ≤ q^l ∧ (Y-32).Prime ∧ ClearTo b q Y ∧
    (allSet q Y).card ≤ C*(Nat.log 2 q)^d

def DenseHigh (l : ℕ) : Prop :=
  ∀ D b k d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^(2*l+2) < Y^l ∧ Y ≤ q^l ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k ∧ (Nat.log 2 q)^d < (allSet q Y).card

def LateBound (l N : ℕ) : Prop :=
  ∀ i ≥ N, ∀ q : ℕ, q.Prime → q ∣ a i → a (i+1)^l ≤ q^(2*l+2)

lemma Budget.late (h : Budget l B K C d) (hn : ¬Perm) (ht : ¬ ThinHigh l) :
    ∃ N ≥ 2, LateBound l N := by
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
  have hgt := hE q (by omega) hp _ hhi hy (sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)))
    (clear_departure hL hi' hp hd (by omega))
  exact hgt.not_ge (hD q (by omega) i hi' hp hd hhi)


lemma make_budget (hn : ¬Perm) (hl : 2 ≤ l)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))
    (ht : ¬ThinHigh l) (hd : ¬DenseHigh l) (he : ¬Numerous l) :
    ∃ T K C d, Budget l T K C d := by
  unfold ThinHigh at ht
  unfold DenseHigh at hd
  unfold Numerous at he
  push Not at ht hd he
  obtain ⟨D,b,K,r,hr⟩ := hd
  obtain ⟨E,c,hs⟩ := ht 1 r
  obtain ⟨F,C,d,hf⟩ := he
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨P,hP⟩ := small_factor_bound hn c
  let T := max 35 (max B (max F (max D (max E (max M P)))))
  have ht35 : 35 ≤ T := le_max_left _ _
  have hc' (n : ℕ) (h : T ≤ n) := hc n (by unfold T at h; omega)
  refine ⟨T,K,C,d,hl,ht35,hc',?_,?_⟩
  · intro A ha S hs'
    unfold T at ha
    by_contra! hgt
    obtain ⟨q,hq,hno⟩ := hf A (by omega) (by omega) S hgt
    exact hno (hs' q hq)
  intro A ha i hi q hp hdiv hw hq hhi
  have hqa := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hw
  have hle := (hc' q (ha.trans hqa.le)).2 i hi q hp hdiv le_rfl
  have hp' := sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  unfold T at ha
  have hgt := hs q (by omega) hp _ hhi hle hp' (clear_departure hP hi hp hdiv (by omega))
  rw [one_mul] at hgt
  by_contra! hrat
  exact hgt.not_ge (hr A (by omega) (by omega) q hw hq hp _ hhi hle hp'
    (clear_departure hM hi hp hdiv (by omega)) hrat)


theorem late_alternative (hn : ¬Perm) :
    ∃ L ≥ 2, ∀ l ≥ L, Numerous l ∨ DenseHigh l ∨ ThinHigh l ∨ ∃ N ≥ 2, LateBound l N := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow hn
  refine ⟨L+1,by omega,?_⟩
  intro l hl
  by_cases he : Numerous l
  · exact Or.inl he
  by_cases hd : DenseHigh l
  · exact Or.inr (Or.inl hd)
  by_cases ht : ThinHigh l
  · exact Or.inr (Or.inr (Or.inl ht))
  have hc (n : ℕ) (h : max 35 B ≤ n) : n ≤ n^l ∧ Control n (n^l) := by
    obtain ⟨h1,h2⟩ := hB n (by omega)
    have hle : n^L ≤ n^l := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩
  obtain ⟨_,_,_,_,hb⟩ := make_budget hn (by omega) hc ht hd he
  exact Or.inr (Or.inr (Or.inr (hb.late hn ht)))

#print axioms late_alternative

