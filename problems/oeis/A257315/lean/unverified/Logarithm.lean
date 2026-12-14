import Density
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y q c l i j k m e d r s t K : ℕ}

noncomputable def allSet (q Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).filter (fun m => q ∣ m ∧ (m-32).Prime)

def RatioAt (A q Y k : ℕ) : Prop :=
  k*(smallSet A q Y).card < (allSet q Y).card

structure RatioBound (l B K : ℕ) : Prop where
  power : 2 ≤ l
  big : 35 ≤ B
  ctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)
  marked : ∀ A ≥ B, ∀ i q, Shared q i → A^(l^3) < q → q ≤ A^(l^(l+5)) →
    q^2 < a (i+1) → 0 < (smallSet A q (a (i+1))).card
  count : ∀ A ≥ B, ∀ i q, Shared q i → A^(l^3) < q → q ≤ A^(l^(l+5)) →
    q^2 < a (i+1) → q^(2*l+2) < a (i+1)^l → (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card



lemma clean_subset_all (A q Y : ℕ) : cleanSet A q Y ⊆ allSet q Y := by
  classical
  intro m hm
  obtain ⟨hr,_,hd,hp,_⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hr,hd,hp⟩

lemma RatioBound.charge_one (h : RatioBound l B K) (ha : B ≤ A)
    (hb : A^(l^3) < joint i ∧ joint i ≤ A^(l^(l+5)) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1)) :
    Spoiled (A^l) ((A^l)^l) l (joint i) := by
  classical
  obtain ⟨hw,hq,hs,hbig⟩ := hb
  have hpos := h.marked _ ha _ _ hs hw hq hbig
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hpos
  have sc := power_scale (h.big.trans ha) (fun n hn => h.ctrl n (ha.trans hn))
  have haq := ((sc.nu.trans sc.uv).trans sc.vw).trans_lt hw
  obtain ⟨⟨j,hj⟩,_,hdiv,hu⟩ := blemish_small sc hw hs
    ((h.ctrl _ (ha.trans haq.le)).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl) hm
  exact ⟨j,by rw [hj]; exact hdiv,by rw [hj]; exact hu⟩

lemma RatioBound.charged (h : RatioBound l B K) (ha : B ≤ A)
    (hb : JointBand A l (l^(l+5)) i) :
    Spoiled (A^l) ((A^l)^l) l (joint i) := by
  exact h.charge_one ha hb.spec

lemma RatioBound.return_bound (h : RatioBound l B K) (ha : B ≤ A)
    (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    retCount l X + 1 ≤ (K+2)*l*retCount l A := by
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
      Nat.Prime q ∧ Spoiled (A^l) ((A^l)^l) l q := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hh := hband i (Finset.mem_filter.mp hi).1
    exact ⟨hh.2.2.1.2.1,h.charge_one ha hh⟩
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) (T.image joint)
    (fun q hq => (hh q hq).1)
  rw [Finset.filter_true_of_mem (fun q hq => (hh q hq).2),Finset.card_image_of_injOn hinj] at ht
  change T.card ≤ l*retCount l A at ht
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
    (h.count _ ha _ _ hsh hw hq hbig hhi))

lemma log_double (ha : 0 < A) (hx : A^2 ≤ X) :
    2 * Nat.log 2 A ≤ Nat.log 2 X := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ha.ne') _).trans hx

lemma RatioBound.log_returns (h : RatioBound l B K) :
    ∃ C d : ℕ, ∀ X ≥ 2, retCount l X ≤ C * (Nat.log 2 X)^d := by
  let N := B^(l^3)
  let C := ∑ i ∈ Finset.range N, retCount l i
  let d := (K+2)*l
  have hd : d ≤ 2^d := Nat.lt_two_pow_self.le
  refine ⟨C,d,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hx
    rcases lt_or_ge X N with hlt|hge
    · have hsum : retCount l X ≤ C := Finset.single_le_sum (f := retCount l)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
      exact hsum.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.log_pos (by decide) hx) _))
    obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3) hge
    have hA := h.big.trans ha
    have hl := h.power
    have hsq := (Nat.pow_le_pow_right (by omega : 0 < A)
      (hl.trans (Nat.le_self_pow (by decide : 3 ≠ 0) l))).trans hw
    have hc := h.return_bound ha hw hup
    calc
      retCount l X ≤ d * retCount l A := (Nat.le_succ _).trans hc
      _ ≤ 2^d * (C*(Nat.log 2 A)^d) := Nat.mul_le_mul hd (ih A hax (by omega))
      _ = C*(2*Nat.log 2 A)^d := by rw [mul_pow]; ring
      _ ≤ C*(Nat.log 2 X)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (log_double (by omega) hsq) _)


lemma small_bound (sc : Scale A U V W) (hw : W < q) (hs : Shared q i) :
    (smallSet A q (a (i+1))).card ≤ Nat.card (Returns U V) := by
  classical
  let S := smallSet A q (a (i+1))
  have hex (x : ↥S) : ∃ j : Returns U V, a (j.val+1) = x.val := by
    have hb : a (i+1) ≤ q ^ a (i+1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hs.2.1.two_le _)
    exact (blemish_small sc hw hs hb x.property).1
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (hf x).symm.trans ((congrArg (fun j : Returns U V => a (j.val+1)) he).trans (hf y))
  let _ := Fintype.ofFinite (Returns U V)
  simpa only [S,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hinj

lemma RatioBound.log_progressions (h : RatioBound l B K) :
    ∃ C d D : ℕ, ∀ q > D, ∀ i, Shared q i → q^2 < a (i+1) → q^(2*l+2) < a (i+1)^l →
      (allSet q (a (i+1))).card ≤ C * (Nat.log 2 q)^d := by
  obtain ⟨C,d,hC⟩ := h.log_returns
  refine ⟨K*C,d,B^(l^3),?_⟩
  intro q hq i hs hbig hhi
  obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3)
    (by omega : B^(l^3) ≤ q-1)
  have hl := h.power
  have hA := h.big.trans ha
  have hpos := hs.2.1.pos
  have hupper : q ≤ A^(l^(l+5)) := by
    have hgt := Nat.pow_lt_pow_right (by omega : 1 < A)
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by omega : 3+1 < l+5))
    omega
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have hsmall := small_bound sc (by omega : A^(l^3) < q) hs
  have hlogs := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (by omega : A ≠ 0)).trans (by omega : A ≤ q))
  rw [mul_assoc]
  exact (h.count _ ha i _ hs (by omega) hupper hbig hhi).trans (Nat.mul_le_mul_left _
    (hsmall.trans ((hC A (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogs _)))))


lemma RatioBound.superquadratic (h : RatioBound l B K) (D : ℕ) :
    ∃ q > D, ∃ i, Shared q i ∧ q^2 < a (i+1) ∧ q^(2*l+2) < a (i+1)^l := by
  classical
  let P (m : ℕ) := ∃ X ≥ max B D, retCount l X = m
  have hex : ∃ m, P m := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨A,ha,he⟩ := Nat.find_spec hex
  have hA := h.big.trans (by omega : B ≤ A)
  have hl := h.power
  have hl' : 1 ≤ l := by omega
  have hC (X : ℕ) (hx : A ≤ X) := h.ctrl X (by omega)
  have hmin (X : ℕ) (hx : A ≤ X) : retCount l A ≤ retCount l X :=
    he.le.trans (Nat.find_min' hex ⟨X,ha.trans hx,rfl⟩)
  obtain ⟨S,hs,hp⟩ := sample_joints hl' hA hC hmin l
  have hband (i : ℕ) (hi : i ∈ S) : JointBand A l (l^(l+5)) i := by
    obtain ⟨Z,hz,hz',hr⟩ := hp i hi
    exact ⟨Z,hz,hz'.trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right hl' (by omega))),hr⟩
  have ht := count_spoiled (U := A^l) (V := (A^l)^l) (e := l) (S.image joint) (by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact (hband i hi).spec.2.2.1.2.1)
  have hal (q : ℕ) (hq : q ∈ S.image joint) : Spoiled (A^l) ((A^l)^l) l q := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact h.charged (by omega) (hband _ hi)
  rw [Finset.filter_true_of_mem hal] at ht
  have hlt : (S.image joint).card < S.card :=
    ht.trans_lt ((Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (retCount l A)) hl').trans_le hs)
  have hn : ¬Set.InjOn joint (↑S : Set ℕ) := by
    intro hi
    rw [Finset.card_image_of_injOn hi] at hlt
    exact lt_irrefl _ hlt
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,he,hne⟩ := hn
  have hh : ∃ i ∈ S, ∃ j ∈ S, i < j ∧ joint i = joint j := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨u,hu,v,hv,hlt,he⟩
    exact ⟨v,hv,u,hu,hlt,he.symm⟩
  obtain ⟨i,hi,j,hj,hij,heq⟩ := hh
  obtain ⟨hw,_,hsh,hbig⟩ := (hband j hj).spec
  have haq := (Nat.le_self_pow (pow_pos hl' 3).ne' _).trans_lt hw
  exact ⟨joint j,by omega,j,hsh,hbig,
    JointBand.high_repeat hl' hA hC (hband i hi) (hband j hj) hij heq⟩


def SparseProgressions (l : ℕ) : Prop :=
  ∃ C d : ℕ, ∀ D b : ℕ, ∃ q > D, q.Prime ∧ ∃ Y,
    q^(2*l+2) < Y^l ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧ ClearTo b q Y ∧
    (allSet q Y).card ≤ C*(Nat.log 2 q)^d

def LargeRatio (l : ℕ) : Prop :=
  ∀ D b k : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^(l+5)) ∧ q.Prime ∧
    ∃ Y, q^2 < Y ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧ ClearTo b q Y ∧ RatioAt A q Y k

lemma RatioBound.sparse (h : RatioBound l B K) (hn : ¬Perm) : SparseProgressions l := by
  obtain ⟨C,d,N,hN⟩ := h.log_progressions
  refine ⟨C,d,?_⟩
  intro D b
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨q,hq,i,hs,hbig,hgt⟩ := h.superquadratic (max B (max N (max M D)))
  exact ⟨q,by omega,hs.2.1,a (i+1),hgt,(h.ctrl q (by omega)).2 i hs.1 q hs.2.1 hs.2.2.1 le_rfl,
    hs.2.2.2,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),
    clear_departure hM hs.1 hs.2.1 hs.2.2.1 (by omega),hN q (by omega) i hs hbig hgt⟩

lemma ratio_or_bound (h : ¬Perm) :
    ∃ l ≥ 2, LargeRatio l ∨ ∃ B K, RatioBound l B K := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow h
  let l := L+1
  have hl : 2 ≤ l := by unfold l; omega
  refine ⟨l,hl,?_⟩
  by_cases hh : LargeRatio l
  · exact Or.inl hh
  right
  unfold LargeRatio at hh
  push Not at hh
  obtain ⟨D,b,K,hno⟩ := hh
  obtain ⟨M,hM⟩ := small_factor_bound h b
  let T := max 35 (max B (max D M))
  have ht : 35 ≤ T := le_max_left _ _
  have hC (X : ℕ) (hx : T ≤ X) : X ≤ X^l ∧ Control X (X^l) := by
    have hxb := (le_max_left B (max D M)).trans ((le_max_right _ _).trans hx)
    obtain ⟨h1,h2⟩ := hB X hxb
    have hle : X^L ≤ X^l := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩
  have hcount (A : ℕ) (ha : T ≤ A) (i q : ℕ) (hs : Shared q i)
      (hw : A^(l^3) < q) (hq : q ≤ A^(l^(l+5))) (hbig : q^2 < a (i+1)) :
      (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card := by
    have hqa := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hw
    have hle := (hC q (ha.trans hqa.le)).2 i hs.1 q hs.2.1 hs.2.2.1 le_rfl
    unfold T at ha
    exact le_of_not_gt (hno A (by omega) (by omega) q hw hq hs.2.1 _ hbig hle hs.2.2.2
      (sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)))
      (clear_departure hM hs.1 hs.2.1 hs.2.2.1 (by omega)))
  
  refine ⟨T,K,hl,ht,hC,?_,fun A ha i q hs hw hq hbig _ => hcount A ha i q hs hw hq hbig⟩
  intro A ha i q hs hw hq hbig
  have hle := hcount A ha i q hs hw hq hbig
  have hall : 0 < (allSet q (a (i+1))).card :=
    Finset.card_pos.mpr ⟨a (i+1),Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hs.2.2.2,
        sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))⟩⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hle
  omega

theorem fixed_density_alternative (h : ¬Perm) :
    ∃ l ≥ 2, LargeRatio l ∨ SparseProgressions l := by
  obtain ⟨l,hl,hh|⟨B,K,hb⟩⟩ := ratio_or_bound h
  · exact ⟨l,hl,Or.inl hh⟩
  exact ⟨l,hl,Or.inr (hb.sparse h)⟩

#print axioms fixed_density_alternative

