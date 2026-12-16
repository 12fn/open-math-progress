import Tally
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m n e d r s t K C N p u v : ℕ}
variable {w : ℕ}

def ManyLayouts (l w n : ℕ) : Prop :=
  ∀ D, ∃ A ≥ D, 35 ≤ A ∧ ∃ U, A^(l^3) ≤ U ∧ U ≤ A^(l^6) ∧ Arrangement A w U n

def RichShared (l m : ℕ) : Prop :=
  ∀ D b k d : ℕ, ∃ A ≥ D, 35 ≤ A ∧ ∃ q, A^(l^3) < q ∧ q ≤ A^(l^6) ∧ q.Prime ∧
    ∃ Y, q^(2*m+2) < Y^m ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧
      ClearTo b q Y ∧ RatioAt A q Y k ∧ (Nat.log 2 q)^d < (allSet q Y).card

structure Limited (l m n d w B : ℕ) : Prop where
  power : 2 ≤ l
  positive : 1 ≤ w
  width : w ≤ d
  large : 16*l ≤ d
  steps : 3^n*d ≤ m
  big : 35 ≤ B
  ctrl : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l)
  tall : ∀ x ≥ B, Control (x^(2*l)) ((x^l)^l)
  exclude : ∀ A ≥ B, ∀ U, A^(l^3) ≤ U → U ≤ A^(l^6) → ¬Arrangement A w U n

def BoundedHigh (l m B K : ℕ) : Prop :=
  ∀ A ≥ B, ∀ i q, Shared q i → A^(l^3) < q → q ≤ A^(l^6) →
    q^(2*m+2) < a (i+1)^m → (allSet q (a (i+1))).card ≤ K*(smallSet A q (a (i+1))).card

lemma Limited.test (h : Limited l m n d w B) : d ≤ m :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans h.steps

lemma Limited.powers (h : Limited l m n d w B) (ha : B ≤ A)
    (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    GateScale (2*l) m A X (X^(2*l)) ∧ A^(l^3) ≤ X^(2*l) ∧ X^(2*l) ≤ A^(l^6) := by
  have hl := h.power
  have hA := h.big.trans ha
  have hax := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans hx
  have hbase : A^(2*l) ≤ X := (Nat.pow_le_pow_right (by omega : 0 < A)
    (show 2*l ≤ l^3 by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) l)))).trans hx
  have hw := h.large.trans h.test
  refine ⟨⟨by omega,by omega,hbase,hax,rfl,?_⟩,
    hx.trans (Nat.le_self_pow (by omega) _),?_⟩
  · intro u hu
    obtain ⟨hu',hc'⟩ := h.ctrl u (ha.trans hu)
    have hle := Nat.pow_le_pow_right (by omega : 0 < u) (by omega : l ≤ 2*l)
    exact ⟨hu'.trans hle,fun i hi q hp hd hq => (hc' i hi q hp hd hq).trans hle⟩
  have hle := Nat.pow_le_pow_left hx' (2*l)
  rw [← pow_mul] at hle
  apply hle.trans
  apply Nat.pow_le_pow_right (by omega)
  rw [show l^6=l^4*l^2 by ring]
  exact Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ hl)


def MarkedHigh (l m A i : ℕ) : Prop :=
  (A^(l^3) < joint i ∧ joint i ≤ A^(l^6) ∧ Shared (joint i) i ∧ (joint i)^2 < a (i+1)) ∧
    joint i^(2*m+2) < a (i+1)^m

lemma Limited.sample (h : Limited l m n d w B) (ha : B ≤ A)
    (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    ∃ H Q : Finset ℕ, retCount l X + 1 ≤ H.card + n*Q.card ∧
      (∀ i ∈ H, MarkedHigh l m A i) ∧ ∀ p ∈ Q, Invoice l d A (X^(2*l)) p := by
  classical
  obtain ⟨gate,hu,hu'⟩ := h.powers ha hx hx'
  have hax := gate.large
  have hA := h.big.trans ha
  have sx := power_scale (hA.trans hax) (fun x hn => h.ctrl x ((ha.trans hax).trans hn))
  have hz : (X^l)^2 ≤ X^(2*l) := by rw [← pow_mul,Nat.mul_comm l 2]
  obtain ⟨S,g,hs,hS⟩ := gate.seats sx hz (h.tall X (ha.trans hax))
  let High (i : ℕ) := joint i^(2*m+2) < a (i+1)^m
  let T := S.filter fun i => ¬ High i
  have hT : Seating m X (X^(2*l)) (X^l) T g := hS.cut (Finset.filter_subset _ _)
  obtain ⟨Q,hq,hQ⟩ := hT.bill (fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
    gate sx.c1 sx.nu hz h.positive h.width h.large h.steps (h.exclude A ha _ hu hu') hA
    (fun x hn => h.ctrl x (ha.trans hn)) hx
  refine ⟨S.filter High,Q,?_,?_,hQ⟩
  · have hsum := Finset.card_filter_add_card_filter_not (s := S) High
    exact hs.trans (hsum.symm.le.trans (Nat.add_le_add_left hq _))
  intro i hi
  obtain ⟨his,hhi⟩ := Finset.mem_filter.mp hi
  have hi' := hS.1 i his
  exact ⟨⟨hx.trans_lt hi'.mark.2.2.1,hi'.mark.2.2.2.1.trans hu',hi'.shared,
    by rw [pow_two]; exact hi'.mark.big⟩,hhi⟩

lemma Limited.return_bound (h : Limited l m n d w B) (hb : BoundedHigh l m B K)
    (ha : B ≤ A) (hx : A^(l^3) ≤ X) (hx' : X ≤ A^(l^4)) :
    retCount l X + 1 ≤ (K+1+n)*l*retCount l A := by
  classical
  obtain ⟨H,Q,hs,hH,hQ⟩ := h.sample ha hx hx'
  have hq := invoice_bound (A := A) (l := l) Q (fun p hp => ⟨(hQ p hp).1.1,(hQ p hp).2⟩)
  have hc (x : ℕ) (hx : A ≤ x) := h.ctrl x (ha.trans hx)
  have hk : H.card ≤ (K+1)*l*retCount l A := by
    by_contra! hgt
    obtain ⟨i,hi,hsur⟩ := concentrated_on (power_scale (h.big.trans ha) hc) hc _
      hgt (e := l^6) (fun i hi => (hH i hi).1)
    obtain ⟨⟨hw,hu,hsh,_⟩,hhi⟩ := hH i hi
    exact hsur.not_ge ((Finset.card_le_card (clean_subset_all _ _ _)).trans
      (hb _ ha _ _ hsh hw hu hhi))
  apply hs.trans
  rw [add_mul (K+1),add_mul, mul_assoc n]
  exact Nat.add_le_add hk (Nat.mul_le_mul_left _ hq)

lemma Limited.log_returns (h : Limited l m n d w B) (hb : BoundedHigh l m B K) :
    ∃ C d : ℕ, ∀ X ≥ 2, retCount l X ≤ C * (Nat.log 2 X)^d := by
  let N := B^(l^3)
  let C := ∑ i ∈ Finset.range N, retCount l i
  let d := (K+1+n)*l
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
    have hc := h.return_bound hb ha hw hup
    calc
      retCount l X ≤ d * retCount l A := (Nat.le_succ _).trans hc
      _ ≤ 2^d * (C*(Nat.log 2 A)^d) := Nat.mul_le_mul hd (ih A hax (by omega))
      _ = C*(2*Nat.log 2 A)^d := by rw [mul_pow]; ring
      _ ≤ C*(Nat.log 2 X)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (log_double (by omega) hsq) _)


lemma Limited.log_progressions (h : Limited l m n d w B) (hb : BoundedHigh l m B K) :
    ∃ C d D : ℕ, ∀ q > D, ∀ i, Shared q i → q^2 < a (i+1) → q^(2*m+2) < a (i+1)^m →
      (allSet q (a (i+1))).card ≤ C * (Nat.log 2 q)^d := by
  obtain ⟨C,d,hC⟩ := h.log_returns hb
  refine ⟨K*C,d,B^(l^3),?_⟩
  intro q hq i hs hbig hhi
  obtain ⟨A,ha,hax,hw,hup⟩ := root_cut h.power h.big (by decide : 1 ≤ 3)
    (by omega : B^(l^3) ≤ q-1)
  have hl := h.power
  have hA := h.big.trans ha
  have hpos := hs.2.1.pos
  have hupper : q ≤ A^(l^6) := by
    have hgt := Nat.pow_lt_pow_right (by omega : 1 < A)
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by omega : 3+1 < 6))
    omega
  have sc := power_scale hA (fun n hn => h.ctrl n (ha.trans hn))
  have hsmall := small_bound sc (by omega : A^(l^3) < q) hs
  have hlogs := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (by omega : A ≠ 0)).trans (by omega : A ≤ q))
  rw [mul_assoc]
  exact (hb _ ha i _ hs (by omega) hupper hhi).trans (Nat.mul_le_mul_left _
    (hsmall.trans ((hC A (by omega)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlogs _)))))



def ThinShared (l m : ℕ) : Prop :=
  ∃ C d : ℕ, ∀ D b : ℕ, ∃ q > D, q.Prime ∧ ∃ Y,
    q^(2*m+2) < Y^m ∧ Y ≤ q^l ∧ q ∣ Y ∧ (Y-32).Prime ∧ ClearTo b q Y ∧
    (allSet q Y).card ≤ C*(Nat.log 2 q)^d

lemma Limited.low_only (h : Limited l m n d w B) (hb : BoundedHigh l m B K)
    (hn : ¬Perm) (ht : ¬ThinShared l m) :
    ∃ D ≥ B, ∀ A ≥ D, ∀ X, A^(l^3) ≤ X → X ≤ A^(l^4) →
      ∃ Q : Finset ℕ, retCount l X + 1 ≤ n*Q.card ∧
        ∀ p ∈ Q, Invoice l d A (X^(2*l)) p := by
  obtain ⟨M,r,D,hD⟩ := h.log_progressions hb
  unfold ThinShared at ht
  push Not at ht
  obtain ⟨E,b,hE⟩ := ht M r
  obtain ⟨L,hL⟩ := small_factor_bound hn b
  refine ⟨max B (max D (max E L)),by omega,?_⟩
  intro A ha X hx hx'
  obtain ⟨H,Q,hs,hH,hQ⟩ := h.sample (by omega) hx hx'
  have hem : H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨⟨hw,_,hsh,hbig⟩,hhi⟩ := hH i hi
    have hl := h.power
    have haq := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hw
    have hy := (h.ctrl _ (by omega : B ≤ joint i)).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 le_rfl
    exact (hE _ (by omega : E < joint i) hsh.2.1 _ hhi hy hsh.2.2.2
      (sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)))
      (clear_departure hL hsh.1 hsh.2.1 hsh.2.2.1 (by omega))).not_ge
      (hD _ (by omega) i hsh hbig hhi)
  rw [hem,Finset.card_empty,zero_add] at hs
  exact ⟨Q,hs,hQ⟩


lemma limited_of_no_layout (hn : ¬Perm) (hl : 2 ≤ l) (hw : 1 ≤ w)
    (hwd : w ≤ d) (hd : 16*l ≤ d) (hm : 3^n*d ≤ m)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (htall : ∀ x ≥ B, Control (x^(2*l)) ((x^l)^l))
    (ht : ¬ThinShared l m) (hr : ¬RichShared l m) (he : ¬ManyLayouts l w n) :
    ∃ T K, Limited l m n d w T ∧ BoundedHigh l m T K := by
  unfold ThinShared at ht
  unfold RichShared at hr
  unfold ManyLayouts at he
  push Not at ht hr he
  obtain ⟨D,b,K,r,hrr⟩ := hr
  obtain ⟨E,c,hs⟩ := ht 1 r
  obtain ⟨F,hf⟩ := he
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨P,hP⟩ := small_factor_bound hn c
  let T := max 35 (max B (max F (max D (max E (max M P)))))
  have ht35 : 35 ≤ T := le_max_left _ _
  have hc' (x : ℕ) (hx : T ≤ x) := hc x (by unfold T at hx; omega)
  refine ⟨T,K,⟨hl,hw,hwd,hd,hm,ht35,hc',fun x hx => htall x (by unfold T at hx; omega),?_⟩,?_⟩
  · intro A ha U hu hu'
    unfold T at ha
    exact hf A (by omega) (by omega) U hu hu'
  intro A ha i q hsh hq hq' hhi
  obtain ⟨hi,hp,hdiv,hdiv'⟩ := hsh
  have hqa := (Nat.le_self_pow (pow_pos (by omega : 0 < l) 3).ne' _).trans_lt hq
  have hle := (hc' q (ha.trans hqa.le)).2 i hi q hp hdiv le_rfl
  have hp' := sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  unfold T at ha
  have hgt := hs q (by omega) hp _ hhi hle hdiv' hp'
    (clear_departure hP hi hp hdiv (by omega))
  rw [one_mul] at hgt
  by_contra! hrat
  exact hgt.not_ge (hrr A (by omega) (by omega) q hq hq' hp _ hhi hle hdiv' hp'
    (clear_departure hM hi hp hdiv (by omega)) hrat)

#print axioms Limited.low_only
#print axioms limited_of_no_layout

