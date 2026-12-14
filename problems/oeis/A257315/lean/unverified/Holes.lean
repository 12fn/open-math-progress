import Down
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

open scoped Classical in
noncomputable def partnerSet (e m U : ℕ) : Finset ℕ :=
  (Finset.range (U+1)).filter (fun p =>
    ∃ q ≤ U, ∃ r > U, PartnerTest e m p q r)

def DoubleLow (m i : ℕ) : Prop := ¬TallChange m i ∧ ¬TallChange m (backIndex i)

def PairCovered (e m i : ℕ) : Prop :=
  DoubleLow m i ∧ (dirty e (joint i) (a (i+1))).card = 0

lemma BandRise.plain (hr : Regime l B) (hm : 4*l ≤ m) (hx : B ≤ X)
    (h : BandRise l X U i) (hd : DoubleLow m i) : PlainRun l m i :=
  plain_of_low hr hm h.toRunRise ((Nat.pow_le_pow_left hx l).trans_lt h.big) hd.1 hd.2

lemma BandRise.covered (hr : Regime l B) (hm : 4*l ≤ m) (hx : B ≤ X)
    (h : BandRise l X U i) (hd : PairCovered e m i) : joint i ∈ partnerSet e m U := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.small),
    priorPrime i,h.below,joint (i+1),h.crosses,(h.plain hr hm hx hd.1).test hd.2⟩

lemma BandRise.distinct (hr : Regime l B) (hm : 4*l ≤ m) (hx : B ≤ X)
    (h : BandRise l X U i) (h' : BandRise l X U j)
    (hd : DoubleLow m i) (hd' : DoubleLow m j) (he : joint i = joint j) : i = j := by
  have hi := h.plain hr hm hx hd
  have hj := h'.plain hr hm hx hd'
  rcases lt_trichotomy i j with hlt|heq|hlt
  · exact (h.crosses.not_ge ((hi.ordered hj hlt he).trans h'.below)).elim
  · exact heq
  exact (h'.crosses.not_ge ((hj.ordered hi hlt he.symm).trans h.below)).elim

structure Marked (l m e W V : ℕ) (S : Finset ℕ) : Prop where
  data : ∀ i ∈ S, RunRise l i ∧ W < joint i ∧ joint i ≤ V ∧ W < priorPrime i ∧
    priorPrime i ≤ V ∧ ¬PairCovered e m i
  distinct : ∀ i ∈ S, ∀ j ∈ S, DoubleLow m i → DoubleLow m j → joint i = joint j → i = j

lemma sample_hole (hn : ¬Perm) (hr : Regime l B) (hm : 4*l ≤ m)
    (hx : B ≤ X) (hx' : level l 2 ≤ X) (hu : (X^l)^l ≤ U)
    (hd : d ≤ downCount l U) (hs : 2*(partnerSet e m U).card ≤ d) :
    ∃ S : Finset ℕ, d+1 ≤ 2*S.card ∧ Marked l m e X U S := by
  classical
  have hxx := (hr.2.2.1 _ hx).1
  have hxu := hxx.trans (((hr.2.2.1 _ (hx.trans hxx)).1).trans hu)
  have hj := (joint_le_level hr.1 2).trans hx'
  obtain ⟨T,ht,ht'⟩ := upward_set hn hr.1 (hx'.trans hxu)
  have hb (i : ℕ) (hi : i ∈ T) := (ht' i hi).band hr hx hj hu
  let Q := T.filter (PairCovered e m)
  have hq : Q.card ≤ (partnerSet e m U).card := by
    apply Finset.card_le_card_of_injOn joint
    · intro i hi
      obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
      exact (hb i hi).covered hr hm hx hc
    intro i hi j hj he
    obtain ⟨hi,hci⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hcj⟩ := Finset.mem_filter.mp hj
    exact (hb i hi).distinct hr hm hx (hb j hj) hci.1 hcj.1 he
  refine ⟨T.filter (fun i => ¬PairCovered e m i),?_,?_,?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := T) (PairCovered e m)
    unfold Q at hq
    omega
  · intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    have h := hb i hi
    exact ⟨h.toRunRise,hxx.trans_lt h.big,h.small,h.above,h.below,hc⟩
  intro i hi j hj
  exact (hb i (Finset.mem_filter.mp hi).1).distinct hr hm hx (hb j (Finset.mem_filter.mp hj).1)

