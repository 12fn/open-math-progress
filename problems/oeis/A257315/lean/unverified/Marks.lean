import FastLoss
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def Mark (u : ℝ) (i : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ a i ∧ u < lg q

def MarkUp (u : ℝ) (i : ℕ) : Prop := 3 ≤ i ∧ ¬Mark u i ∧ Mark u (i+1)
def MarkDown (u : ℝ) (i : ℕ) : Prop := 3 ≤ i ∧ Mark u i ∧ ¬Mark u (i+1)

noncomputable def markCount (u : ℝ) := {i | MarkDown u i}.ncard

variable {H J : ℝ}

lemma Mark.le (h : ¬ Mark H i) (hp : p.Prime) (hd : p ∣ a i) : lg p ≤ H :=
  le_of_not_gt (fun hl => h ⟨p,hp,hd,hl⟩)

lemma Mark.init (hh : lg (a 3) ≤ H) : ¬Mark H 3 := by
  rintro ⟨p,hp,hd,hl⟩
  have hx := (a_odd_and_ge_35 (by decide : 2 ≤ 3)).2
  exact hl.not_ge ((lg_le hp.pos (Nat.le_of_dvd (by omega) hd)).trans hh)

lemma mark_tail (hn : ¬Perm) (H : ℝ) : ∃ N ≥ 3, ∀ i ≥ N, Mark H i := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp H)
  obtain ⟨N,hN,h⟩ := tail_joint hn m
  refine ⟨N,hN,fun i hi => ?_⟩
  obtain ⟨_,hp,hd,_⟩ := joint_spec (by omega : 2 ≤ i)
  refine ⟨_,hp,hd,(Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : (0:ℝ) < joint i)).mpr ?_⟩
  exact hm.trans (by exact_mod_cast h i hi)

lemma marks_finite (hn : ¬Perm) (H : ℝ) : {i | MarkDown H i}.Finite := by
  obtain ⟨N,_,h⟩ := mark_tail hn H
  exact (Set.finite_Iio N).subset (fun i hi => lt_of_not_ge
    (fun hle => hi.2.2 (h _ (Nat.le_succ_of_le hle))))

open scoped Classical in
lemma mark_tally (hh : lg (a 3) ≤ H) (hN : 3 ≤ N) :
    ((Finset.range N).filter (MarkUp H)).card =
      ((Finset.range N).filter (MarkDown H)).card + if Mark H N then 1 else 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hempty (P : ℕ → Prop) [DecidablePred P] (h : ∀ i, P i → 3 ≤ i) :
        (Finset.range 3).filter P = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      exact fun hi => hi.1.not_ge (h _ hi.2)
    rw [hempty _ (fun _ h => h.1),hempty _ (fun _ h => h.1),if_neg (Mark.init hh),add_zero]
  | succ n hn ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (MarkUp H) := by simp
    have h2 : n ∉ (Finset.range n).filter (MarkDown H) := by simp
    split_ifs with a b c <;> try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h2]
      unfold MarkUp MarkDown at *
      split at ih <;> grind

lemma mark_up_set (hn : ¬Perm) (hh : lg (a 3) ≤ H) :
    ∃ S : Finset ℕ, S.card = markCount H + 1 ∧ ∀ i ∈ S, MarkUp H i := by
  classical
  obtain ⟨N,hN,ht⟩ := mark_tail hn H
  have he : {i | MarkDown H i} =
      ↑((Finset.range N).filter (MarkDown H)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle => h.2.2
      (ht _ (Nat.le_succ_of_le hle)),h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (MarkUp H),?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  unfold markCount
  rw [he,Set.ncard_coe_finset,mark_tally hh hN,if_pos (ht _ le_rfl)]


structure LogWindow (B : ℕ) (J H : ℝ) : Prop where
  pos : 0 < H
  init : lg (a 3) ≤ H
  base : 10 * lg B ≤ J
  lo : 707 * H ≤ 1000 * J
  hi : 24 * J ≤ 17 * H

lemma LogWindow.base_lt (h : LogWindow B J H) : lg B < J ∧ J < H := by
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> linarith

lemma MarkDown.of_bound (hi : 3 ≤ i) (hm : Mark J i) (hs : lg (incoming (i+1)) ≤ J) :
    MarkDown J i := by
  refine ⟨hi,hm,?_⟩
  rintro ⟨p,hp,hd,hl⟩
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  obtain ⟨hw,hdw⟩ := entering (by omega : 3 ≤ i+1)
  exact hl.not_ge ((lg_le hp.pos (prime_le_face (by omega) hw hdw hp hd)).trans hs)

lemma LogWindow.fast_down (h : LogWindow B J H) (hf : FastControl B)
    (hi : 3 ≤ i) (hm : Mark J i) (hz : lg (joint i) ≤ J)
    (hy : 34 * lg (a (i+1)) ≤ 41 * H) : MarkDown J i := by
  apply MarkDown.of_bound hi hm
  have hs := joint_spec (by omega : 2 ≤ i)
  have hh := hf.2 i hs.1 _ hs.2.1.two_le hs.2.2.1
  have hpos := lg_pos hs.2.1.one_lt
  obtain ⟨c,hc⟩ := hs.2.2.2
  have hc0 : 0 < c := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    by_contra! hle
    rw [show c = 0 by omega,mul_zero] at hc
    omega
  have he := congrArg lg hc
  rw [lg_prod hs.2.1.pos hc0] at he
  rw [incoming_next,hc,face_mul hs.2.1.pos]
  rcases le_total c (joint i) with h1|h1
  · rwa [max_eq_left h1]
  rw [max_eq_right h1]
  obtain ⟨_,_,_,_,_⟩ := h
  rcases le_total (lg B) (lg (joint i)) with h1|h1
  · rw [max_eq_right h1] at hh; linarith
  rw [max_eq_left h1] at hh; linarith

lemma LogWindow.bad_down (h : LogWindow B J H) (hf : FastControl B)
    (ht : BadTerm p i c) (hp : J < lg p) (hp' : lg p ≤ H)
    (hc : c ≤ p) : MarkDown J i := by
  have hB := hf.1
  have hb : B^10 ≤ p := by
    apply le_of_lg ht.prime.pos
    rw [lg_pow]
    norm_num
    exact h.base.trans hp.le
  have hc' := ht.big
  have hcl := lg_le (by omega : 0 < c) hc
  have hm : Mark J i := ⟨p,ht.prime,by rw [ht.eq]; exact dvd_mul_right _ _,hp⟩
  have hsq := ht.square hf hb
  rw [max_eq_left hcl] at hsq
  apply h.fast_down hf ht.late hm _ (by linarith)
  have hi := ht.late
  have hs := joint_spec (by omega : 2 ≤ i)
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hz := lg_le hs.2.1.pos (Nat.le_of_dvd (by omega) hs.2.2.2)
  obtain ⟨_,_,_,_,_⟩ := h
  by_cases he : c = joint i
  · have hl := ht.small (he.symm ▸ hs.2.1)
    rw [he] at hl
    linarith
  have hne : joint i ≠ p := by
    intro he'
    exact ht.no_out hf hb (he' ▸ hs.2.2.2)
  obtain ⟨v,hv⟩ := ht.div hs.2.1 hs.2.2.1 hne
  have hv' : 2 ≤ v := by
    by_contra! hl
    rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hv; omega
    rw [h1,mul_one] at hv; contradiction
  have hvd := ht.factor hf (show v ∣ c by rw [hv]; exact dvd_mul_left _ _) hv'
  have hlg := congrArg lg hv
  rw [lg_prod hs.2.1.pos (by omega)] at hlg
  rcases le_total (lg B) (lg v) with h1|h1
  · rw [max_eq_right h1] at hvd; linarith
  rw [max_eq_left h1] at hvd; linarith

