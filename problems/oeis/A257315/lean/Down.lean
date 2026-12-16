import RunEscape
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def GoesDown (l U i : ℕ) : Prop :=
  2 ≤ i ∧ U < level l i ∧ level l (i+1) ≤ U

def GoesUp (l U i : ℕ) : Prop :=
  2 ≤ i ∧ level l i ≤ U ∧ U < level l (i+1)

lemma eventually_level (hn : ¬Perm) (hl : 2 ≤ l) (U : ℕ) :
    ∃ N ≥ 2, ∀ i ≥ N, U < level l i := by
  obtain ⟨N,hN,h⟩ := tail_joint hn U
  exact ⟨N,by omega,fun i hi => (h i hi).trans_le (joint_le_level hl _)⟩

lemma downs_finite (hn : ¬Perm) (hl : 2 ≤ l) (U : ℕ) :
    {i | GoesDown l U i}.Finite := by
  obtain ⟨N,_,ht⟩ := eventually_level hn hl U
  apply (Set.finite_Iio N).subset
  intro i hi
  exact lt_of_not_ge fun hle => (ht _ (Nat.le_succ_of_le hle)).not_ge hi.2.2

noncomputable def downCount (l U : ℕ) := {i | GoesDown l U i}.ncard

open scoped Classical in
lemma tally_levels (l U : ℕ) (hU : level l 2 ≤ U) (hN : 2 ≤ N) :
    ((Finset.range N).filter (GoesUp l U)).card =
      ((Finset.range N).filter (GoesDown l U)).card + if U < level l N then 1 else 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hempty (P : ℕ → Prop) [DecidablePred P] (h : ∀ i, P i → 2 ≤ i) :
        (Finset.range 2).filter P = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      exact fun hi => hi.1.not_ge (h _ hi.2)
    rw [hempty _ (fun _ h => h.1),hempty _ (fun _ h => h.1),if_neg hU.not_gt,add_zero]
  | succ n hn ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (GoesUp l U) := by simp
    have h2 : n ∉ (Finset.range n).filter (GoesDown l U) := by simp
    split_ifs with a b c <;>
      try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h2]
      unfold GoesUp GoesDown at *
      split at ih <;> omega

lemma upward_set (hn : ¬Perm) (hl : 2 ≤ l) (hU : level l 2 ≤ U) :
    ∃ S : Finset ℕ, S.card = downCount l U + 1 ∧ ∀ i ∈ S, GoesUp l U i := by
  classical
  obtain ⟨N,hN,ht⟩ := eventually_level hn hl U
  have he : {i | GoesDown l U i} =
      ↑((Finset.range N).filter (GoesDown l U)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle =>
      (ht _ (Nat.le_succ_of_le hle)).not_ge h.2.2,h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (GoesUp l U),?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  unfold downCount
  rw [he,Set.ncard_coe_finset,tally_levels l U hU hN,if_pos (ht _ le_rfl)]


lemma height_strict (hx : 1 < x) (hxy : x < y) : height x < height y :=
  Real.log_lt_log (Real.log_pos (by exact_mod_cast hx))
    (Real.log_lt_log (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxy))

lemma GoesUp.change (hl : 2 ≤ l) (h : GoesUp l U i) :
    joint i ≤ U ∧ U < joint (i+1) ∧ U < a (i+1) := by
  have hle := (joint_le_level hl i).trans h.2.1
  have hne : joint i ≠ joint (i+1) := fun he =>
    h.2.2.not_ge ((level_step he).ge.trans h.2.1)
  have hb : level l (i+1) ≤ max (joint (i+1)) (joint i) := by
    unfold level priorPrime
    rw [backIndex,if_neg (Ne.symm hne)]
    exact min_le_right _ _
  have hlt := (lt_max_iff.mp (h.2.2.trans_le hb)).resolve_right hle.not_gt
  have hs := joint_spec (Nat.le_succ_of_le h.1)
  have hx := (a_odd_and_ge_35 hs.1).2
  exact ⟨hle,hlt,hlt.trans_le (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hs.2.2.1)⟩

structure BandRise (l X U i : ℕ) : Prop extends RunRise l i where
  big : X^l < joint i
  small : joint i ≤ U
  below : priorPrime i ≤ U
  above : X < priorPrime i
  crosses : U < joint (i+1)

lemma GoesUp.band (hr : Regime l B) (hx : B ≤ X) (hx' : joint 2 ≤ X)
    (hu : (X^l)^l ≤ U) (h : GoesUp l U i) : BandRise l X U i := by
  have hl := hr.1
  have hc := hr.2.2.1
  have hxx := (hc X hx).1
  obtain ⟨h1,h2,h3⟩ := h.change hl
  have hs := joint_spec h.1
  have hbig : X^l < joint i := by
    by_contra! hh
    exact h3.not_ge (((hc _ (hx.trans hxx)).2 _ h.1 _ hs.2.1 hs.2.2.1 hh).trans hu)
  have hne := (hx'.trans hxx).trans_lt hbig
  have hg : 0 < rise l i := lt_max_of_lt_left (sub_pos.mpr
    (height_strict (level_gt hl h.1) (h.2.1.trans_lt h.2.2)))
  have hh := rise_at hr h.1 ((hx.trans hxx).trans hbig.le) hne.ne' hg
  have hv := (Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 (Nat.le_succ_of_le h.1)).2)
    (joint_spec (Nat.le_succ_of_le h.1)).2.2.1).trans hh.upper
  have hbelow := ((min_le_iff.mp h.2.1).resolve_left (h2.trans_le hv).not_ge)
  obtain ⟨hq,hp,_,_⟩ := back_pair h.1 hh.late
  refine ⟨hh,hbig,h1,(le_max_right _ _).trans hbelow,?_,h2⟩
  by_contra! hle
  have hy := (hc X hx).2 _ hq.1 _ hq.2.1 hq.2.2.1 hle
  exact hbig.not_ge ((Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 hp.1).2) hp.2.2.1).trans hy)

