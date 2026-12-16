import FactorWords
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

noncomputable def capped (i : ℕ) : ℕ :=
  if (a i).Prime then min (a i^2) (min (a (i-1)) (a (i+1))) else a i

lemma capped_bounds (hi : 3 ≤ i) : a i ≤ capped i ∧ capped i ≤ a i^2 := by
  unfold capped
  split
  · rename_i hp
    obtain ⟨h1,h2⟩ := prime_neighbors hi hp
    have hg := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    have hg' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    exact ⟨le_min (Nat.le_self_pow (by decide) _)
      (le_min (Nat.le_of_dvd (by omega) h1) (Nat.le_of_dvd (by omega) h2)),min_le_left _ _⟩
  exact ⟨le_rfl,Nat.le_self_pow (by decide) _⟩

lemma capped_pos (hi : 3 ≤ i) : 0 < capped i :=
  (show 0 < a i by have := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2; omega).trans_le
    (capped_bounds hi).1

lemma capped_eq (h : ¬(a i).Prime) : capped i = a i := by simp [capped,h]

def CapUp (H : ℝ) (i : ℕ) : Prop := 4 ≤ i ∧ lg (capped i) ≤ H ∧ H < lg (capped (i+1))
def CapDown (H : ℝ) (i : ℕ) : Prop := 4 ≤ i ∧ H < lg (capped i) ∧ lg (capped (i+1)) ≤ H

noncomputable def capCount (H : ℝ) := {i | CapDown H i}.ncard

lemma CapUp.sizes (h : CapUp H i) :
    lg (a i) ≤ H ∧ H < lg (a (i+1)) ∧ ¬(a (i+1)).Prime := by
  obtain ⟨hi,hx,hy⟩ := h
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hx' := (lg_le (by omega : 0 < a i) (capped_bounds (by omega)).1).trans hx
  have hn : ¬(a (i+1)).Prime := by
    intro hp
    have hh : capped (i+1) ≤ a i := by
      unfold capped
      rw [if_pos hp,Nat.add_sub_cancel]
      exact (min_le_right _ _).trans (min_le_left _ _)
    exact hy.not_ge ((lg_le (capped_pos (by omega)) hh).trans hx')
  rw [capped_eq hn] at hy
  exact ⟨hx',hy,hn⟩

lemma CapDown.end_low (h : CapDown H i) : lg (a (i+1)) ≤ H := by
  have hi := h.1
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  exact (lg_le (by omega) (capped_bounds (by omega)).1).trans h.2.2

lemma cap_tail (hn : ¬Perm) (H : ℝ) :
    ∃ N ≥ 4, ∀ i ≥ N, H < lg (capped i) := by
  obtain ⟨N,hN,ht⟩ := mark_tail hn H
  refine ⟨N+1,by omega,fun i hi => ?_⟩
  obtain ⟨q,hq,hd,hl⟩ := ht i (by omega)
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  exact hl.trans_le (lg_le hq.pos ((Nat.le_of_dvd (by omega) hd).trans
    (capped_bounds (by omega)).1))

lemma cap_finite (hn : ¬Perm) (H : ℝ) : {i | CapDown H i}.Finite := by
  obtain ⟨N,_,ht⟩ := cap_tail hn H
  exact (Set.finite_Iio N).subset (fun i hi => lt_of_not_ge (fun hle =>
    (ht _ (Nat.le_succ_of_le hle)).not_ge hi.2.2))


open scoped Classical in
lemma cap_tally (hh : lg (capped 4) ≤ H) (hN : 4 ≤ N) :
    ((Finset.range N).filter (CapUp H)).card =
      ((Finset.range N).filter (CapDown H)).card + if H < lg (capped N) then 1 else 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hempty (P : ℕ → Prop) [DecidablePred P] (h : ∀ i, P i → 4 ≤ i) :
        (Finset.range 4).filter P = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      exact fun hi => hi.1.not_ge (h _ hi.2)
    rw [hempty _ (fun _ h => h.1),hempty _ (fun _ h => h.1),if_neg hh.not_gt,add_zero]
  | succ n hn ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (CapUp H) := by simp
    have h2 : n ∉ (Finset.range n).filter (CapDown H) := by simp
    split_ifs with a b c <;> try rw [Finset.card_insert_of_notMem h1]
    all_goals
      try rw [Finset.card_insert_of_notMem h2]
      unfold CapUp CapDown at *
      split at ih <;> grind

lemma cap_up_set (hn : ¬Perm) (hh : lg (capped 4) ≤ H) :
    ∃ S : Finset ℕ, S.card = capCount H + 1 ∧ ∀ i ∈ S, CapUp H i := by
  classical
  obtain ⟨N,hN,ht⟩ := cap_tail hn H
  have he : {i | CapDown H i} =
      ↑((Finset.range N).filter (CapDown H)) := by
    ext i
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge fun hle =>
      (ht _ (Nat.le_succ_of_le hle)).not_ge h.2.2,h⟩,And.right⟩
  refine ⟨(Finset.range N).filter (CapUp H),?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  unfold capCount
  rw [he,Set.ncard_coe_finset,cap_tally hh hN,if_pos (ht _ le_rfl)]

lemma cap_uniform (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ H) (hle : J ≤ H) :
    capCount J ≤ ⌊Real.exp H⌋₊ ^ l := by
  classical
  have hb := hr.2.1
  have hc := (hr.2.2.1 _ (le_floor_exp (by omega) hB)).2
  have hfin := cap_finite hn J
  rw [capCount,Set.ncard_eq_toFinset_card _ hfin]
  refine le_trans ?_ (Finset.card_range _).le
  apply Finset.card_le_card_of_injOn (fun i => a (i+2) - 1)
  · intro i hi
    have hh : CapDown J i := hfin.mem_toFinset.mp hi
    have h3 := hh.1
    have hs := joint_spec (by omega : 2 ≤ i+1)
    have ha := (a_odd_and_ge_35 hs.1).2
    have hl := (Nat.le_of_dvd (by omega : 0 < a (i+1)) hs.2.2.1).trans
      (le_floor_exp (by omega) (hh.end_low.trans hle))
    have he := hc _ hs.1 _ hs.2.1 hs.2.2.1 hl
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
    change a (i+2) ≤ ⌊Real.exp H⌋₊ ^ l at he
    apply Finset.mem_range.mpr
    change a (i+2) - 1 < _
    omega
  intro i _ j _ he
  change a (i+2) - 1 = a (j+2) - 1 at he
  have hi := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
  have hj := (a_odd_and_ge_35 (by omega : 2 ≤ j+2)).2
  have h := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
    (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) (by omega)
  omega

lemma cap_peak (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ H) :
    ∃ J ≤ H, ∀ R ≤ H, capCount R ≤ capCount J := by
  let S := {n : ℕ | ∃ J ≤ H, capCount J = n}
  have hs : S.Nonempty := ⟨_,_,le_rfl,rfl⟩
  have hb : BddAbove S := by
    refine ⟨⌊Real.exp H⌋₊ ^ l,?_⟩
    rintro n ⟨J,hj,rfl⟩
    exact cap_uniform hn hr hB hj
  obtain ⟨J,hj,he⟩ := Nat.sSup_mem hs hb
  exact ⟨J,hj,fun R hR => (le_csSup hb (show capCount R ∈ S from ⟨R,hR,rfl⟩)).trans_eq he.symm⟩

#print axioms cap_peak

