import RaisedActual
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

lemma LiftGain.ordered (hi : LiftGain l B p i) (hj : LiftGain l B p j)
    (hr : Regime l B) (hij : i < j) : height (a (i+1)) ≤ raised l j := by
  have ht := hi.time
  have h1 := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  exact (height_mono (by omega : 1 < a (i+1)) (later_ge (by omega) hij hi.fact.1
    hi.fact.2.1 hj.fact.2.1)).trans (raised_bounds hr.1 j).1

lemma LiftGain.total (hr : Regime l B) (hs : ∀ i ∈ S, LiftGain l B p i ∧
    H ≤ raised l i ∧ height (a (i+1)) ≤ J) (hh : H ≤ J) :
    ∑ i ∈ S, riseAmt l i ≤ J - H := by
  induction S using Finset.strongInductionOn generalizing J with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,Finset.sum_empty]; exact sub_nonneg.mpr hh
    let j := S.max' hn
    have hj : j ∈ S := S.max'_mem _
    obtain ⟨hg,hl,hu⟩ := hs j hj
    have ht := ih (S.erase j) (Finset.erase_ssubset hj) (J := raised l j)
      (fun i hi => by
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi,hi',_⟩ := hs i hm
        exact ⟨hi,hi',hi.ordered hg hr ((show i ≤ j from S.le_max' _ hm).lt_of_ne hne)⟩) hl
    rw [← Finset.sum_erase_add _ _ hj,(hg.change hr).2]
    linarith

structure LiftGap (l B p i j : ℕ) : Prop where
  first : LiftGain l B p i
  last : LiftGain l B p j
  order : i ≤ j
  cost : fullSum l B p (a (j+1)) < height (a (j+1)) - raised l i
  actual : chargedLoss l p j < height (a (j+1)) - raised l i

lemma lift_group (hr : Regime l B) (hs : ∀ i ∈ S, LiftGain l B p i)
    (hj : j ∈ S) (hm : ∀ i ∈ S, i ≤ j) (hn : ∀ i, ¬LiftGap l B p i j) :
    ∑ i ∈ S, riseAmt l i ≤ chargedLoss l p j := by
  have hne : S.Nonempty := ⟨j,hj⟩
  let i := S.min' hne
  have hi : i ∈ S := S.min'_mem _
  have hu (k) (hk : k ∈ S) : height (a (k+1)) ≤ height (a (j+1)) := by
    rcases (hm k hk).eq_or_lt with rfl|hlt
    · exact le_rfl
    exact ((hs k hk).ordered (hs j hj) hr hlt).trans (hs j hj |>.change hr).1.le
  have hh : raised l i ≤ height (a (j+1)) := ((hs i hi).change hr).1.le.trans (hu i hi)
  refine (LiftGain.total hr (fun k hk => ⟨hs k hk,?_,hu k hk⟩) hh).trans
    (le_of_not_gt (fun ht => hn i ⟨hs i hi,hs j hj,hm _ hi,((hs j hj).full_charged hr).trans_lt ht,ht⟩))
  rcases (show i ≤ k from S.min'_le k hk).eq_or_lt with he|hlt
  · rw [he]
  exact ((hs i hi).change hr).1.le.trans ((hs i hi).ordered (hs k hk) hr hlt)

lemma lift_groups (hr : Regime l B) (hs : S ⊆ Finset.range N)
    (hS : ∀ i ∈ S, LiftGain l B (a i).minFac i ∧ ∀ j, ¬LiftGap l B (a i).minFac j i) :
    ∑ i ∈ S, riseAmt l i ≤ ∑ i ∈ Finset.range (N+1), fallAmt l i := by
  let P (i : ℕ) := (a i).minFac
  let T := S.image P
  have hmax (p : ℕ) (hp : p ∈ T) :
      ∃ j ∈ S, P j = p ∧ ∀ i ∈ S, P i = p → i ≤ j := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hp
    let E := S.filter (fun i => P i = p)
    have hn : E.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (E.max'_mem hn)
    exact ⟨_,hj,hj',fun i hi he => E.le_max' _ (Finset.mem_filter.mpr ⟨hi,he⟩)⟩
  choose! f hf using hmax
  have ha : ∀ p ∈ T, f p < N ∧ LiftGain l B p (f p) := by
    intro p hp
    obtain ⟨hj,hj',_⟩ := hf p hp
    have hh : LiftGain l B (P (f p)) (f p) := (hS _ hj).1
    rw [hj'] at hh
    exact ⟨Finset.mem_range.mp (hs hj),hh⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := P)
    (fun i hi => Finset.mem_image_of_mem P hi) (riseAmt l)]
  refine le_trans (Finset.sum_le_sum ?_) (sum_charged ha)
  intro p hp
  obtain ⟨hj,he,hmax⟩ := hf p hp
  apply lift_group hr _ (Finset.mem_filter.mpr ⟨hj,he⟩)
  · intro i hi
    obtain ⟨hi,he'⟩ := Finset.mem_filter.mp hi
    exact hmax i hi he'
  · intro i
    have hh : ¬LiftGap l B (P (f p)) i (f p) := (hS _ hj).2 i
    rwa [he] at hh
  intro i hi
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hi
  rw [← hp']
  exact (hS _ hi).1
#print axioms lift_groups

lemma raised_telescope (l N : ℕ) :
    raised l N - raised l 0 =
    ∑ i ∈ Finset.range N, riseAmt l i - ∑ i ∈ Finset.range N, fallAmt l i := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_range_sub (raised l) N]
  apply Finset.sum_congr rfl
  intro i _
  unfold riseAmt fallAmt
  rcases le_total (raised l i) (raised l (i+1)) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

lemma riseAmt_bound (hr : Regime l B) (hi : 3 ≤ i) (hg : B^l < (a i).minFac) :
    riseAmt l i ≤ lg l := by
  have hn : 0 ≤ lg l := Real.log_natCast_nonneg _
  by_cases h : 0 < riseAmt l i
  · have hu : LiftGain l B (a i).minFac i := ⟨hi,rfl,hg,h⟩
    have hl := hr.1
    have hh := height_mono ((hu.fact.1.one_lt.trans_le hu.fact.2.2).trans
      (hu.size hr).1) (hu.size hr).2
    rw [height_power hu.fact.1.one_lt (by omega)] at hh
    rw [(hu.change hr).2]
    have := hu.floor hr
    unfold lg
    linarith [(bonus_bounds hl).1]
  exact (le_of_not_gt h).trans hn

lemma raised_escapes (hnp : ¬Perm) (hl : 2 ≤ l) (K : ℕ) (H : ℝ) :
    ∃ N ≥ K, H < raised l (N+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (H - height 2))
  have hm' : 0 < m := by exact_mod_cast (Real.exp_pos _).trans hm
  have hh : H < height (2^m) := by
    rw [height_power (by decide : 1 < 2) hm']
    have := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < m)).mpr hm
    linarith
  obtain ⟨L,hL,ht⟩ := tail_value hnp (2^m)
  refine ⟨max K L,le_max_left _ _,hh.trans_le ?_⟩
  exact (height_mono (one_lt_pow₀ (by decide : 1 < 2) hm'.ne')
    (ht _ (by omega : L ≤ max K L+1)).le).trans (raised_bounds hl _).1

lemma lift_gap (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, ∃ i j, LiftGap l B p i j := by
  classical
  by_contra! hn
  obtain ⟨K,hK,ht⟩ := tail hnp (max M (B^l))
  let L := K+3
  let D := raised l 0 + lg l + ∑ i ∈ Finset.range L, riseAmt l i
  obtain ⟨N,hN,hg⟩ := raised_escapes hnp hr.1 L D
  let S := (Finset.range N).filter fun i => L ≤ i ∧ 0 < riseAmt l i
  have hs : ∀ i ∈ S, LiftGain l B (a i).minFac i ∧ ∀ j, ¬LiftGap l B (a i).minFac j i := by
    intro i hi
    obtain ⟨_,hi,hgi⟩ := Finset.mem_filter.mp hi
    unfold L at hi
    have hh := ht i (by omega)
    exact ⟨⟨by omega,rfl,by omega,hgi⟩,fun j => hn _ (by omega) j i⟩
  have hl := lift_groups hr (Finset.filter_subset _ _) hs
  have he : ∑ i ∈ (Finset.range N).filter (fun i => ¬(L ≤ i ∧ 0 < riseAmt l i)), riseAmt l i ≤
      ∑ i ∈ Finset.range L, riseAmt l i := by
    rw [Finset.sum_filter]
    apply le_trans (b := ∑ i ∈ (Finset.range N).filter (fun i => i < L), riseAmt l i)
    · rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i hi
      have h : 0 ≤ riseAmt l i := le_max_right _ _
      split_ifs <;> grind
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ => le_max_right _ _)
  have hh := raised_telescope l (N+1)
  rw [Finset.sum_range_succ,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun i => L ≤ i ∧ 0 < riseAmt l i) (riseAmt l)] at hh
  unfold L at hN
  have hgt := ht N (by omega)
  have hb := riseAmt_bound hr (by omega : 3 ≤ N) (by omega)
  unfold D at hg
  linarith
#print axioms lift_gap
