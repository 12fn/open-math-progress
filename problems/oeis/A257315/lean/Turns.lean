import Vertical
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def HeavyTurns (l K p : ℕ) : Prop :=
  ∃ S : Finset ℕ, ∃ j ∈ S, (∀ i ∈ S, Turn l p i ∧ a (i+1) ≤ a (j+1)) ∧
    K * Real.log l * ((dirty (depth l K) p (a (j+1))).card : ℝ) < ∑ i ∈ S, vertical i

lemma vertical_sum (hr : Regime l B) (hb : B^l < p)
    (S : Finset ℕ) (h : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ a (i+1) ≤ Y)
    (hn : ¬HeavyTurns l K p) :
    ∑ i ∈ S, vertical i ≤ K * Real.log l * ((dirty (depth l K) p Y).card : ℝ) := by
  have hl := hr.1
  have hlog := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  let T := S.filter (fun i => 0 < vertical i)
  have he : ∑ i ∈ T, vertical i = ∑ i ∈ S, vertical i :=
    Finset.sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (le_max_right _ _) (Ne.symm h))
  rw [← he]
  rcases T.eq_empty_or_nonempty with h0|hne
  · rw [h0,Finset.sum_empty]; positivity
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (fun i => a (i+1)) hne
  have ht (i : ℕ) (hi : i ∈ T) : Turn l p i := by
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi3,he,_⟩ := h i hi
    rw [← he] at hb ⊢
    exact vertical_turn hr hi3 hg hb
  have hle : ∑ i ∈ T, vertical i ≤ K * Real.log l *
      ((dirty (depth l K) p (a (j+1))).card : ℝ) :=
    le_of_not_gt (fun hx => hn ⟨T,j,hj,fun i hi => ⟨ht i hi,hmax i hi⟩,hx⟩)
  have hle' := (h j (Finset.mem_filter.mp hj).1).2.2
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (dirty_mono hle'))) (by positivity))

lemma turn_source_bound (hr : Regime l B) (hbp : B^(depth l K) < p)
    (hp : p.Prime) (hY : p^2 ≤ Y) (hyl : Y ≤ p^l)
    (ht : Stain (depth l K) p) (hn : ¬HeavyTurns l K p)
    (S : Finset ℕ) (h : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ a (i+1) ≤ Y) :
    ∑ i ∈ S, climb i ≤ allowance l K (dirty (depth l K) p Y).card := by
  have hl := hr.1
  have hB := hr.2.1
  have h1 := vertical_sum hr ((Nat.pow_le_pow_right (by omega : 0 < B)
    (depth_large hl).le).trans_lt hbp) S h hn
  have h2 := horizontal_total hl S hp (fun i hi =>
    ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.trans hyl⟩)
  have h4 : (1:ℝ) ≤ (dirty (depth l K) p Y).card := by exact_mod_cast dirty_pos ht hY
  have h5 := mul_le_mul_of_nonneg_left h4
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l))
  apply (Finset.sum_le_sum (fun i (_ : i ∈ S) => climb_split i)).trans
  rw [Finset.sum_add_distrib]
  unfold allowance
  linarith


def Lift (l p : ℕ) : Prop :=
  p.Prime ∧ ∃ i ≥ 3, joint i = p ∧ 0 < climb i ∧ p^2 < a (i+1) ∧ a (i+1) ≤ p^l

def TurnBudget (l B K p : ℕ) : Prop :=
  B^(depth l K) < p ∧ (Lift l p → Stain (depth l K) p ∧ ¬HeavyTurns l K p)

lemma turn_balance (hr : Regime l B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ TurnBudget l B K (joint i)) :
    ∑ i ∈ S, climb i ≤ ∑ i ∈ Finset.range (N+1), fall i := by
  classical
  let U := S.filter (fun i => 0 < climb i)
  have he : ∑ i ∈ U, climb i = ∑ i ∈ S, climb i :=
    Finset.sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (climb_nonneg i) (Ne.symm h))
  let P := U.image joint
  let T (p : ℕ) := U.filter (fun i => joint i = p)
  have hdata (p : ℕ) (hp : p ∈ P) :
      ∃ Y, TurnBudget l B K p ∧ Reaches N p Y ∧ Lift l p ∧ p^2 ≤ Y ∧ Y ≤ p^l ∧
        ∀ i ∈ T p, a (i+1) ≤ Y := by
    have ht : (T p).Nonempty := by
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ (fun i => a (i+1)) ht
    obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
    subst p
    obtain ⟨hjS,hg⟩ := Finset.mem_filter.mp hj'
    obtain ⟨hi,hs⟩ := hh j hjS
    have hb := (Nat.le_self_pow (by have := depth_large (K := K) hr.1; omega :
      depth l K ≠ 0) _).trans hs.1.le
    have hsh := joint_spec (by omega : 2 ≤ j)
    have h1 := (climb_spec hi hg).2.2.1
    have h2 := (hr.2.2.1 _ hb).2 _ hsh.1 _ hsh.2.1 hsh.2.2.1 le_rfl
    exact ⟨a (j+1),hs,⟨hsh.2.1,j,Finset.mem_range.mp (hS hjS),hsh.1,hsh.2.2.1,rfl⟩,
      ⟨hsh.2.1,j,hi,rfl,hg,h1,h2⟩,h1.le,h2,hmax⟩
  choose! Y hY using hdata
  have hc := allowance_fall (K := K) (N := N) hr P Y (by
    intro p hp
    obtain ⟨hs,hr',_,_,h2,_⟩ := hY p hp
    exact ⟨hs.1,hr',h2⟩)
  rw [← he,← Finset.sum_fiberwise_of_maps_to (s := U) (t := P) (g := joint)
    (fun i hi => Finset.mem_image_of_mem joint hi) climb]
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hs,hr',ha,h1,h2,h3⟩ := hY p hp
  exact turn_source_bound hr hs.1 hr'.1 h1 h2 (hs.2 ha).1 (hs.2 ha).2 _ (fun i hi =>
    ⟨(hh _ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1,
      (Finset.mem_filter.mp hi).2,h3 i hi⟩)


lemma escapes_incoming (hn : ¬Perm) (K : ℕ) (C : ℝ) :
    ∃ N ≥ K, C < height (incoming (N+1)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (C - height 2))
  have hm' : 0 < m := by exact_mod_cast (Real.exp_pos _).trans hm
  have hh : C < height (2^m) := by
    rw [height_power (by decide : 1 < 2) hm']
    have := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < m)).mpr hm
    linarith
  obtain ⟨L,hL,ht⟩ := tail hn (2^m)
  let N := max L K
  have hn' : L ≤ N := le_max_left _ _
  have hmin := ht (N+1) (by omega)
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ N+1)).2
  refine ⟨N,le_max_right _ _,hh.trans_le (height_mono (one_lt_pow₀ (by decide : 1 < 2)
    hm'.ne') ?_)⟩
  have hb := (Nat.minFac_le_of_dvd (entering (by omega : 3 ≤ N+1)).1.two_le
    (entering (by omega : 3 ≤ N+1)).2)
  exact hmin.le.trans (hb.trans (face_lo _ _))

lemma tail_joint (hn : ¬Perm) (D : ℕ) :
    ∃ T ≥ 3, ∀ i ≥ T, D < joint i := by
  obtain ⟨N,hN,hf⟩ := tail hn D
  refine ⟨N+1,by omega,fun i hi => ?_⟩
  have hs := joint_spec (by omega : 2 ≤ i)
  exact (hf i (by omega)).trans_le (Nat.minFac_le_of_dvd hs.2.1.two_le hs.2.2.1)

lemma find_turn_shortfall (hn : ¬Perm) (hr : Regime l B) (D K : ℕ) :
    ∃ p > D, Lift l p ∧ (Stain (depth l K) p → HeavyTurns l K p) := by
  classical
  obtain ⟨T,hT,hf⟩ := tail_joint hn (max D (B^(depth l K)))
  obtain ⟨N,hN,hc⟩ := escapes_incoming hn T (height (incoming 0) +
    (∑ i ∈ Finset.range T, climb i) + Real.log l)
  by_contra hno
  have hh (i : ℕ) (hi : T ≤ i) : 3 ≤ i ∧ TurnBudget l B K (joint i) := by
    obtain ⟨hd,hb⟩ := max_lt_iff.mp (hf _ hi)
    refine ⟨by omega,hb,fun ha => ?_⟩
    exact ⟨of_not_not (fun hs => hno ⟨_,hd,ha,fun ht => (hs ht).elim⟩),
      fun hx => hno ⟨_,hd,ha,fun _ => hx⟩⟩
  have hlate := turn_balance hr ((Finset.range N).filter (fun i => ¬i < T))
    (Finset.filter_subset _ _) (fun i hi => hh i (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < T) ⊆ Finset.range T from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => climb_nonneg i)
  have hb := (max_lt_iff.mp (hf _ hN)).2
  have hend := climb_cap hr (by omega : 3 ≤ N)
    ((Nat.le_self_pow (by have := depth_large (K := K) hr.1; omega :
      depth l K ≠ 0) _).trans hb.le)
  have ht := incoming_telescope (N+1)
  rw [Finset.sum_range_succ _ N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < T) climb] at ht
  linarith

def BareLift (l e : ℕ) : Prop :=
  ∀ D, ∃ p > D, Lift l p ∧ ¬Stain e p

def TurnExcess (l K : ℕ) : Prop :=
  ∀ D, ∃ p > D, Lift l p ∧ Stain (depth l K) p ∧ HeavyTurns l K p

theorem turn_alternatives (hn : ¬Perm) :
    ∃ l B, Regime l B ∧ ((∃ e ≥ 2, BareLift l e) ∨ (∀ K, TurnExcess l K)) := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  refine ⟨l,B,hr,or_iff_not_imp_left.mpr ?_⟩
  intro h K
  have hno : ¬BareLift l (depth l K) :=
    fun ha => h ⟨_,hr.1.trans (depth_large hr.1).le,ha⟩
  unfold BareLift at hno
  push Not at hno
  obtain ⟨M,hM⟩ := hno
  intro D
  obtain ⟨p,hp,ha,hf⟩ := find_turn_shortfall hn hr (max D M) K
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
  exact ⟨p,h1,ha,hM p h2 ha,hf (hM p h2 ha)⟩

#print axioms turn_alternatives

