import Sources
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def Sufficient (l B K p : ℕ) : Prop :=
  B^(depth l K) < p ∧ (SquareAccess l p → Stain (depth l K) p ∧ ¬Loaded l K p)

lemma billable_bound (hr : Regime l B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, Billable i ∧ Sufficient l B K (origin i)) :
    2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N+1), loss i := by
  classical
  let P := S.image origin
  let T (p : ℕ) := S.filter (fun i => origin i = p)
  have hdata (p : ℕ) (hp : p ∈ P) :
      ∃ Y, Sufficient l B K p ∧ Reaches N p Y ∧ p^2 ≤ Y ∧ Y ≤ p^l ∧
        ∀ i ∈ T p, arrival i ≤ Y := by
    have ht : (T p).Nonempty := by
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ arrival ht
    obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
    subst p
    obtain ⟨⟨hi,hg,_⟩,hs⟩ := hh j hj'
    have hb := (Nat.le_self_pow (by have := depth_large (K := K) hr.1; omega :
      depth l K ≠ 0) _).trans hs.1.le
    obtain ⟨hr',h1,h2⟩ := origin_range hr hi hg hb (Finset.mem_range.mp (hS hj'))
    exact ⟨arrival j,hs,hr',h1,h2,hmax⟩
  choose! Y hY using hdata
  have hc := allowance_total (K := K) (N := N) hr P Y (by
    intro p hp
    obtain ⟨hs,hr',_,h2,_⟩ := hY p hp
    exact ⟨hs.1,hr',h2⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := P) (g := origin)
    (fun i hi => Finset.mem_image_of_mem origin hi) gain]
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hs,⟨hp',j,_,hj,hd,he⟩,h1,h2,h3⟩ := hY p hp
  have ha : SquareAccess l p := ⟨hp',j,hj,hd,by rwa [he],by rwa [he]⟩
  exact source_bound hr hs.1 hp' h1 h2 (hs.2 ha).1 (hs.2 ha).2 _ (fun i hi =>
    ⟨(hh _ (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2,h3 i hi⟩)

lemma aggregate_bound (hr : Regime l B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 4 ≤ i ∧ Sufficient l B K (origin i)) :
    ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N+1), loss i := by
  classical
  let T := S.filter (fun i => 0 < gain i)
  let P := fun i => LowPrime i ∧ Paid i
  have hsub : T ⊆ Finset.range N := (Finset.filter_subset _ _).trans hS
  have hp := total_prime_gains (T.filter P) ((Finset.filter_subset _ _).trans hsub) (by
    intro i hi
    obtain ⟨hi,hlow,hpaid⟩ := Finset.mem_filter.mp hi
    have hi4 := (hh _ (Finset.mem_filter.mp hi).1).1
    exact ⟨by omega,hlow.1,hpaid⟩)
  have ho := billable_bound (K := K) hr (T.filter (fun i => ¬P i))
      ((Finset.filter_subset _ _).trans hsub) (by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi4,h⟩ := hh i hi
    exact ⟨⟨hi4,hg,fun h1 h2 => hp ⟨h1,h2⟩⟩,h⟩)
  have ht : ∑ i ∈ T, gain i = ∑ i ∈ S, gain i :=
    Finset.sum_filter_of_ne (fun i _ hh => lt_of_le_of_ne (gain_nonneg _) (Ne.symm hh))
  rw [← ht,← Finset.sum_filter_add_sum_filter_not T P gain]
  linarith


lemma tail_origin (hn : ¬Perm) (D : ℕ) :
    ∃ T ≥ 4, ∀ i ≥ T, D < origin i ∧ D < (a i).minFac := by
  classical
  obtain ⟨N,hN,hf⟩ := tail hn D
  refine ⟨N+2,by omega,fun i hi => ⟨?_,hf i (by omega)⟩⟩
  unfold origin
  split
  · have hs := joint_spec (by omega : 2 ≤ i-2)
    exact (hf _ (by omega : N ≤ i-2)).trans_le (Nat.minFac_le_of_dvd hs.2.1.two_le hs.2.2.1)
  exact hf i (by omega)

lemma find_shortfall (hn : ¬Perm) (hr : Regime l B) (D K : ℕ) :
    ∃ p > D, SquareAccess l p ∧ (Stain (depth l K) p → Loaded l K p) := by
  classical
  obtain ⟨T,hT,hf⟩ := tail_origin hn (max D (B^(depth l K)))
  obtain ⟨N,hN,hc⟩ := escapes_height hn T (height (adjusted 0) +
    (∑ i ∈ Finset.range T, gain i) + Real.log l)
  by_contra hno
  have hh (i : ℕ) (hi : T ≤ i) : 4 ≤ i ∧ Sufficient l B K (origin i) := by
    obtain ⟨hd,hb⟩ := max_lt_iff.mp (hf _ hi).1
    refine ⟨by omega,hb,fun ha => ?_⟩
    exact ⟨of_not_not (fun hs => hno ⟨_,hd,ha,fun ht => (hs ht).elim⟩),
      fun hx => hno ⟨_,hd,ha,fun _ => hx⟩⟩
  have hlate := aggregate_bound hr ((Finset.range N).filter (fun i => ¬i < T))
    (Finset.filter_subset _ _) (fun i hi => hh i (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < T) ⊆ Finset.range T from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => gain_nonneg i)
  have hb := (max_lt_iff.mp (hf _ hN).2).2
  have hend := gain_cap hr (by omega : 3 ≤ N)
    ((Nat.le_self_pow (by have := depth_large (K := K) hr.1; omega :
      depth l K ≠ 0) _).trans hb.le)
  have ht := height_telescope (N+1)
  rw [Finset.sum_range_succ _ N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < T) gain] at ht
  linarith

def BareAccess (l e : ℕ) : Prop :=
  ∀ D, ∃ p > D, SquareAccess l p ∧ ¬Stain e p

def SpikeExcess (l K : ℕ) : Prop :=
  ∀ D, ∃ p > D, SquareAccess l p ∧ Stain (depth l K) p ∧ Loaded l K p

theorem source_alternatives (hn : ¬Perm) :
    ∃ l B, Regime l B ∧ ((∃ e ≥ 2, BareAccess l e) ∨ (∀ K, SpikeExcess l K)) := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  refine ⟨l,B,hr,or_iff_not_imp_left.mpr ?_⟩
  intro h K
  have hno : ¬BareAccess l (depth l K) :=
    fun ha => h ⟨_,hr.1.trans (depth_large hr.1).le,ha⟩
  unfold BareAccess at hno
  push Not at hno
  obtain ⟨M,hM⟩ := hno
  intro D
  obtain ⟨p,hp,ha,hf⟩ := find_shortfall hn hr (max D M) K
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
  exact ⟨p,h1,ha,hM p h2 ha,hf (hM p h2 ha)⟩

#print axioms source_alternatives

