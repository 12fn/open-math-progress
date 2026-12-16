import SmallSpike
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}

def TinySpike (l p i : ℕ) : Prop := TinyGain i ∧ origin i = p ∧ Spike l p i

def RootDeficit (l b n p : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, TinySpike l p i) ∧
    rootCredit b n p < 2 * (Real.log l + ∑ i ∈ S, gain i)

lemma root_budget (hr : Regime l B) (hb : B^(depth l 1) < p)
    (hp : p.Prime) (hno : ¬RootDeficit l b n p)
    (S : Finset ℕ) (hh : ∀ i ∈ S, Billable i ∧ rootSource i = p) :
    2 * ∑ i ∈ S, gain i ≤ rootCredit b n p := by
  classical
  have hl := hr.1
  have hbp := (Nat.le_self_pow (by have := depth_large (K := 1) hl; omega :
    depth l 1 ≠ 0) B).trans hb.le
  have ht (i : ℕ) (hi : i ∈ S.filter TinyGain) : TinySpike l p i := by
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨⟨hi4,hg,hn⟩,he⟩ := hh i hi
    unfold rootSource at he
    rw [if_pos ht] at he
    have hlow := ht.prime (by omega) hg
    subst p
    exact ⟨ht,rfl,spike_of_unpaid hr hi4 hg hb hlow (hn hlow)⟩
  have hs : 2 * (Real.log l + ∑ i ∈ S.filter TinyGain, gain i) ≤ rootCredit b n p :=
    le_of_not_gt (fun ha => hno ⟨_,ht,ha⟩)
  have ho := total_gain_on_prime (S.filter (fun i => ¬TinyGain i)) hp
    (Nat.le_self_pow (by omega : l ≠ 0) p) (by
      intro i hi
      obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
      obtain ⟨⟨hi4,hg,_⟩,he⟩ := hh i hi
      unfold rootSource at he
      rw [if_neg ht] at he
      have hd : p ∣ a i := he ▸ Nat.minFac_dvd _
      exact ⟨by omega,hd,(hr.2.2.1 p hbp).2 i (by omega) _ hp hd le_rfl,hg⟩)
  rw [height_power hp.one_lt (by omega)] at ho
  rw [← Finset.sum_filter_add_sum_filter_not S TinyGain gain]
  linarith

lemma root_budget_sum (hr : Regime l B) (hn : 2 ≤ n) (hs : Sealed b D)
    (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, Billable i ∧ D < rootSource i ∧ B^(depth l 1) < rootSource i ∧
      ¬RootDeficit l b n (rootSource i)) :
    2 * ∑ i ∈ S, gain i ≤ ∑ k ∈ Finset.range (N+1), loss k := by
  classical
  let P := S.image rootSource
  have hu (p : ℕ) (hp : p ∈ P) :
      ActiveRoot N p ∧ D < p ∧ B^(depth l 1) < p ∧ ¬RootDeficit l b n p := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨hi4,hg,_⟩,ht⟩ := hh i hi
    exact ⟨rootSource_active hi4 hg (Finset.mem_range.mp (hS hi)),ht⟩
  apply le_trans _ (root_total_loss hn hs P (N := N) (fun p hp =>
    ⟨(hu p hp).1,(hu p hp).2.1⟩))
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := P) (g := rootSource)
    (fun i hi => Finset.mem_image_of_mem rootSource hi) gain,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨ha,_,hb,hno⟩ := hu p hp
  exact root_budget hr hb ha.1 hno _ (fun i hi =>
    ⟨(hh i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)

#print axioms root_budget_sum


lemma root_all_gains (hr : Regime l B) (hn : 2 ≤ n) (hs : Sealed b D)
    (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hh : ∀ i ∈ S, 4 ≤ i ∧ D < rootSource i ∧ B^(depth l 1) < rootSource i ∧
      (0 < gain i → ¬RootDeficit l b n (rootSource i))) :
    ∑ i ∈ S, gain i ≤ ∑ k ∈ Finset.range (N+1), loss k := by
  classical
  let T := S.filter (fun i => 0 < gain i)
  let P := fun i => LowPrime i ∧ Paid i
  have hsub : T ⊆ Finset.range N := (Finset.filter_subset _ _).trans hS
  have hp := total_prime_gains (T.filter P) ((Finset.filter_subset _ _).trans hsub) (by
    intro i hi
    obtain ⟨hi,hlow,hpaid⟩ := Finset.mem_filter.mp hi
    have hi4 := (hh _ (Finset.mem_filter.mp hi).1).1
    exact ⟨by omega,hlow.1,hpaid⟩)
  have ho := root_budget_sum hr hn hs (T.filter (fun i => ¬P i))
      ((Finset.filter_subset _ _).trans hsub) (by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi4,h,hb,hn⟩ := hh i hi
    exact ⟨⟨hi4,hg,fun h1 h2 => hp ⟨h1,h2⟩⟩,h,hb,hn hg⟩)
  have ht : ∑ i ∈ T, gain i = ∑ i ∈ S, gain i :=
    Finset.sum_filter_of_ne (fun i _ hh => lt_of_le_of_ne (gain_nonneg _) (Ne.symm hh))
  rw [← ht,← Finset.sum_filter_add_sum_filter_not T P gain]
  linarith

lemma find_root_deficit (hn : ¬Perm) (hr : Regime l B) (hn' : 2 ≤ n) (b M : ℕ) :
    ∃ p > M, (∃ N, ActiveRoot N p) ∧ RootDeficit l b n p := by
  classical
  obtain ⟨D,hs⟩ := seal_exists hn b
  obtain ⟨T,hT,hf⟩ := tail_origin hn (max (max D M) (B^(depth l 1)))
  obtain ⟨N,hN,hc⟩ := escapes_height hn T (height (adjusted 0) +
    (∑ i ∈ Finset.range T, gain i) + Real.log l)
  by_contra hno
  have hh (i : ℕ) (hi : T ≤ i) : 4 ≤ i ∧ D < rootSource i ∧ B^(depth l 1) < rootSource i ∧
      (0 < gain i → ¬RootDeficit l b n (rootSource i)) := by
    have hgt : max (max D M) (B^(depth l 1)) < rootSource i := by
      unfold rootSource
      split
      · exact (hf i hi).1
      exact (hf i hi).2
    refine ⟨by omega,by omega,by omega,fun hg hbad => ?_⟩
    exact hno ⟨_,by omega,⟨i+1,rootSource_active (by omega) hg (Nat.lt_succ_self i)⟩,hbad⟩
  have hlate := root_all_gains hr hn' hs ((Finset.range N).filter (fun i => ¬i < T))
    (Finset.filter_subset _ _) (fun i hi => hh i (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < T) ⊆ Finset.range T from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => gain_nonneg i)
  have hb := (max_lt_iff.mp (hf _ hN).2).2
  have hend := gain_cap hr (by omega : 3 ≤ N)
    ((Nat.le_self_pow (by have := depth_large (K := 1) hr.1; omega :
      depth l 1 ≠ 0) _).trans hb.le)
  have ht := height_telescope (N+1)
  rw [Finset.sum_range_succ _ N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < T) gain] at ht
  linarith

#print axioms find_root_deficit

