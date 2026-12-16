import RunSum
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {M : ℕ} {C' : ℝ}

lemma tail_run (hn : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ T ≥ 2, ∀ i ≥ T, 0 < rise l i →
      RunRise l i ∧ M < joint i ∧ M < priorPrime i ∧ B^l < joint i := by
  let U := max B M
  have hu : B ≤ U := le_max_left _ _
  have hm : M ≤ U := le_max_right _ _
  have hc := hr.2.2.1 U hu
  obtain ⟨T,ht,hf⟩ := tail_joint hn (max (joint 2) (U^l))
  refine ⟨T,by omega,fun i hi hg => ?_⟩
  obtain ⟨hne,hbig⟩ := max_lt_iff.mp (hf i hi)
  have hhi := hc.1.trans_lt hbig
  have h := rise_at hr (by omega : 2 ≤ i) (hu.trans hhi.le) hne.ne' hg
  refine ⟨h,hm.trans_lt hhi,?_,(Nat.pow_le_pow_left hu _).trans_lt hbig⟩
  obtain ⟨hq,hp,_,_⟩ := back_pair h.index h.late
  by_contra! hle
  have hh := hc.2 _ hq.1 _ hq.2.1 hq.2.2.1 (hle.trans hm)
  have hx := (a_odd_and_ge_35 hp.1).2
  exact hbig.not_ge ((Nat.le_of_dvd (by omega) hp.2.2.1).trans hh)

lemma level_escape (hn : ¬Perm) (hl : 2 ≤ l) (T : ℕ) (C : ℝ) :
    ∃ N ≥ T, C < height (level l N) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (C - height 2))
  have hm' : 0 < m := by exact_mod_cast (Real.exp_pos _).trans hm
  have hh : C < height (2^m) := by
    rw [height_power (by decide : 1 < 2) hm']
    have := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < m)).mpr hm
    linarith
  obtain ⟨L,_,ht⟩ := tail_joint hn (2^m)
  exact ⟨max L T,le_max_right _ _,hh.trans_le (height_mono
    (one_lt_pow₀ (by decide : 1 < 2) hm'.ne')
    ((ht _ (le_max_left _ _)).le.trans (joint_le_level hl _)))⟩

theorem run_contradiction (hn : ¬Perm) (hr : Regime l B) (hm : 4*l ≤ m)
    (hh : HighBudget l m K M) (hc : PartnerBound (runDepth l K) m C') : False := by
  let A := max M (B^(runDepth l K))
  have hh' : HighBudget l m K A := fun i hi hq =>
    hh i hi ((le_max_left _ _).trans_lt hq)
  obtain ⟨T,hT,ht⟩ := tail_run hn hr A
  obtain ⟨N,hN,he⟩ := level_escape hn hr.1 T
    (height (level l 0) + (∑ i ∈ Finset.range T, rise l i) + C')
  obtain ⟨P,Y,hb⟩ := make_run_budget hr (le_max_right _ _) hh' N
  let S := (Finset.range N).filter (fun i => ¬i < T)
  have hlate := hb.net hr hm hc (S.filter (fun i => 0 < rise l i)) (by
    intro i hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,ht'⟩ := Finset.mem_filter.mp hi
    obtain ⟨h1,h2⟩ := ht i (le_of_not_gt ht') hg
    exact ⟨h1,Finset.mem_range.mp hi,h2⟩)
  rw [Finset.sum_filter_of_ne (fun i (_ : i ∈ S) (h : rise l i ≠ 0) =>
    lt_of_le_of_ne (rise_nonneg _ _) (Ne.symm h))] at hlate
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < T) ⊆ Finset.range T from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => rise_nonneg l i)
  have hs := level_telescope l N
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < T) (rise l)] at hs
  unfold S at hlate
  linarith

#print axioms run_contradiction


def HeavyProgressions (l m K : ℕ) : Prop :=
  ∀ D b, ∃ p > D, p.Prime ∧ ∃ Y, p^(2*m+1) < Y^m ∧ Y ≤ p^l ∧ p ∣ Y ∧
    (Y-32).Prime ∧ ClearTo b p Y ∧
      K * (dirty (runDepth l K) p Y).card < (hotSet m p Y).card

def WidePartners (e m : ℕ) : Prop :=
  ∀ (D : ℕ) (C : ℝ), ∃ (P : Finset ℕ) (Q R : ℕ → ℕ),
    (∀ p ∈ P, D < p ∧ PartnerTest e m p (Q p) (R p)) ∧
    C < ∑ p ∈ P, (height (R p) - height p)

lemma high_progressions (hn : ¬Perm) (hr : Regime l B)
    (hh : ∀ M, ¬HighBudget l m K M) : HeavyProgressions l m K := by
  intro D b
  obtain ⟨L,hL⟩ := small_factor_bound hn b
  have h := hh (max D (max L B))
  unfold HighBudget at h
  push Not at h
  obtain ⟨i,hi,hp,ht⟩ := h
  have hs := joint_spec hi
  have hq := hr.2.2.1 _ (by omega : B ≤ joint i)
  have hx := hq.2 _ hi _ hs.2.1 hs.2.2.1 le_rfl
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht)
  obtain ⟨hy,_,_,hyt⟩ := Finset.mem_filter.mp hy
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  exact ⟨joint i,by omega,hs.2.1,a (i+1),hyt.trans_le (Nat.pow_le_pow_left hle _),
    hx,hs.2.2.2,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _)),
    clear_departure hL hi hs.2.1 hs.2.2.1 (by omega),ht⟩

lemma PartnerTest.gap (hm : 1 ≤ m) (h : PartnerTest e m p q r) :
    height r - height p ≤ logStep m := by
  obtain ⟨hp,_,hr,_,_,_,_,_,_,hpow,_⟩ := h
  have hh := height_mono (one_lt_pow₀ hr.one_lt (by omega : m ≠ 0)) hpow
  rw [height_power hr.one_lt hm,height_power hp.one_lt (by omega),
    Nat.cast_add,Nat.cast_one] at hh
  unfold logStep
  linarith


lemma wide_of_unbounded (hm : 1 ≤ m) (h : ∀ C, ¬PartnerBound e m C) :
    WidePartners e m := by
  intro D C
  have hh := h (C + ((D+1 : ℕ) : ℝ) * logStep m)
  unfold PartnerBound at hh
  push Not at hh
  obtain ⟨P,Q,R,hp,hbig⟩ := hh
  let T := P.filter (fun p => ¬D < p)
  have hsmall : ∑ p ∈ T, (height (R p) - height p) ≤ ((D+1 : ℕ) : ℝ) * logStep m := by
    have hsub : T ⊆ Finset.range (D+1) := by
      intro p hm
      have := (Finset.mem_filter.mp hm).2
      exact Finset.mem_range.mpr (by omega)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (logStep_pos hm).le)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun p ht => (hp _ (Finset.mem_filter.mp ht).1).gap hm)
  refine ⟨P.filter (fun p => D < p),Q,R,fun p h =>
    ⟨(Finset.mem_filter.mp h).2,hp _ (Finset.mem_filter.mp h).1⟩,?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => D < p)
    (fun p => height (R p) - height p)] at hbig
  unfold T at hsmall
  linarith

theorem weighted_alternatives (hn : ¬Perm) :
    ∃ l B, Regime l B ∧ ∀ m ≥ 4*l, ∀ K,
      HeavyProgressions l m K ∨ WidePartners (runDepth l K) m := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  refine ⟨l,B,hr,fun m hm K => ?_⟩
  by_cases h : ∀ M, ¬HighBudget l m K M
  · exact Or.inl (high_progressions hn hr h)
  push Not at h
  obtain ⟨M,hM⟩ := h
  exact Or.inr (wide_of_unbounded (by have := hr.1; omega : 1 ≤ m)
    (fun _ => run_contradiction hn hr hm hM))

#print axioms weighted_alternatives

