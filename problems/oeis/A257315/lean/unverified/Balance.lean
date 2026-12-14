import Cheap
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

lemma gain_cap (hr : Regime l B) (hi : 3 ≤ i) (hb : B ≤ (a i).minFac) :
    gain i ≤ Real.log l := by
  obtain ⟨hl,hB,hc,_⟩ := hr
  by_cases hg : 0 < gain i
  · have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    have hp := Nat.minFac_prime (by omega : a i ≠ 1)
    have hd := Nat.minFac_dvd (a i)
    have h1 := height_mono (by omega : 1 < a (i+1))
      ((hc _ hb).2 _ (by omega : 2 ≤ i) _ hp hd le_rfl)
    have h2 := height_mono hp.one_lt
      ((Nat.le_of_dvd (by omega) hd).trans (adjusted_bounds hi).1)
    rw [height_power hp.one_lt (by omega)] at h1
    rw [(gain_spec hi hg).2.2]
    linarith
  exact (not_lt.mp hg).trans (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l)))

def RegularAt (l B i : ℕ) : Prop :=
  3 ≤ i ∧ B^(l*2*l^2) < (a i).minFac ∧
    (0 < gain i → (if (a i).Prime ∧ a (i+1) < a i^2 then Paid i
      else Stain (l*2*l^2) (a i).minFac))

lemma RegularAt.large (hr : Regime l B) (hi : RegularAt l B i) :
    B ≤ (a i).minFac :=
  (Nat.le_self_pow (by have := energy_exponent hr.1; omega : l*2*l^2 ≠ 0) _).trans hi.2.1.le

lemma late_balance (hr : Regime l B)
    (S : Finset ℕ) (hs : S ⊆ Finset.range N) (h : ∀ i ∈ S, RegularAt l B i) :
    ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N+1), loss i := by
  let T := S.filter (fun i => 0 < gain i)
  let P := fun i => (a i).Prime ∧ a (i+1) < a i^2
  have hsub : T ⊆ Finset.range N := (Finset.filter_subset _ _).trans hs
  have hp := total_prime_gains (T.filter P) ((Finset.filter_subset _ _).trans hsub) (by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have hhi := h i hi
    have ha := hhi.2.2 hg
    rw [if_pos hp] at ha
    exact ⟨hhi.1,hp.1,ha⟩)
  have ho := total_square_gains hr.1 hr.2.1 hr.2.2.1 (T.filter (fun i => ¬P i))
    ((Finset.filter_subset _ _).trans (hsub.trans (Finset.range_mono (Nat.le_succ N)))) (by
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have hhi := h i hi
    have ha := hhi.2.2 hg
    rw [if_neg hp] at ha
    exact ⟨hhi.1,hg,hp,hhi.large hr,hhi.2.1.le,ha⟩)
  have ht : ∑ i ∈ T, gain i = ∑ i ∈ S, gain i :=
    Finset.sum_filter_of_ne (fun i _ hh => lt_of_le_of_ne (gain_nonneg _) (Ne.symm hh))
  rw [← ht,← Finset.sum_filter_add_sum_filter_not T P gain]
  linarith


lemma regular_height (hr : Regime l B) (hh : ∀ i ≥ K, RegularAt l B i) (hN : K ≤ N) :
    height (adjusted (N+1)) ≤ height (adjusted 0) +
      (∑ i ∈ Finset.range K, gain i) + Real.log l := by
  have hlate := late_balance hr ((Finset.range N).filter (fun i => ¬i < K))
    (Finset.filter_subset _ _) (fun i hi => hh i (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hearly := Finset.sum_le_sum_of_subset_of_nonneg
    (show (Finset.range N).filter (fun i => i < K) ⊆ Finset.range K from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ _ => gain_nonneg i)
  have hend := gain_cap hr (hh N hN).1 ((hh N hN).large hr)
  have ht := height_telescope (N+1)
  rw [Finset.sum_range_succ _ N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i < K) gain] at ht
  linarith

lemma escapes_height (hn : ¬Perm) (K : ℕ) (C : ℝ) :
    ∃ N ≥ K, C < height (adjusted (N+1)) := by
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
  exact hmin.le.trans ((Nat.minFac_le (by omega)).trans (adjusted_bounds (by omega)).1)

theorem no_regular_tail (hn : ¬Perm) (hr : Regime l B) (K : ℕ) :
    ¬∀ i ≥ K, RegularAt l B i := by
  intro hh
  obtain ⟨N,hN,hc⟩ := escapes_height hn K (height (adjusted 0) +
    (∑ i ∈ Finset.range K, gain i) + Real.log l)
  exact hc.not_ge (regular_height hr hh hN)


def FreeSquare (l p : ℕ) : Prop :=
  p.Prime ∧ ¬Stain (l*2*l^2) p ∧ ∃ i ≥ 3, (a i).minFac = p ∧
    0 < gain i ∧ p^2 ≤ a (i+1) ∧ a (i+1) ≤ p^l

lemma unbalanced_step (hn : ¬Perm) (hr : Regime l B) (D : ℕ) :
    ∃ p > D, FreeSquare l p ∨ CheapStep l p := by
  obtain ⟨N,hN,hf⟩ := tail hn (max D (B^(l*2*l^2)))
  have hx := no_regular_tail hn hr (N+1)
  push Not at hx
  obtain ⟨i,hi,hi'⟩ := hx
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hpr := Nat.minFac_prime (by omega : a i ≠ 1)
  have hh := hf i (by omega)
  obtain ⟨hd,hb⟩ := max_lt_iff.mp hh
  refine ⟨(a i).minFac,hd,?_⟩
  by_contra hno
  apply hi'
  have h3 : 3 ≤ i := by omega
  refine ⟨h3,hb,fun hg => ?_⟩
  split
  · rename_i h
    rw [h.1.minFac_eq] at hb hno
    exact paid_prime_gain hr.1 hr.2.1 hr.2.2.1 h3 hg h.1 h.2 hb
      (fun h => hno (Or.inr h))
  rename_i h
  by_contra hs
  have hbb := (Nat.le_self_pow (by have := energy_exponent hr.1; omega :
    l*2*l^2 ≠ 0) _).trans hb.le
  exact hno (Or.inl ⟨hpr,hs,i,h3,rfl,hg,(gain_other h3 hg h).1,
    (hr.2.2.1 _ hbb).2 _ (by omega) _ hpr (Nat.minFac_dvd _) le_rfl⟩)

lemma cheap_step_card (hl : 2 ≤ l) (hK : 2 * Real.log 2 ≤ K * logStep l)
    (h : CheapStep l q) :
    ∃ d c, 2 ≤ d ∧ d < c ∧ c < q ∧ (q*d-32).Prime ∧ (q*c-32).Prime ∧
      Clean (l*2*l^2) q (q*c) ∧ (earlierSet q d c).card < K := by
  obtain ⟨hp,_,i,hi,hai,d,c,hd,hdc,hcq,_,_,h1,h2,hcl,_,hh⟩ := h
  refine ⟨d,c,hd,hdc,hcq,h1,h2,hcl,?_⟩
  have hle := height_mono hp.one_lt (Nat.le_mul_of_pos_right q (by omega : 0 < d))
  have hle' := height_mono (hp.one_lt.trans_le (Nat.le_mul_of_pos_right q (by omega : 0 < c)))
    (show q*c ≤ q^2 by rw [pow_two]; exact Nat.mul_le_mul_left _ hcq.le)
  rw [height_power hp.one_lt (by decide : 1 ≤ 2),Nat.cast_ofNat] at hle'
  by_contra! hge
  have h := mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ (earlierSet q d c).card by
    exact_mod_cast hge) (logStep_pos (by omega : 1 ≤ l)).le
  linarith

theorem balance_alternatives (hn : ¬Perm) :
    ∃ l B K : ℕ, Regime l B ∧ 2 * Real.log 2 ≤ K * logStep l ∧
      ((∀ D, ∃ p > D, FreeSquare l p) ∨ (∀ D, ∃ q > D, CheapStep l q)) := by
  obtain ⟨l,B,hr⟩ := exists_regime hn
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * Real.log 2 / logStep l)
  refine ⟨l,B,K,hr,((div_lt_iff₀ (logStep_pos ((by decide : 1 ≤ 2).trans hr.1))).mp hK).le,?_⟩
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  obtain ⟨L,hL⟩ := h
  intro D
  obtain ⟨p,hp,hp'⟩ := unbalanced_step hn hr (max D L)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hp
  exact ⟨p,h1,hp'.resolve_left (hL p h2)⟩

#print axioms balance_alternatives

