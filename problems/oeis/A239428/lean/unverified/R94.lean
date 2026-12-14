import R93
namespace A239428.Valley
open Triple (order)
open OMA.S_oeis_a239428
open Finset Filter
open scoped Classical

theorem outside {A : ℝ} {n : ℕ} (hn : 1 < n) (hc : a n ≤ 1) (hr : n ∉ rareSet A) :
    ∀ d ∈ Icc 1 (len (level n)),
      A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  have h₁ : 2^(level n) ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : n-1 < 2^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hh : order (2^level n)=level n := Nat.log_pow (by decide) _
  intro d hd
  by_contra! h
  apply hr
  simp only [rareSet,Set.mem_ofPred_eq]
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hc,d,(mem_Icc.mp hd).1,?_,?_⟩
  · rw [hh]
    exact (mem_Icc.mp hd).2
  · rw [hh]
    exact lt_trans (by exact_mod_cast (show 2^level n < n by omega)) h

theorem reciprocal_alternative {A : ℝ} (ha : 0 < A) :
    ∃ D : Set ℕ, (∀ p : ℕ, Summable (D.indicator fun n => (level n:ℝ)^p / n)) ∧
      (∀ n ∈ D, a n ≤ 1) ∧ ∀ n > 1, n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (level n)),
        A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  refine ⟨rareSet A,weighted_summable ha,?_,fun _ hn hr hc => outside hn hc hr⟩
  intro n hn
  simp only [rareSet,Set.mem_ofPred_eq] at hn
  exact (mem_filter.mp hn).2.1

theorem if_windows {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∃ d ∈ Icc 1 (len (level n)),
      (n:ℝ) < A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card) (p : ℕ) :
    Summable ({n : ℕ | a n ≤ 1}.indicator fun n => (level n:ℝ)^p / n) := by
  apply Summable.of_norm_bounded_eventually_nat (weighted_summable ha p)
  filter_upwards [h,eventually_gt_atTop 1] with n hw hn
  by_cases hc : a n ≤ 1
  · obtain ⟨d,hd,hg⟩ := hw
    have hr : n ∈ rareSet A := by
      by_contra he
      exact hg.not_ge (outside hn hc he d hd)
    rw [Set.indicator_of_mem (show n ∈ {j | a j ≤ 1} from hc),Set.indicator_of_mem hr,
      Real.norm_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem (show n ∉ {j | a j ≤ 1} from hc),norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
end A239428.Valley
#print axioms A239428.Valley.if_windows
