import Ainterp
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def EligibleSet (T : ℕ) (S : Finset ℕ) := Independent S ∧ ∀ p ∈ S, scale p ≤ T

lemma best_exists (T : ℕ) :
    ∃ S : Finset ℕ, EligibleSet T S ∧ ∀ s : Finset ℕ, EligibleSet T s → mass s ≤ mass S := by
  classical
  let F := (Nat.primesLE (sizeR T)).powerset.filter (EligibleSet T)
  have h : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => by simp at h,fun _ h => by simp at h⟩⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image F mass h
  exact ⟨S,(mem_filter.mp hS).2,fun s hs =>
    hm s (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.bounded hs.2),hs⟩)⟩

noncomputable def best (T : ℕ) := mass (best_exists T).choose

lemma best_lower (C : ℝ) : ∀ᶠ T : ℕ in atTop, back T + C < best T := by
  filter_upwards [lower_uniform C] with T ht
  obtain ⟨S,hi,h,hm⟩ := ht
  exact hm.trans_le ((best_exists T).choose_spec.2 S ⟨hi,h⟩)

lemma best_upper (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, best T ≤ front T - C := by
  filter_upwards [upper_shift hf C] with T ht
  have h := (best_exists T).choose_spec.1
  exact ht _ h.1 h.2

theorem best_limit (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    Tendsto (fun T : ℕ => best T / Real.log T) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity)
  filter_upwards [best_lower 0,best_upper hf 0,ht.eventually h,
    ht.eventually (eventually_gt_atTop 1)] with T hl hu hh hT
  have hp := Real.log_pos hT
  have hp' : 0 < Real.log T := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_pos hp,abs_of_pos hp'] at hh
  unfold back at hl
  unfold front at hu
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp',div_lt_iff₀ hp']
  constructor <;> nlinarith [Real.log_le_sub_one_of_pos hp]

theorem main_of_best
    (h : ∃ D : ℝ, ∃ᶠ T : ℕ in atTop, front T - D < best T) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  obtain ⟨D,hD⟩ := h
  apply main_of_shift
  refine ⟨D,hD.mono (fun T h => ?_)⟩
  have ha := (best_exists T).choose_spec.1
  exact ⟨_,ha.1,ha.2,h⟩

#print axioms best_limit
#print axioms main_of_best
