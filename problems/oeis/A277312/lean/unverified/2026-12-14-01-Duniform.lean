import Dhorizon
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma sector_scale {p n T : ℕ} (hp : p ∈ sector n T) :
    p.Prime ∧ scale p ∈ Icc (n+1) T := by
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpr,hs⟩ := toBlock_mem.mp h
  exact ⟨hpr,mem_Icc.mpr ⟨lt_of_not_ge (fun hg => h' (toBlock_mem.mpr ⟨hpr,hg⟩)),hs⟩⟩

lemma sector_huge {p n T : ℕ} (hp : p ∈ sector n T) (ht : T ≤ n^2) :
    T^10 < p := by
  have ha := sector_scale hp
  have hh : p ∈ sector n (n^2) :=
    Finset.mem_sdiff.mpr ⟨toBlock_mem.mpr ⟨ha.1,(mem_Icc.mp ha.2).2.trans ht⟩,
      (Finset.mem_sdiff.mp hp).2⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_left ht _) (sector_big hh).2.1

lemma sector_not_under {n T : ℕ} {b : ℝ} (hu : Horizon n T b)
    (ht : T ≤ n^2) (hm : 5 * (T:ℝ) ≤ 8 * mass (sector n T)) :
    ¬ Under T (sector n T) := by
  classical
  intro hc
  let P := fun p : ℕ => ∃ k < p^2, k - carmichael k = p
  let V := (sector n T).filter P
  let U := (sector n T).filter (fun p => ¬ P p)
  have hi : Independent U := fun p hp =>
    ⟨(sector_scale (mem_filter.mp hp).1).1,fun hh => ((mem_filter.mp hp).2 hh).elim⟩
  have hU := hc U (filter_subset _ _) hi
  have hV : 5000 * mass V ≤ 3010 * T := by
    have hw : ∀ p, ∃ k, p ∈ V → k < p^2 ∧ k - carmichael k = p := by
      intro p
      by_cases h : p ∈ V
      · obtain ⟨k,hk,he⟩ := (mem_filter.mp h).2
        exact ⟨k,fun _ => ⟨hk,he⟩⟩
      · exact ⟨0,fun hp => (h hp).elim⟩
    choose w hw using hw
    refine labeled_bound hu (w:=w) ?_ (hc.sub (filter_subset _ _))
      (fun p hp => (sector_scale (mem_filter.mp hp).1).2)
    intro p hp
    have hj := (mem_filter.mp hp).1
    obtain ⟨hpr,hs⟩ := sector_scale hj
    exact ⟨hpr,sector_huge hj ht,le_trans (Nat.le_add_left ..) (mem_Icc.mp hs).1,hw p hp⟩
  have he : mass V + mass U = mass (sector n T) := sum_filter_add_sum_filter_not ..
  linarith only [hU,hV,he,hm,Real.add_one_le_exp (mass U),Nat.cast_nonneg (α:=ℝ) T]

lemma sector_lower_uniform :
    ∀ᶠ T : ℕ in atTop, ∃ S ⊆ sector (T/16) T, Independent S ∧
      Real.log T - Real.log 256 < mass S := by
  filter_upwards [horizon_large,toBlock_mass,
    (Nat.tendsto_div_const_atTop (by decide : 16 ≠ 0)).eventually toBlock_mass]
    with T hu hT hn
  let n := T/16
  have hn' : 1000 ≤ n := hu.large
  have ht : T ≤ n^2 := by
    have hh : T ≤ 32 * n := by unfold n; omega
    nlinarith
  have hs : mass (sector n T) + mass (toBlock n) = mass (toBlock T) := by
    apply sum_sdiff
    intro p hp
    obtain ⟨hpr,hsc⟩ := toBlock_mem.mp hp
    exact toBlock_mem.mpr ⟨hpr,hsc.trans hu.nt⟩
  have hn16 : 16 * (n:ℝ) ≤ T := by exact_mod_cast (show 16*n ≤ T by unfold n; omega)
  have h : ¬ Under T (sector n T) :=
    sector_not_under hu ht (by linarith only [hs,hT.1,hn.2,hn16])
  unfold Under at h
  push Not at h
  obtain ⟨S,hS,hi,hh⟩ := h
  refine ⟨S,hS,hi,Real.exp_lt_exp.mp ?_⟩
  have ht0 : 0 < T := by have := hu.nt; omega
  rwa [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by norm_num)]

theorem uniform_tail_lower :
    ∀ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, TailSet T S ∧
      Real.log T - Real.log 256 < mass S := by
  filter_upwards [sector_lower_uniform,horizon_large] with T hs hu
  obtain ⟨S,hS,hi,hh⟩ := hs
  refine ⟨S,⟨hi,fun p hp => ⟨(mem_Icc.mp (sector_scale (hS hp)).2).2,?_⟩⟩,hh⟩
  have ht : T ≤ (T/16)^2 := by
    have hn := hu.large
    have h : T ≤ 32 * (T/16) := by omega
    nlinarith
  exact lt_of_le_of_lt ((Nat.sqrt_le_self T).trans (Nat.le_self_pow (by decide) _))
    (sector_huge (hS hp) ht)
#print axioms uniform_tail_lower
end OMA.A277312
