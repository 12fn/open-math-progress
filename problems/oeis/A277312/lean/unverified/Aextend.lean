import Aupperrain
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma mass_regular {P : ℕ → ℕ → Prop} (h : Regular P) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ P (scale p) p) :
    mass s ≤ ∑' p, badWeight P p := by
  classical
  refine le_trans ?_ (h.summable.sum_le_tsum s fun p _ => by
    unfold badWeight; split <;> positivity)
  apply sum_le_sum
  intro p hp
  rw [badWeight,if_pos (hs p hp)]

def Beyond (B p : ℕ) :=
  (B+2)^2 < p ∧ p.Prime ∧ ∀ k < p^2, k - carmichael k = p → Band 0 B 0 p k

open scoped Classical in
noncomputable def cleanBlock (B T : ℕ) := (oddBlock T).filter (Beyond B)

lemma cleanBlock_large (B : ℕ) (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)+D < mass (cleanBlock B T) := by
  classical
  have h : Regular (fun _ p => Beyond B p) := band_regular 0 B 0 ((B+2)^2)
  let E := ∑' p, badWeight (fun _ p => Beyond B p) p
  filter_upwards [oddBlock_large (D+E),eventually_ge_atTop 1] with T ht h1
  have he : mass (cleanBlock B T) + mass ((oddBlock T).filter fun p => ¬Beyond B p) =
      mass (oddBlock T) := sum_filter_add_sum_filter_not ..
  have he' : mass ((oddBlock T).filter fun p => ¬Beyond B p) ≤ E := by
    apply mass_regular h
    intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    exact ⟨(oddBlock_mem h1 hm).1,hn⟩
  linarith only [he,he',ht]

lemma target_card {n : ℕ} (hn : 2 ≤ n) :
    ((palette n).card:ℝ)*target n ≤ 3/4*(cutoff n:ℝ) := by
  have h2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have h1 : (1:ℝ) ≤ 20*Real.log n := by linarith [Real.log_two_gt_d9]
  have h : target n ≤ 3/4*(n:ℝ) := by
    unfold target
    nlinarith [Real.log_nonneg h1,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  rw [palette_card,cutoff,Nat.cast_mul,← mul_assoc,mul_comm _ (target n)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem more_independent (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ cutoff n ∧ Beyond B p) ∧ target n < mass S := by
  classical
  obtain ⟨D,hD⟩ := small_rain
  filter_upwards [cutoff_top.eventually (cleanBlock_large B D),big_top]
    with n hh hn
  let s := cleanBlock B (cutoff n)
  let C := palette n
  have hn' := hn.1
  have ht : 1 ≤ cutoff n := Nat.mul_pos (by omega : 0 < n) (by positivity)
  have hs (p : ℕ) (hp : p ∈ s) := oddBlock_mem ht (mem_filter.mp hp).1
  obtain ⟨F,hF,hsub,hcov⟩ := greedy C ⟨0,mem_range.mpr (by positivity)⟩ s
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  by_contra! hc
  have hm (i : ℕ) (hi : i ∈ C) : mass (F i) ≤ target n :=
    hc _ (hsub i hi).2 (fun p hp => ⟨(hs p ((hsub i hi).1 hp)).2.2,
      (mem_filter.mp ((hsub i hi).1 hp)).2⟩)
  have h1 : mass (C.biUnion F) ≤ 3/4*(cutoff n:ℝ) := by
    refine (mass_biUnion_le C F).trans ((sum_le_sum hm).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact target_card hn'
  have h2 : mass (s \ C.biUnion F) ≤ D+(cutoff n:ℝ)/8 := by
    apply hD n hn F ⟨hF,hm⟩
    intro p hp
    obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hs p hp).1,(hs p hp).2.2,hcov p hp hout⟩
  have h3 : s ⊆ C.biUnion F ∪ (s \ C.biUnion F) := by
    intro p hp
    by_cases h : p ∈ C.biUnion F
    · exact mem_union_left _ h
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  apply hh.not_ge
  refine (mass_mono h3).trans ((mass_union_le ..).trans ?_)
  linarith only [h1,h2,Nat.cast_nonneg (α:=ℝ) (cutoff n)]

#print axioms more_independent
