import Bavoid
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma scale_top : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [eventually_gt_atTop (sizeR R)] with x hx
  by_contra! hc
  have := (scale_le x).trans (size_mono hc.le)
  omega

lemma adjacent_log {R : ℕ} (hr : 1 ≤ R) :
    Real.log (sizeR R) ≤ 32 * Real.log (sizeR (R-1)) := by
  rw [(log_sizes R).2,(log_sizes (R-1)).2,level_prev hr,Nat.cast_pow,Real.log_pow]
  unfold exponentR
  rw [Nat.sub_add_cancel hr]
  push_cast
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  nlinarith [log_nat_nonneg (levelR (R-1))]

lemma early_bound {R : ℕ} (hr : High R) :
    Real.log (sizeR R) * sizeR (R-2) ≤ sizeR (R-1) := by
  have h := hr.hr
  have h1 : Real.log (sizeR R) ≤ levelR R := by
    linarith [hr.hu,log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) ?_
  have h2 : levelR (R-2) ≤ levelR (R-1) := by
    rw [level_prev (by omega : 1 ≤ R-1),Nat.sub_sub]
    exact Nat.le_self_pow (by decide) _
  have h3 : levelR R * sizeR (R-2) ≤ sizeR (R-1) := by
    rw [level_prev (by omega : 1 ≤ R),sizeR,sizeR]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega)
      (by unfold exponentR; omega)
  exact_mod_cast h3

def gapPrime (k : ℕ) := k - carmichael k

def witnesses (x : ℕ) := (Icc 1 (2*x)).filter fun k =>
  Nat.Prime (gapPrime k) ∧ gapPrime k ≤ x ∧ k < gapPrime k ^ 2

lemma mem_witnesses {x k : ℕ} (h : k ∈ witnesses x) :
    1 ≤ k ∧ Nat.Prime (gapPrime k) ∧ gapPrime k ≤ x ∧ k < gapPrime k ^ 2 ∧
    k ≤ 2 * gapPrime k := by
  obtain ⟨hm,hp,hx,hk⟩ := mem_filter.mp h
  refine ⟨(mem_Icc.mp hm).1,hp,hx,hk,?_⟩
  by_cases hc : 2 < gapPrime k
  · obtain ⟨_,ho,hs,hn⟩ := witness_shape hp (by omega) hk rfl
    have h1 := two_lam_lt (by omega) ho hs hn
    unfold gapPrime at *
    omega
  have := hp.two_le
  rw [show gapPrime k = 2 by omega] at hk ⊢
  omega

lemma cover_witnesses {x R : ℕ} (hx : scale x = R) (hr : Ready R) (hr' : Ready (R-1)) :
    witnesses x ⊆ (avoidK ∅ R (2*x) ∪ avoidK ∅ (R-1) (sizeR (R-1))) ∪ Icc 1 (sizeR (R-2)) := by
  intro k hk
  obtain ⟨h1,hp,hx',hk',h2⟩ := mem_witnesses hk
  let p := gapPrime k
  have hY : 2*x ≤ sizeR R := hx ▸ scale_le x
  have hs : scale p ≤ R := Nat.find_min' (find_scale p) ((Nat.mul_le_mul_left 2 hx').trans hY)
  by_cases he : scale p = R
  · exact mem_union_left _ (mem_union_left _ (avoidK_mem hr.toHigh he hp
      (Nat.mul_le_mul_left _ hx') hY hk' rfl (by simp)))
  have hs' : 2*p ≤ sizeR (R-1) := (scale_le p).trans (size_mono (by omega))
  by_cases he' : scale p = R-1
  · exact mem_union_left _ (mem_union_right _ (avoidK_mem hr'.toHigh he' hp
      hs' le_rfl hk' rfl (by simp)))
  exact mem_union_right _ (mem_Icc.mpr
    ⟨h1,h2.trans ((scale_le p).trans (size_mono (by omega)))⟩)

#print axioms cover_witnesses
#print axioms early_bound
