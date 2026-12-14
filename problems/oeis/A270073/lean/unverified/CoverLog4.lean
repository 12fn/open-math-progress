import CoverWeight4
namespace FourSquareRefinement.Sieve
open Finset BoxCount
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

open Real

lemma gap_log (hp : p%4=3) (hy : 2≤Y) (ht : Y≤top p) (h : ∀ q ∈ factors p, Y<q) :
    4*log Y≤3*log (top p)+127 := by
  have hh := Weight.split_interval (s:=factors p) hy ht (fun q hq =>
    ⟨(factor_iff.mp hq).1.1,(factor_iff.mp hq).1.2.1,h q hq,(factor_iff.mp hq).2⟩)
  have hn : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply le_of_mul_le_mul_left _ hn
  linarith only [weight_lower hp hy h,factor_sum p,mul_le_mul_of_nonneg_left hh hn.le]

lemma lower_prime (hp : p%8=7) (he : Eligible p q) : 5≤q := by
  obtain ⟨hq,hs,hn⟩ := he
  by_contra! h
  have ht := hq.two_le
  interval_cases q
  · exact hn (by simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp))
  · rw [ZMod.exists_sq_eq_neg_one_iff] at hs; omega
  exact (by decide : ¬Nat.Prime 4) hq

lemma min_log (hp : p%8=7) :
    ∃ q, Eligible p q ∧ 4*log q≤3*log p+129 := by
  have hp' := (Fact.out : p.Prime).pos
  have hv := grid_lower (p:=p) (by omega)
  have hs : (factors p).Nonempty := by
    by_contra! h
    rw [h,sum_empty,mul_zero] at hv
    exact (not_le.mpr (by exact_mod_cast hp' : (0:ℝ)<p)) hv
  let q := (factors p).min' hs
  have hq : q ∈ factors p := min'_mem _ hs
  obtain ⟨he,ht⟩ := factor_iff.mp hq
  have hu := lower_prime hp he
  have hh : ∀ k ∈ factors p, q-1<k := fun k hk =>
    lt_of_lt_of_le (by omega : q-1<q) (min'_le _ _ hk)
  have h₁ := gap_log (p:=p) (by omega) (by omega : 2≤q-1) (by omega) hh
  have h₂ : log (top p) ≤ log p+1/6 := by
    have hy : 0<(top p:ℝ) := by exact_mod_cast (show 0<top p by omega)
    have hl : (top p:ℝ) ≤ (7/6)*p := by
      have hz : 6*(top p:ℝ)≤7*p := by exact_mod_cast (show 6*top p≤7*p by unfold top; omega)
      linarith
    have hv := log_le_log hy hl
    rw [log_mul (by norm_num) (by positivity)] at hv
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7/6)]
  have h₃ : log q ≤ log ((q-1:ℕ):ℝ)+1/4 := by
    have hl : (q:ℝ) ≤ (5/4)*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      linarith [show (5:ℝ)≤q by exact_mod_cast hu]
    have hv := log_le_log (by positivity) hl
    rw [log_mul (by norm_num) (by exact_mod_cast (show q-1≠0 by omega))] at hv
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  exact ⟨q,he,by linarith⟩


end FourSquareRefinement.Sieve
