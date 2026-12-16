import Adaptive
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (small_mono extend_small)
theorem sieve {l : ℝ} (hl : 0 < l) (n X B : ℕ) (h : log B ≤ l/25)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ small B, M.Coprime p) :
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * e (W l B) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction B generalizing M a with
  | zero =>
    have he : small 0 = ∅ := by ext p;simp [small_spec];omega
    rw [he,show density n ∅ = 1 by simp [density],mul_one]
    exact (empty_estimate n X M a hM).trans (e_base (W_min hl _) hn)
  | succ q ih =>
    have hs : log q ≤ l/25 := by
      by_cases h0 : q = 0
      · simp [h0];positivity
      exact (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ q : (q:ℝ) ≤ ↑(q+1:ℕ))).trans h
    have hcc : ∀ p ∈ small q, M.Coprime p := fun p hp => hc p (small_mono (Nat.le_succ q) hp)
    let N := (X:ℝ)/M
    let D := 1+log N
    have hD : 0 < D := by unfold D; linarith [Real.log_nonneg (show 1 ≤ N from hn)]
    have hprev := ih hs M a hM hX hcc hn
    by_cases hpr : q+1 ∈ small (q+1)
    swap
    · have hh : small (q+1) = small q := by
        apply Subset.antisymm _ (small_mono (Nat.le_succ q))
        intro p hp
        have hn : p ≠ q+1 := by rintro rfl;contradiction
        obtain ⟨h1,h2⟩ := small_spec.mp hp
        exact small_spec.mpr ⟨by omega,h2⟩
      rw [hh]
      exact hprev.trans (mul_le_mul_of_nonneg_left (e_mono hl hD (Nat.le_succ q))
        (mul_nonneg (by positivity) (density_pos (small_admissible q) n).le))
    let p := q+1
    obtain ⟨_,hpi,hp5⟩ := small_spec.mp hpr
    have hp := hpi.1
    have hp7 : 7 ≤ p := by unfold p; have := hpi.2;omega
    have hne : p ∉ small q := fun h => (Nat.lt_irrefl q) (small_spec.mp h).1
    have hco := hc p hpr
    have hcp : ∀ r ∈ small q, (M*p).Coprime r := by
      intro r hr
      obtain ⟨hr1,hr2,_⟩ := small_spec.mp hr
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc r hr,
        (Nat.coprime_primes hp hr2.1).mpr (by omega)⟩
    let T := N*density n (small q)
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      rw [show t = ((rootsAt n p).card:ℝ)/p by rfl,div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := mul_nonneg hn0.le (density_pos (small_admissible q) n).le
    have hfac := factor h7 ht htp (e_nn (W_pos hl q) hD) (e_grow hl hD hpi h)
    have hmain : (X:ℝ)/M * density n (small (q+1)) = T*(1-t) := by
      unfold T t N density
      rw [extend_small hpr,prod_insert hne]
      ring
    rw [hmain,extend_small hpr]
    by_cases hshort : D ≤ 9*W l p
    · have hF : 4 ≤ e (W l p) D := by
        have h1 : 1 ≤ 9*W l p/D := (le_div_iff₀ hD).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      apply step_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco (Nat.succ_pos q) n X a (small q)
      exact le_trans (Nat.le_add_right _ _) this.le
    · have hlarge : 9*log p < D := by linarith [W_long hl (Nat.succ_pos q) h]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [D] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X (small q) (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hn1 : 1 ≤ (X:ℝ)/(M*p:ℕ) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ)<(M*p:ℕ)),one_mul]
          exact_mod_cast hxl
        have hj := ih hs (M*p) (Nat.chineseRemainder hco a j).val
          (Nat.mul_pos hM hp.pos) hxl hcp hn1
        have er : (X:ℝ)/(M*p:ℕ)*density n (small q) = T/p := by
          unfold T N; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = D - log p := by
          rw [Nat.cast_mul,←div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [er,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (e_shift (W_pos hl q) (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a (small q)

end
end A270706.Selective
