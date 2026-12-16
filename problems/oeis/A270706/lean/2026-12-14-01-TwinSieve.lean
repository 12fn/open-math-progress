import LocalCore
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (small_mono extend_small)
theorem twin {l : ℝ} (hl : 0 < l) (n X B : ℕ) (h : log B ≤ 2*l/25)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ small B, M.Coprime p) :
    Ready ((survivors n X (small B) M a).card : ℝ) ((X:ℝ)/M * density n (small B))
      (9*spanL l B/(1+log ((X:ℝ)/M))) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction B generalizing M a with
  | zero =>
    have he : small 0 = ∅ := by ext p;simp [small_spec];omega
    rw [he,show density n ∅ = 1 by simp [density],mul_one]
    have hw : 2 ≤ spanL l 0 := by
      have h1 := W_min hl 0
      unfold spanL
      unfold W at h1
      linarith
    have he := empty_estimate n X M a hM
    refine ⟨he.trans (first_error hw hn), fun hx => ?_⟩
    by_cases hv : 9*spanL l 0/(1+log ((X:ℝ)/M)) ≤ 1
    · exact (from_error (by positivity) hv (he.trans (first_error hw hn))).2 hx
    have h1 := one_le_pow₀ (le_of_not_ge hv) (n := 3)
    nlinarith [(abs_le.mp he).2]
  | succ q ih =>
    have hs : log q ≤ 2*l/25 := by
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
      have he : 9*spanL l q/D ≤ 9*spanL l (q+1)/D := by
        unfold spanL
        have h1 := level_mono hl (Nat.le_succ q)
        gcongr
      have hx : 0 ≤ 9*spanL l q/D := by
        have := level_pos hl q
        unfold spanL
        positivity
      have ht := mul_nonneg (show 0 ≤ (X:ℝ)/M by positivity) (density_pos (small_admissible q) n).le
      exact ⟨hprev.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx he 15) ht),
        fun hy => upper ht hx hy he hprev⟩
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
    have hw : 0 < spanL l q := mul_pos (by norm_num) (level_pos hl q)
    have hx : 0 ≤ 9*spanL l q/D := by positivity
    have hg : (1+46/(25*(p:ℝ)))*(9*spanL l q/D) ≤ 9*spanL l p/D := by
      rw [←mul_div_assoc,mul_left_comm _ (9:ℝ)]
      apply div_le_div_of_nonneg_right _ hD.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold p spanL
      rw [level_step hpi,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (growth hl hp.pos hpi h) (level_pos hl q).le) (by norm_num)
    have hmain : (X:ℝ)/M * density n (small (q+1)) = T*(1-t) := by
      unfold T t N density
      rw [extend_small hpr,prod_insert hne]
      ring
    rw [hmain,extend_small hpr]
    by_cases hshort : D ≤ 9*spanL l p
    · have hF : 1 ≤ 9*spanL l p/D := (le_div_iff₀ hD).mpr (by linarith)
      have hi : (p:ℝ) ≥ 13 ∨ (p:ℝ) = 7 ∧ 7*t ≤ 2 := by
        by_cases he : p = 7
        · right
          unfold t
          rw [he]
          norm_num
          linarith [root7 n]
        left
        exact_mod_cast (show 13 ≤ p by have : p%8=5 ∨ p%8=7 := hpi.2; omega)
      apply low (by positivity) _ hT h7 ht htp hi hx hg hF hprev
      apply Nat.cast_le.mpr
      have := survivor_partition hco (Nat.succ_pos q) n X a (small q)
      exact le_trans (Nat.le_add_right _ _) this.le
    · have hlarge : 9*log p < D := by linarith [span_long hl (Nat.succ_pos q) h]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [D] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X (small q) (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      apply from_error (mul_nonneg hT ht1) ((div_le_one hD).mpr (not_le.mp hshort).le)
      refine deep (rootsAt n p) g hT hprev.1 ?_ ?_ (grow15 h7 htp hx hg)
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
        exact hj.1.trans (mul_le_mul_of_nonneg_left
          (drop hw (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a (small q)

end
end A270706.Refine
