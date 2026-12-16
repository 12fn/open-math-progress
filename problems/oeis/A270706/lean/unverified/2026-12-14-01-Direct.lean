import Factors
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

theorem direct_sieve (n X : ℕ) (s : Finset ℕ) (B : ℕ) (hw : Window B s)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤
      (X:ℝ)/M * density n s * rel (sizeW B s) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction s using Finset.induction_on_max generalizing B M a with
  | empty =>
    have hh : 1 ≤ sizeW B ∅ := by linarith [(size_bound hw).1,log_large hw.1]
    rw [show density n ∅ = 1 by simp [density],mul_one]
    exact (empty_estimate n X M a hM).trans (rel_base hh hn)
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,hpb⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨hp,hq,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨hp,hq,(hmax q h).le⟩⟩
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hs.2 q hq).1).mpr (hmax q hq).ne'⟩
    let N := (X:ℝ)/M
    let L := 1+log N
    let W := sizeW B (insert p s)
    let w := sizeW p s
    let T := N*density n s
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      unfold t
      rw [div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := by
      refine mul_nonneg hn0.le (density_pos (s := s) ?_ n).le
      intro q hq
      exact ⟨(hs.2 q hq).1,le_trans (by decide) (hs.2 q hq).2.1⟩
    have hl : 0 < L := by unfold L; linarith [Real.log_nonneg (show 1 ≤ N from hn)]
    have hw0 : 0 ≤ w := by unfold w; linarith [(size_bound hs).1,log_large hp7]
    have hrel := rel_grow hw0 h7 hl (size_step hw hs hne)
    have hfac := rel_factor h7 ht htp (rel_nn ..) hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih p hs M a hM hX hcc hn
    by_cases hshort : L ≤ 44*W
    · have hF : 4 ≤ rel W L := by
        have h1 : 1 ≤ 44*W/L := (le_div_iff₀ hl).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      apply step_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      omega
    · have hlarge : 44*log p < L := by
        have hb := Real.log_le_log hp0 (show (p:ℝ) ≤ B by exact_mod_cast hpb)
        dsimp [W] at hshort
        linarith [(size_bound hw).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine Sift.shrink_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hn1 : 1 ≤ (X:ℝ)/(M*p:ℕ) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ)<(M*p:ℕ)),one_mul]
          exact_mod_cast hxl
        have hj := ih p hs (M*p) (Nat.chineseRemainder hco a j).val
          (Nat.mul_pos hM hp.pos) hxl hcp hn1
        have e : (X:ℝ)/(M*p:ℕ)*density n s = T/p := by
          unfold T N; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = L - log p := by
          rw [Nat.cast_mul,← div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [e,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (rel_shift (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s




lemma direct_small {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^125 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/2 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^125) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 23/25 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma direct_lower (n a : ℕ) {B X : ℕ} (hb : 7 ≤ B) (hX : 5*B^125 ≤ X) :
    (X:ℝ) / (10*(4*log B)^40) ≤ (survivors n X (small B) 5 a).card := by
  have hw := window_small hb
  have hc : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have hX5 : 5 ≤ X := le_trans (by
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hX
  have h := direct_sieve n X (small B) B hw 5 a (by decide) hX5 hc
  norm_num only [Nat.cast_ofNat] at h
  have hd := density_pos (small_admissible B) n
  have he := direct_small hw (N := (X:ℝ)/5) (by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hX)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (X:ℝ)/5*density n (small B) by positivity)
  have h1 : (X:ℝ)/10 * density n (small B) ≤ (survivors n X (small B) 5 a).card := by
    linarith only [(abs_le.mp (h.trans hm)).1]
  apply le_trans _ h1
  have hl := log_large hb
  have hl0 : 0 < log B := by linarith
  have hw0 : 0 ≤ weight B (small B) := by linarith [(weight_bounds hw).1]
  have h2 := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [← div_div,div_le_iff₀ (by positivity : 0 < (4*log B)^40),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h2



end
end A270706.Grid
