import ShellPlus
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open Mesh DivSum
open Loss (ample repeat_bound)
open LogBound (cut tails outer medium)
variable {J R : ℕ}
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000
theorem dyadic {F : Finset ℕ} {w b T : ℕ} (hj : 1000000000 ≤ J) (ht : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T)
    (hw : (4*J+73) ≤ w) (htb : (b+3)^128 ≤ 2^w) (ht' : T ≤ w)
    (hb : (4*J+73)*w ≤ b) (hb' : b < (4*J+73)*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ rare n) :
    F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  let H := 2^((b-2)/4)
  obtain ⟨h₀,_⟩ := Loss.shell_size hw hb'
  have hbw := (Nat.mul_le_mul_right w (show 2000000 ≤ 4*J+73 by omega)).trans hb
  have hh : K^(J+18) ≤ H := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : 4*(w*(J+18))+w ≤ b := by nlinarith
      omega)
  have hh' : H ≤ K^(J+19) := by
    unfold K H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have h : b ≤ 4*(w*(J+19)) := by nlinarith
      omega)
  have h₁₄ : 4*H^4 ≤ N := by
    change 2^2*(2^((b-2)/4))^4 ≤ 2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃₂ : N ≤ 32*H^4 := by
    change 2^b ≤ 2^5*(2^((b-2)/4))^4
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : (J+19) ≤ K := by unfold K; exact le_trans (by omega : J+19 ≤ w) Nat.lt_two_pow_self.le
  have ht'' : ample J K := Loss.ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^(4*J+73) ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^(4*J+74) := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) h₀
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := count_shell (by omega) (show K=2^w from rfl) hk ht'' hj hbw hh hh' h₁₄ h₃₂ h₁ rfl
    hN htb h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by unfold H; positivity : 0<H^4)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h 4).trans
  rw [mul_pow, pow_succ' N 3]
  have hl' := Nat.mul_le_mul_right (N^3*((b+3)^423)^4) h₃₂
  rw [mul_assoc N, mul_assoc 32 (N^3), ← mul_assoc (H^4), mul_comm (H^4) 32]
  exact hl'

theorem for_shells (J : ℕ) (hj : 1000000000 ≤ J) :
    ∃ B : ℕ, ∀ b ≥ B, ∀ F : Finset ℕ,
      (∀ n ∈ F, 2^b ≤ 2*n) → (∀ n ∈ F, n < 2^b ∧ rare n) →
      F.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4 := by
  obtain ⟨C,hC⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 256 (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let T := Mesh.tax ((4*J+74+1+1)*(J+19)+1)
  let L := 4*J+73
  refine ⟨L*(L+10+T+C),?_⟩
  intro b hb F hl hf
  let w := b/L
  have hL : 0 < L := by unfold L; omega
  have hw : L+10+T+C ≤ w := (Nat.le_div_iff_mul_le hL).mpr (by rwa [mul_comm])
  have h₁ : L*w ≤ b := Nat.mul_div_le b L
  have h₂ : b < L*(w+1) := Nat.lt_mul_div_succ _ hL
  have hv : w^256 ≤ 2^w := by
    have h := hC w (by omega)
    change (w:ℝ)^256/2^w<1 at h
    rw [div_lt_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h.le
  apply dyadic (J:=J) (w:=w) (T:=T) hj le_rfl (show L ≤ w by omega) _ (by omega) h₁ h₂ hl hf
  have hs : b+3 ≤ w^2 := by
    have := Nat.mul_le_mul_right (w+1) (show L+10 ≤ w by omega)
    nlinarith
  exact (Nat.pow_le_pow_left hs 128).trans (by rwa [← pow_mul])

variable {X U B A : ℕ}

theorem uniform_shell {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ rare n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hX : (2^(A+2))^4 ≤ X)
    (hB : 2^B ≤ 2*X) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ rare n) :
    F.card^4 ≤ 256*X^3*((B+3)^423)^4 := by
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  by_cases hh : A+2 ≤ b
  · apply (hsm b (by omega) F hl hf).trans
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) _) _)
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hB
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hx 3)).trans
    rw [mul_pow,← mul_assoc]; exact le_rfl
  have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
  have hs : F.card ≤ 2^(A+2) := ((card_le_card he).trans_eq (card_range _)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply ((Nat.pow_le_pow_left hs 4).trans hX).trans
  exact ((Nat.le_self_pow (by decide : 3≠0) X).trans (Nat.le_mul_of_pos_left _ (by decide))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem all {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ rare n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hX : (2^(A+2))^4 ≤ X)
    (hF : ∀ n ∈ F, 0<n ∧ n ≤ X ∧ rare n) :
    F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  let B := Nat.log 2 X+1
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  have hB : 2^B ≤ 2*X := by
    unfold B;rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')
  let P := fun i => {n ∈ F | Nat.log 2 n=i}
  obtain ⟨i,hi,hh⟩ := exists_max_image (range B) (fun i => (P i).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hs := sum_le_sum hh
  unfold P at hs
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hF n hn).2.1))),
    sum_const,card_range,smul_eq_mul] at hs
  have he : (P i).card^4 ≤ 256*X^3*((B+3)^423)^4 := by
    apply uniform_shell hsm hX hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (hF n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(hF n hn).2.2⟩
  apply (Nat.pow_le_pow_left hs 4).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right B 3) 4) he).trans
  rw [mul_left_comm,← mul_pow,← pow_succ']
  
theorem bound :
    ∃ N, ∀ X ≥ N, ∀ F : Finset ℕ, (∀ n ∈ F, 0<n ∧ n ≤ X ∧ rare n) →
      F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  obtain ⟨A,hA⟩ := for_shells 1000000000 (by decide)
  exact ⟨(2^(A+2))^4,fun X hX F hF => all hA hX hF⟩

end
end A262954.Typical
