import Outer
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem initiate (hj' : 1000000000 ≤ J) (hb : 2000000*w ≤ b) (hu' : 2^b ≤ 32*H^4) (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : K^(J+18) ≤ H) :
    ∃ T : Finset ℕ, ∃ E ≤ (b+3)^120, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → 2^b ≤ 2*n → n < 2^b → smallCount n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((Moment.size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Plenty.thin_tail (j+12)
  have hel : 2^(120*(j+12)+1) ≤ (b+3)^120 := by
    rw [pow_succ',mul_comm 120,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 120 ≠ 0) 2)).trans
    rw [← mul_pow,pow_add]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨T,_,hel,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [← pow_mul,← pow_mul,← sq K,← pow_add]
    exact (Nat.pow_le_pow_right hp (show 2+4096*65260*2 ≤ J+18 by omega)).trans hh
  intro n D hn hd hl' hn' hf
  push_cast
  exact ht' n H D hn hsize hd (Loss.threshold hl hb hl' hn' hu' hf)

theorem tails {H L E s t : ℝ} (hl : 3 ≤ L) (hp : 0<H) (he : E ≤ L^120) (he' : 0 ≤ E)
    (hs : |s| ≤ 6*H/L^128) (ht : |t| ≤ H/L^128) : -H < 8*E*(s+t) := by
  have hl₀ : 0 < L := by linarith
  have h₁ : -(s+t) ≤ 7*H/L^128 := by
    rw [abs_le] at hs ht
    rw [mul_div_assoc] at hs ⊢
    linarith
  have h₂ : (56:ℝ)*L^120 < L^128 := by
    rw [show (128:ℕ)=8+120 from rfl,pow_add]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) hl 8)
    norm_num
  have hc : 8*L^120*(7*H/L^128) < H := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h₂ hp]
  have hh := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*E)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ 7*H/L^128)
  linarith

theorem cut {L : ℕ} (hl : 2 ≤ L) (hh : L^128 ≤ H) :
    0 < H/L^128 ∧ H/L^128 < H ∧ H/L^128*L^128 ≤ H ∧ H ≤ 2*(H/L^128)*L^128 := by
  have hp : 1 < L^128 := one_lt_pow₀ (by omega : 1<L) (by decide)
  refine ⟨Nat.div_pos hh (by omega),Nat.div_lt_self (by omega) hp,Nat.div_mul_le_self ..,?_⟩
  have h := Nat.div_add_mod H (L^128)
  rw [mul_comm] at h
  have hm := Nat.mod_lt H (by omega : 0<L^128)
  have hh' : L^128 ≤ H/L^128*L^128 := Nat.le_mul_of_pos_left _ (Nat.div_pos hh (by omega))
  rw [mul_assoc]
  omega

end
end A262954.LogBound
