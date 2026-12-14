import R6r
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}


theorem ample_late (h : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ K) : ample J K := by
  intro r hr
  have hh := (Mesh.tau_bound (by omega : 0 < ((4*J+74+1+1)*(J+19)+1)) r).trans (Nat.mul_le_mul h hr)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by omega : ((4*J+74+1+1)*(J+19)+1) ≠ 0)).not_ge hh

theorem square_le_pow (hw : 10 ≤ w) : w*(w+1)+3 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih => rw [pow_succ]; nlinarith

theorem shell_size (hw : 4*J+73 ≤ w)
    (hb' : b < (4*J+73)*(w+1)) : b ≤ (4*J+74)*w ∧ b+3 ≤ 2^w := by
  exact ⟨by nlinarith, (show b+3 ≤ w*(w+1)+3 by nlinarith).trans (square_le_pow (by omega))⟩

end
end Loss

namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

theorem dyadic {F : Finset ℕ} {w b T : ℕ} (hj : 1000000000 ≤ J) (ht : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T)
    (hw : (4*J+73) ≤ w) (ht' : T ≤ w)
    (hb : (4*J+73)*w ≤ b) (hb' : b < (4*J+73)*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ smallCount n) :
    (2^w)^J*F.card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  let H := 2^((b-2)/4)
  obtain ⟨h₀,h₀'⟩ := shell_size hw hb'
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
  have hk : (J+14) ≤ K := by unfold K; exact le_trans (by omega : J+14 ≤ w) Nat.lt_two_pow_self.le
  have ht'' : ample J K := ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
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
  exact count_shell (by omega) (show K=2^w from rfl) hk ht'' hj hbw hh hh' h₁₄ h₃₂ h₁ rfl
    hN h₀' h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
end
end Loss



end A262954
