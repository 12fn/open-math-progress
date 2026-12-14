import Shorter
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open OMA.S_oeis_a262954 (a)
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000

def rare (n : ℕ) := 2^5000 * length (Nat.log 2 n+4)^6 * (OMA.S_oeis_a262954.a n)^4 ≤ n ∨ ¬GoalAt n

theorem E_bound (hb : 2^16 ≤ B) : E B ≤ B^120 := by
  have h₀ : 0<B := by omega
  have hl : length B ≤ B :=
    (Nat.lt_two_pow_self (n:=Nat.log 2 B)).trans_le (Nat.pow_log_le_self _ h₀.ne')
  have hs : size (length B) ≤ B^4 := by
    unfold size
    have := (Nat.sqrt_le_self _).trans (Nat.pow_le_pow_left hl 3)
    have h : 0 < B^3 := by positivity
    rw [pow_succ B 3]
    nlinarith
  have h₁ : 2^1200 ≤ B^75 := by
    apply le_trans _ (Nat.pow_le_pow_left hb 75)
    rw [← pow_mul]
  apply (Nat.mul_le_mul h₁ hs).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right h₀ (by decide)

theorem size_sq (hl : 1 ≤ L) : size L ^ 2 ≤ 4*L^3 := by
  have h₁ : 1 ≤ (L^3).sqrt := Nat.le_sqrt.mpr (by simpa using Nat.one_le_pow 3 L hl)
  have h₂ : (L^3).sqrt ^ 2 ≤ L^3 := by rw [sq]; exact Nat.sqrt_le _
  unfold size
  nlinarith

theorem cost_size (B : ℕ) : (160*E B)^4 ≤ 2^5000*length B ^ 6 := by
  have h₀ := size_sq (show 1 ≤ length B from Nat.succ_pos _)
  have h : size (length B)^4 ≤ 2^4*length B ^ 6 := by
    have hh := Nat.pow_le_pow_left h₀ 2
    rw [mul_pow,← pow_mul,← pow_mul] at hh
    exact hh
  unfold E
  rw [← mul_assoc,mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right (2^1200) (by decide : 160 ≤ 2^8)) _) h).trans
  rw [← mul_assoc,← pow_add,← pow_mul,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

theorem threshold (hn : 2^b ≤ 2*n) (hn' : n < 2^b) (hu : 2^b ≤ 32*H^4)
    (he : 40*E (b+3) ≤ H) (hf : rare n) :
    40*E (b+3)*OMA.S_oeis_a262954.a n ≤ H := by
  rcases hf with hf|hf
  · have h₁ : b ≤ Nat.log 2 n + 1 := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hs : 2^b < 2^(Nat.log 2 n+1+1) := by
        rw [pow_succ']
        exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by decide))
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs)
    have h₂ : length (b+3) ≤ length (Nat.log 2 n+4) :=
      Nat.succ_le_succ (Nat.log_mono_right (by omega))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    rw [← mul_assoc,← mul_assoc]
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow,mul_pow 4 H]
    apply (Nat.mul_le_mul_right _ (cost_size (b+3))).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 6))).trans
    exact (hf.trans hn'.le).trans (hu.trans (Nat.mul_le_mul_right _ (by decide)))
  · have h : OMA.S_oeis_a262954.a n ≤ 1 := by
      by_contra! h
      exact hf ⟨fun _ => by omega,fun _ => by omega⟩
    exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_one];exact he)

end
end A262954.Typical
