import R3bd
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

theorem pool_card (hh : (cutoff j)^498 ≤ H) (n : ℕ) :
    ((Straight.pool n H (cutoff j)).card:ℝ) ≤ 2*Straight.scale n H (cutoff j) := by
  have hv := (sieve_half (a:=phase n) (m:=2) (Straight.sieve_primes n _)
    (fun p hp => (Nat.coprime_primes (mem_primesTo.mp hp).2.1 Nat.prime_two).mpr
      (mem_primesTo.mp hp).2.2) hh).2
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  push_cast at he
  have hn := Straight.scale_nn n H (cutoff j)
  unfold Straight.scale Straight.delta at hn
  unfold Straight.pool candidates Straight.scale Straight.delta
  linarith only [he,hn]

def discrepancy (n H Z D R L k : ℕ) : ℝ :=
  prefixTotal n H Z (leftEnd R L k) + prefixTotal n H Z (rightEnd D R L k) -
    ∑ i ∈ Straight.pool n H Z, (sigma 1 (Sift.residual n i):ℝ)

theorem total_disc (hn : (2*H)^4 ≤ n) (hR : 0 < R) (hL : 0 < L) (hz : 1 < Z)
    (hk : 8*n+1 ≤ Z^K)
    (hg : ∀ i < H, 2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∑ k ∈ range L, discrepancy n H Z (8*n+1) R L k ≤
      (Straight.pool n H Z).card * (2:ℝ)^K := by
  unfold discrepancy prefixTotal
  simp_rw [← sum_add_distrib,← sum_sub_distrib]
  rw [sum_comm]
  apply le_trans _ (le_of_eq (show (∑ _i ∈ Straight.pool n H Z, (2:ℝ)^K) =
    (Straight.pool n H Z).card * (2:ℝ)^K by simp))
  refine sum_le_sum fun i hi => ?_
  have hb : Sift.residual n i ≤ 8*n+1 := by unfold Sift.residual; omega
  have he := paired_sum hR hL (SplitSieve.res_pos n i) hb (hg i (Straight.pool_lt hi))
    (by unfold Sift.residual; omega)
  have ht := rdiv_card hz (SplitSieve.res_pos n i) (hb.trans hk)
  rw [pool_div hn hi] at ht
  exact (sum_le_sum (fun _ _ => le_abs_self _)).trans (he.trans (by exact_mod_cast ht))

theorem some_disc (hn : (2*H)^4 ≤ n) (hR : 0 < R) (hh : (cutoff j)^498 ≤ H)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hl : L = 2^(K+130))
    (hg : ∀ i < H, 2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∃ k < L, discrepancy n H (cutoff j) (8*n+1) R L k ≤
      Straight.scale n H (cutoff j)*(1/2^123) := by
  subst L
  have ht := total_disc hn hR (by positivity) (cutoff_le j) hk hg
  by_contra! h
  have he := sum_lt_sum_of_nonempty (show (range (2^(K+130))).Nonempty from ⟨0,mem_range.mpr (by positivity)⟩)
    (fun k hk => h k (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at he
  have hi := mul_le_mul_of_nonneg_right (pool_card hh n) (by positivity : (0:ℝ) ≤ 2^K)
  linarith only [he,ht,hi,mul_nonneg (Straight.scale_nn n H (cutoff j))
    (by positivity : (0:ℝ) ≤ 2^K)]


theorem endpoints (hR : 2 ≤ R) (hD : R^2 ≤ D) (hD' : D < (R+1)^2)
    (hX : 2*X ≤ R) (hk : k < L) :
    X ≤ leftEnd R L k ∧ leftEnd R L k ≤ 4*R ∧
      X ≤ rightEnd D R L k ∧ rightEnd D R L k ≤ 4*R := by
  have hr : 0 < R := by omega
  have hd : 0 < D := (show 0 < R^2 by positivity).trans_le hD
  have hl : 0 < L := by omega
  have hi : 0 < L*R := by positivity
  refine ⟨(leftEnd_iff hl).mpr (Nat.mul_le_mul (by omega) (by omega)),?_,
    (rightEnd_iff hd hr hl).mpr ?_,?_⟩
  · exact Nat.div_le_of_le_mul (by
      have hh := Nat.mul_le_mul_right R (by omega : L+k ≤ 4*L)
      nlinarith only [hh])
  · by_cases hx : X=0
    · rw [hx,mul_zero]; positivity
    have h₁ := Nat.mul_lt_mul_of_pos_right (by omega : L+k < 2*L)
      (show 0 < R*X by positivity)
    have h₂ := Nat.mul_le_mul_left (L*R) hX
    nlinarith only [h₁,h₂,Nat.mul_le_mul_right L hD]
  · apply Nat.div_le_of_le_mul
    apply Nat.sub_le_of_le_add
    have h₁ : D ≤ 4*R*R := by nlinarith
    have h₂ := Nat.mul_le_mul_left (4*R*R) (Nat.le_add_right L k)
    nlinarith only [h₂,Nat.mul_le_mul_right L h₁]

end
end Bands

end A262954
