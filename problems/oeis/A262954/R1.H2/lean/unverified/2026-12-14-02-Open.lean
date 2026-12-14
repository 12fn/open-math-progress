import Threshold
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
variable {w : ℕ}
theorem initiate (hj' : 1000000000 ≤ J) (hb : 2000000*w ≤ b) (hu' : 2^b ≤ 32*H^4) (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : K^(J+18) ≤ H) (hbig : (b+3)^128 ≤ K) (hH : H^4 ≤ 2^b) :
    ∃ T : Finset ℕ, ∃ V : Finset ℕ, H*V.card ≤ 64*2^b*(b+3) ∧ Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → 2^b ≤ 2*n → n < 2^b → rare n → n ∉ V →
        8*(E (b+3):ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  have hc₀ : K ≤ cutoff (j+12) := (Nat.le_self_pow (by decide : 2048≠0) _).trans hc
  have hu'': 8*2^(j+12) ≤ b := by rw [pow_add];omega
  obtain ⟨T,ht,hT,ht'⟩ := short_floor (by omega) (show b+3=b+3 from rfl) (hbig.trans hc₀) hu''
  obtain ⟨hi,hp',_,_⟩ := aux_bounds (by omega) (hbig.trans hc₀)
  have he : E (b+3) ≤ K := (E_bound (by omega)).trans
    ((Nat.pow_le_pow_right (by omega) (by decide)).trans hbig)
  refine ⟨T,_,stray_bound (by omega) (by omega) hi hp' hu'' hH,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*E (b+3)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [← pow_mul,← pow_mul,← sq K,← pow_add]
    exact (Nat.pow_le_pow_right hp (show 2+4096*65260*2 ≤ J+18 by omega)).trans hh
  intro n D hn hd hl' hn' hf hv
  have hel : 40*E (b+3) ≤ H :=
    (Nat.mul_le_mul (by omega : 40 ≤ K) he).trans
      (by rw [← sq];exact (Nat.pow_le_pow_right hp (by omega)).trans hh)
  have hH₀ : 0<H := lt_of_lt_of_le (pow_pos hp _) hh
  have hy : 1 ≤ cutoff (j+12)^65260 := Nat.one_le_pow _ _ (cutoff_le _).le
  exact Plenty.tail_bound hn hH₀ hT (ht' n hn' hv) hsize hy hd
    (threshold hl' hn' hu' hel hf)

end
end A262954.Typical
