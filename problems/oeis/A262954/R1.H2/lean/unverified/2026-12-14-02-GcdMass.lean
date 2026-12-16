import FeeScale
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

theorem shared_limit (g : LargeAt n w) (hw : 512≤w) (hb : w=rankBits n)
    (hd : D≤2*spanT n) (hs : shallow n D) (t : ℝ) :
    sharedMass n D (windowAt n w) (smallG (bits n) w) t ≤ marginAt w^2 := by
  have h := g.cap_tau hb (by omega) hd
  have h₀ := g.smallG_le hw
  have h₁ := smallG_pos (bits n) w
  apply (shared_mass h hs (g.room hd) h₁ (by omega) t).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (commonFee_nn h _) (g.fee_scale hd _) 2) (by positivity)) (Nat.cast_nonneg _)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (margin_min g.wide) 2)
  rw [smallG,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def pairRe (n D W : ℕ) (t : ℝ) (q p : ℕ) :=
    (groupB n D W t q * conj (groupB n D W t p)).re

def smallCorr (n D W G : ℕ) (t : ℝ) :=
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D with q.gcd p<G, pairRe n D W t q p

theorem sweep_square (n D W : ℕ) (t : ℝ) :
    ‖sweep n D W 0 1 t‖^2 =
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D, pairRe n D W t q p := by
  rw [sweep_group,← Complex.normSq_eq_norm_sq]
  conv_lhs => rw [← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    map_sum,sum_mul_sum,Complex.re_sum]
  exact sum_congr rfl fun q _ => Complex.re_sum ..

theorem sweep_split (n D W G : ℕ) (t : ℝ) :
    ‖sweep n D W 0 1 t‖^2 ≤ smallCorr n D W G t + sharedMass n D W G t := by
  rw [sweep_square,smallCorr,sharedMass,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_filter_add_sum_filter_not _ (fun p => q.gcd p<G)]
  simp only [not_lt]
  refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
  rw [pairRe]
  exact (Complex.re_le_norm _).trans_eq (by rw [_root_.norm_mul,RCLike.norm_conj])

end
end A262954.Window

