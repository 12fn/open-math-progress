import DeleteSize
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

theorem LargeAt.energy_cap (g : LargeAt n w) (hd : D≤2*spanT n) : logEnergy n D ≤ 2^(128*w) := by
  have hw := g.wide
  have hb := g.high
  have hp : 0<2^w := by positivity
  have hr : rev (8*n+1) ≤ (2:ℝ)^(w+6) := by
    apply (rev_bound n).trans
    have he : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]; have := Nat.log_le_self 2 (bits n);omega
    exact_mod_cast he
  have hh : har D ≤ (2:ℝ)^(w+2) := by
    apply ((har_mono (hd.trans g.top)).trans (har_pow _)).trans
    have he : bits n+1+1≤2^(w+2) := by rw [pow_add];omega
    exact_mod_cast he
  have ht : 0≤har D := by unfold har;positivity
  unfold logEnergy
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rev_nn _) hr 28)
    (show (0:ℝ)≤4 by norm_num)) (pow_le_pow_left₀ ht hh 72) (by positivity) (by positivity)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem deletion_cost (g : LargeAt n w) (hd : D≤2*spanT n)
    (ha : k≤deleteCap (bits n) w) :
    k*logEnergy n D ≤ (windowAt n w:ℝ)*marginAt w^2 := by
  have hw := g.wide
  have hl := g.linear
  have hk : (k:ℝ)≤2^(bits n/4-200*w) := by exact_mod_cast ha
  have hf : (2:ℝ)^(bits n/4-4*w) ≤ windowAt n w := by exact_mod_cast g.width_min
  apply (mul_le_mul hk (g.energy_cap hd) (by unfold logEnergy;positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul hf (pow_le_pow_left₀ (by positivity)
    (margin_min hw) 2) (by positivity) (by positivity))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end A262954.Window
