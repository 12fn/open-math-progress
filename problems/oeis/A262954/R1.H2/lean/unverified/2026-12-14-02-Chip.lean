import RotateAmp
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

def chip (W : ℕ) (t : ℝ) (x q b : ℕ) : ℂ :=
    if b ∈ band q W ∧ freq ⟨q,b⟩≤t then conj (psi q (b*x)) else 0

theorem bmod_short (hb : b<q) :
    (b:ℤ).bmod q = if 2*b<q then (b:ℤ) else (b:ℤ)-q := by
  rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega)]
  split_ifs <;> omega

theorem freq_scale (hk : 0<k) (hb : b<q) :
    freq ⟨k*q,k*b⟩ = freq ⟨q,b⟩ := by
  change (↑((↑(k*b):ℤ).bmod (k*q)):ℝ)/↑(k*q) = (↑((b:ℤ).bmod q):ℝ)/q
  rw [bmod_short (Nat.mul_lt_mul_of_pos_left hb hk),bmod_short hb,
    mul_left_comm]
  simp only [Nat.mul_lt_mul_left hk]
  split <;> push_cast <;> field_simp

theorem chip_scale (W : ℕ) (t : ℝ) (x : ℕ) (k : ℕ) (hk : 0<k) (q b : ℕ) :
    chip W t x (k*q) (k*b) = chip W t x q b := by
  unfold chip
  by_cases hb : b<q
  · rw [freq_scale hk hb,mul_assoc,psi_cancel hk]
    simp only [Wide.band_iff (Nat.mul_lt_mul_of_pos_left hb hk),Wide.band_iff hb,
      ← Nat.mul_sub,Nat.mul_min_mul_left,mul_left_comm W k,mul_left_comm 2 k,
      Nat.mul_lt_mul_left hk,mul_ne_zero_iff,and_iff_right hk.ne']
  have h₁ : b ∉ band q W := fun h => hb (mem_range.mp (mem_erase.mp (mem_filter.mp h).1).2)
  have h₂ : k*b ∉ band (k*q) W := fun h => hb ((Nat.mul_lt_mul_left hk).mp
    (mem_range.mp (mem_erase.mp (mem_filter.mp h).1).2))
  simp only [h₁,h₂,false_and,if_false]

def chipAll (W : ℕ) (t : ℝ) (x q : ℕ) := ∑ b ∈ range q, chip W t x q b
def chipRed (W : ℕ) (t : ℝ) (x q : ℕ) := ∑ b ∈ red q, chip W t x q b

theorem chip_divs (W : ℕ) (t : ℝ) (x : ℕ) (q : ℕ) (hq : 0<q) :
    ∑ e ∈ q.divisors, chipRed W t x e = chipAll W t x q :=
  denom_sum hq _ (chip_scale W t x)

theorem chip_mobius (hq : 0<q) (W : ℕ) (t : ℝ) (x : ℕ) :
    ‖chipRed W t x q‖ ≤ ∑ p ∈ q.divisorsAntidiagonal, ‖chipAll W t x p.2‖ := by
  rw [← ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (chip_divs W t x) q hq]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p _
  rw [_root_.norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))

end
end A262954.Window

