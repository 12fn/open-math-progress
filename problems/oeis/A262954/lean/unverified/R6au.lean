import R6at
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd)
variable {T U : Finset ℕ} {l₁ l₂ : ℝ}

def unit (M : ℕ) : ℝ := Real.log M / 10000

def fits (M X : ℕ) := 0 < X ∧ X^20 ≤ M^11
theorem fits.le (hh : fits M X) : X ≤ M := by
  apply (Nat.pow_le_pow_iff_left (by decide : 11≠0)).mp
  exact (Nat.pow_le_pow_right hh.1 (by decide : 11 ≤ 20)).trans hh.2

theorem fits.of_le (h : fits M X) (hy : 0 < Y) (hy' : Y ≤ X) :
    fits M Y := ⟨hy,(Nat.pow_le_pow_left hy' 20).trans h.2⟩

theorem fits.log (hm : 0 < M) (hx : 0 < X)
    (hl : Real.log X ≤ 5500*unit M) : fits M X := by
  refine ⟨hx,?_⟩
  have he : (((X:ℕ):ℝ)^20) ≤ (M:ℝ)^11 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    unfold unit at hl
    linarith only [hl]
  exact_mod_cast he

theorem right_fits (hm : 0 < M) (hr : 0 < R)
    (ha : 2*R ≤ M) (ht : 4500*unit M ≤ Real.log R) (hi : i < A) :
    fits M (rightEnd M R A i) := by
  have hp : 0 < A := by omega
  have h₁ : 1 ≤ rightEnd M R A i := by
    rw [Bands.rightEnd_iff hm hr hp,mul_one]
    exact (Nat.mul_lt_mul_of_pos_right (show A+i < A*2 by omega) hr).trans_le
      (by rw [mul_assoc,mul_comm M]; exact Nat.mul_le_mul_left _ ha)
  have hu := (Bands.rightEnd_iff hm hr hp).mp (le_refl (rightEnd M R A i))
  have h₂ : R*(rightEnd M R A i) < M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [← mul_assoc,mul_comm A M]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) hu
  have h₃ := Real.log_le_log (by exact_mod_cast Nat.mul_pos hr h₁ : (0:ℝ) < ↑(R*rightEnd M R A i:ℕ))
    (by exact_mod_cast h₂.le : ((R*rightEnd M R A i:ℕ):ℝ) ≤ M)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h₃
  apply fits.log hm h₁
  unfold unit at *
  linarith only [h₃,ht]

theorem tight_exists (hz : 16 ≤ Real.log Z) (hm : 0 < M)
    (hm' : Real.log Z ≤ unit M) (ha : aim (unit M) t)
    (hv : 0 ≤ v) (hv' : v ≤ Real.log Z / 4) :
    ∃ R : ℕ, 0 < R ∧ fits M (2*R) ∧ 4500*unit M ≤ Real.log R ∧
      ∀ X : ℕ, R ≤ X → X ≤ 2*R → t+v ≤ Real.log X ∧ Real.log X ≤ t + Real.log Z := by
  obtain ⟨ht,ht'⟩ := ha
  let R := ⌈Real.exp (t+v)⌉₊
  have hv₀ : 0 ≤ t+v := by linarith
  have hr : 0 < R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hr' : 0 < (R:ℝ) := by positivity
  have he : t+v ≤ Real.log R := (Real.le_log_iff_exp_le hr').mpr (Nat.le_ceil _)
  have hg : (R:ℝ) ≤ 2*Real.exp (t+v) := by
    have h : (R:ℝ) < Real.exp (t+v)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,Real.one_le_exp hv₀]
  have hx : Real.log (2*R:ℕ) ≤ t+v+4 := by
    have hp := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*R:ℕ))
      (show ((2*R:ℕ):ℝ) ≤ 4*Real.exp (t+v) by push_cast;linarith only [hg])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hp
    linarith only [hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  refine ⟨R,hr,fits.log hm (by positivity) (by linarith),by linarith,?_⟩
  intro X hl' hu'
  exact ⟨he.trans (Real.log_le_log hr' (by exact_mod_cast hl')),
    (Real.log_le_log (by exact_mod_cast hr.trans_le hl') (by exact_mod_cast hu' :
      (X:ℝ) ≤ ↑(2*R:ℕ))).trans (by linarith)⟩

end
end Tight

end A262954
