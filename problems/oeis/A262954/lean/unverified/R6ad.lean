import R6ac
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}

def inside (M X : ℕ) := 0 < X ∧ X^10 ≤ M^7

theorem inside.le (hh : inside M X) : X ≤ M := by
  obtain ⟨hx,he⟩ := hh
  apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
  exact (Nat.pow_le_pow_right hx (by decide : 7 ≤ 10)).trans he

theorem inside.of_le (h : inside M X) (hy : 0 < Y) (hy' : Y ≤ X) :
    inside M Y := ⟨hy,(Nat.pow_le_pow_left hy' 10).trans h.2⟩

theorem inside.log (hm : 0 < M) (hx : 0 < X)
    (hl : 10*Real.log X ≤ 7*Real.log M) : inside M X := by
  refine ⟨hx,?_⟩
  have he : (((X:ℕ):ℝ)^10) ≤ (M:ℝ)^7 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast;exact hl
  exact_mod_cast he

theorem root_log (hn : 2 ≤ n) (hm : 30 ≤ Real.log (8*n+1:ℕ)) :
    3 * Real.log (4*root n:ℕ) ≤ 2 * Real.log (8*n+1:ℕ) := by
  have h₁ : 4 ≤ root n := Nat.le_sqrt.mpr (by omega)
  have h₂ : 0 < (root n:ℝ) := by exact_mod_cast (by omega : 0 < root n)
  have hv : (root n:ℝ)^2 ≤ ↑(8*n+1:ℕ) := by
    exact_mod_cast (show (root n)^2 ≤ 8*n+1 by rw [sq];exact Nat.sqrt_le _)
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) h₂.ne']
  linarith only [he,hm,Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem right_inside (hm : 0 < M) (hr : 0 < R)
    (ha : 2*R ≤ M) (ht : Real.log M ≤ 3*Real.log R) (hi : i < A) :
    inside M (rightEnd M R A i) := by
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
  exact inside.log hm h₁ (by linarith only [h₃,ht,Real.log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ M)])

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}

theorem left_box (_hr : 0 < R) (hi : i < A) :
    R ≤ leftEnd R A i ∧ leftEnd R A i ≤ 2*R := by
  have hp : 0 < A := by omega
  refine ⟨(Bands.leftEnd_iff hp).mpr (Nat.mul_le_mul_right _ (by omega)),?_⟩
  have ht := (Bands.leftEnd_iff hp).mp (le_refl (leftEnd R A i))
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  exact ht.trans (Nat.mul_le_mul_right _ (by omega))

theorem window_exists (hz : 16 ≤ Real.log Z) (hm : 0 < M)
    (hm' : 30*Real.log Z ≤ Real.log M)
    (hl : 0 < L) (ht : 0 < t) (hu : 3*t ≤ 2*Real.log M) (hv : Real.log M ≤ L*t) :
    ∃ k R : ℕ, 1 ≤ k ∧ k ≤ L ∧ 0 < R ∧ inside M (2*R) ∧
      Real.log M ≤ 3*Real.log R ∧
      ∀ X : ℕ, R ≤ X → X ≤ 2*R →
        k*(t+width Z L) ≤ Real.log X ∧ Real.log X ≤ k*t + Real.log Z := by
  obtain ⟨k,hk,hk',hh,hh'⟩ := ceil_multiple ht (by linarith : 0 < Real.log M) hu hv
  have hw : 0 < width Z L := div_pos (by linarith) (by positivity)
  let v := k*(t+width Z L)
  let R := ⌈Real.exp v⌉₊
  have hv₀ : 0 ≤ v := by unfold v; positivity
  have hr : 0 < R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hr' : (0:ℝ) < R := by positivity
  have he : v ≤ Real.log R := (Real.le_log_iff_exp_le hr').mpr (Nat.le_ceil _)
  have hg : (R:ℝ) ≤ 2*Real.exp v := by
    have h : (R:ℝ) < Real.exp v+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,Real.one_le_exp hv₀]
  have hx : Real.log (2*R:ℕ) ≤ v+4 := by
    have hp := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*R:ℕ))
      (show ((2*R:ℕ):ℝ) ≤ 4*Real.exp v by push_cast;linarith only [hg])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hp
    linarith only [hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have hy : k*width Z L ≤ Real.log Z / 4 := by
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hk' : (k:ℝ) ≤ L) hw.le).trans
    unfold width
    exact le_of_eq (by field_simp)
  unfold v at he hx
  rw [mul_add] at he hx
  refine ⟨k,R,hk,hk',hr,inside.log hm (by positivity) (by linarith only [hx,hy,hh',hm',hz]),
    by linarith only [he,hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw.le],?_⟩
  intro X hl' hu'
  rw [mul_add]
  exact ⟨he.trans (Real.log_le_log hr' (by exact_mod_cast hl')),
    (Real.log_le_log (by exact_mod_cast hr.trans_le hl') (by exact_mod_cast hu' :
      (X:ℝ) ≤ ↑(2*R:ℕ))).trans (by linarith only [hx,hy,hz])⟩

end
end Joint

end A262954
