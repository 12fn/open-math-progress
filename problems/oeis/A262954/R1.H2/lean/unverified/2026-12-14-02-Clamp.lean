import Abel
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

def W (T R d : ℕ) : ℝ := ↑(min R (2*T*d)-T*d:ℕ)/d

def piece (T v d : ℕ) : ℝ := if T*d ≤ v ∧ v < 2*T*d then 1/d else 0

theorem W_step (h : 0 < d) (T v : ℕ) :
    W T (v+1) d = W T v d + piece T v d := by
  unfold W piece
  split
  · rw [show min (v+1) (2*T*d)-T*d = min v (2*T*d)-T*d+1 by omega,Nat.cast_add,
      Nat.cast_one,add_div]
  · rw [show min (v+1) (2*T*d)-T*d = min v (2*T*d)-T*d by omega,add_zero]

theorem W_low (hd : 0 < d) (h : 2*T*d ≤ R) : W T R d = T := by
  rw [W,min_eq_right h,show 2*T*d-T*d=T*d by rw [mul_assoc];omega,Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem W_high (h : R ≤ T*d) : W T R d = 0 := by
  simp [W,Nat.sub_eq_zero_of_le ((min_le_left ..).trans h)]

theorem W_mid (hd : 0 < d) (ha : T*d ≤ R) (hb : R ≤ 2*T*d) :
    W T R d = R/(d:ℝ)-T := by
  rw [W,min_eq_left hb,Nat.cast_sub ha,Nat.cast_mul,sub_div,
    mul_div_cancel_right₀ _ (by positivity)]

theorem W_clamp (hd : 0 < d) :
    W T R d = max 0 (min (T:ℝ) (R/(d:ℝ)-T)) := by
  rcases le_total R (T*d) with h|h
  · have hh : (R:ℝ)/d ≤ T := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    rw [W_high h,max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hh))]
  rcases le_total R (2*T*d) with hh|hh
  · have h₁ : (T:ℝ) ≤ R/(d:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    have h₂ : (R:ℝ)/d ≤ 2*T := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
    rw [W_mid hd h hh,min_eq_right (by linarith),max_eq_right (by linarith)]
  · have h₁ : 2*(T:ℝ) ≤ R/(d:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
    rw [W_low hd hh,min_eq_left (by linarith),max_eq_right (by positivity)]

theorem W_anti (hd : 0 < d) (T R : ℕ) : W T R (d+1) ≤ W T R d := by
  rw [W_clamp (by omega),W_clamp hd]
  gcongr
  exact Nat.le_succ _

theorem W_diff (hd : 0 < d) (T A R : ℕ) (h : A ≤ R) :
    W T R d = W T A d + ∑ v ∈ Ico A R, piece T v d := by
  induction R,h using Nat.le_induction with
  | base => simp
  | succ R h ih =>
    rw [W_step hd,ih, sum_Ico_succ_top h, add_assoc]

end
end A262954.BoxSum
