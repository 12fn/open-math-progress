import Repetitions
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_mono)
def changeCost (n Z X : ℕ) (δ : ℝ) := δ * har X + (bits n+3:ℝ)*(48/Z)

theorem calm.single (hc : calm n Z X δ) (hz : 0<Z) (hu : D≤X) (hd : 0<d) :
    |∑ p ∈ recent Z D d,partialAt n D d p| ≤ changeCost n Z X δ := by
  have h := repetitions hz n D d
  have h₁ := hc.first hu hd
  have h₂ := mul_le_mul_of_nonneg_left (har_mono hu) hc.nn
  unfold changeCost
  rw [abs_le] at h h₁ ⊢
  constructor <;> linarith only [h,h₁,h₂]

theorem calm.change (hc : calm n Z X δ) (hz : 0<Z) (hl : Z≤D) (hu : D≤X) :
    |stage n D D - stage n D Z| ≤ reserve D * changeCost n Z X δ := by
  have h : 0 ≤ changeCost n Z X δ := (abs_nonneg _).trans (hc.single hz hu (d:=1) (by decide))
  rw [stage_range hl le_rfl n]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (stock_weight n D) h)
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc.single hz hu (Nat.pos_of_mem_divisors hd)) (by positivity)

theorem calm.predict (hc : calm n Z X δ) (hs : shallow n X)
    (hz : 0<Z) (hl : Z≤D) (hu : D≤X) (hd : 2^s*Z^s≤D) :
    anchor n Z/2 - 4/(2:ℝ)^s * reserve Z - reserve D * changeCost n Z X δ ≤ cyl n D 1 0 1 := by
  have he := (abs_le.mp (hc.change hz hl hu)).1
  rw [final_stage (fun p hp h => hs p hp (h.trans hu))] at he
  have ha := mul_le_mul_of_nonneg_left (series_pos (show 1≤D from hz.trans_le hl))
    (anchor_pos n Z).le
  linarith only [he,ha,(abs_le.mp (stage_close hz hd n)).1]

end
end A262954.Window
