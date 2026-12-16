import ReserveCap
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_mono har_pow)
def budgetOK (n Z k s : ℕ) (δ u : ℝ) :=
  2*u + capRev k * (4/(2:ℝ)^s + (δ*(k+1) + (bits n+3)*(48/Z))) ≤ seed Z/2

theorem calm.predictCap (hc : calm n Z X δ) (hs : shallow n D)
    (hz : 2≤Z) (hl : Z≤D) (hu : D≤X) (hk : X≤2^k) (hd : 2^s*Z^s≤D)
    (hb : budgetOK n Z k s δ u) : 2*u≤cyl n D 1 0 1 := by
  have hc' : calm n Z D δ := fun a b ha hb => hc a b ha (hb.trans hu)
  have hp := hc'.predict hs (by omega) hl le_rfl hd
  have hr := reserve_le (by omega : 0<Z) (hl.trans (hu.trans hk))
  have hr' := reserve_le (by omega : 0<D) (hu.trans hk)
  have hd' : 0≤changeCost n Z D δ :=
    (abs_nonneg _).trans (hc'.single (by omega) le_rfl (by decide : 0<1))
  have ha : changeCost n Z D δ ≤ δ*(k+1)+(bits n+3:ℝ)*(48/Z) := by
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((har_mono (hu.trans hk)).trans (har_pow k)) hc.nn) _
  have hv := mul_le_mul hr' ha hd' ((reserve_nn _).trans hr')
  have hw := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤4/2^s by positivity)
  unfold budgetOK at hb
  linarith only [hb,hp,hv,hw,seed_le hz n]

end
end A262954.Window
