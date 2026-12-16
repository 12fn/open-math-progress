import Ceiling
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Majority (spanT)
open Wide (grid height)
open Spectrum (bits)
def cost (n : ℕ) := (4*(Nat.log 2 (bits n):ℝ)+54)^14 * ((bits n:ℝ)+2)^8
def limit (n : ℕ) := 8*42^11*cost n*(49200*bits n)

theorem cost_nonneg (n : ℕ) : 0≤cost n := by unfold cost;positivity
theorem limit_nonneg (n : ℕ) : 0≤limit n := by unfold limit cost;positivity

theorem light_cost (hn : 40000000<n) (hw : shallow n (2*spanT n)) (hx : X≤2*spanT n) :
    rootLight n X ≤ cost n := by
  have hs : shallow n X := fun p hp hl => hw p hp (hl.trans hx)
  have hh : har X ≤ (bits n:ℝ)+2 :=
    ((har_mono (span_bit hn hx)).trans (har_pow _)).trans_eq (by push_cast;ring)
  exact (light_bound hs).trans (mul_le_mul (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14)
    (pow_le_pow_left₀ (by unfold har;positivity) hh 8) (by positivity) (by positivity))

theorem amp_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hi : i≤height n) (c : ℕ) :
    amp c n X i (grid n) ≤ limit n := by
  apply (amp_bound (reach n) (hi.trans (ceiling_height n)) (Wide.grid_pos n) (span_dist hn hx) c).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (light_cost hn hw hx) (by positivity))
    (amp_scale n) (by positivity) (by have := cost_nonneg n; positivity)

theorem front_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hi : i≤height n) : |Wide.front n i X| ≤ 2*limit n := by
  rw [two_mul]
  exact (front_le ..).trans (add_le_add (amp_limit hn hw hx hi _) (amp_limit hn hw hx hi _))

theorem packet_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hb : b≤height n) :
    |(Wide.packet n X a b).re| ≤ (↑(b-a:ℕ):ℝ)*(2*limit n) := by
  rw [Wide.packet_eq hw hx]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    front_limit hn hw hx ((mem_Ico.mp hi).2.le.trans hb)).trans_eq (by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]))

end
end A262954.Window
