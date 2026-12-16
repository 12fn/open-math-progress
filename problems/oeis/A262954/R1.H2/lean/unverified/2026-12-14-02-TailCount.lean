import EnergyCost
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

theorem energy_to_count {f : ℕ → ℝ} (hs : S ⊆ range N) (hh : 0<H) (he : 0<E)
    (hf : ∀ n ∈ S, f n ≤ -((H:ℝ)*(1/E)))
    (hv : ∑ n ∈ range N, (f n)^2 ≤ 2^22*(N:ℝ)*H*(b+3)^19*P) :
    H*S.card ≤ N*(2^22*(b+3)^19*P*E^2) := by
  have ht : (S.card:ℝ)*(H*(1/(E:ℝ)))^2 ≤ ∑ n ∈ range N,(f n)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _))
    refine sum_le_sum fun n hn => ?_
    rw [← sq_abs (f n)]
    exact pow_le_pow_left₀ (by positivity) ((le_neg.mpr (hf n hn)).trans (neg_le_abs _)) _
  have ht' := mul_le_mul_of_nonneg_right (ht.trans hv) (show (0:ℝ)≤(E:ℝ)^2 by positivity)
  rw [mul_assoc,← mul_pow,mul_assoc,one_div,inv_mul_cancel₀ (by positivity),mul_one] at ht'
  have hr : (H:ℝ)*S.card ≤ N*(2^22*((b:ℝ)+3)^19*P*E^2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by positivity)
    convert ht' using 1 <;> ring
  exact_mod_cast hr

def tailRate (b w : ℕ) := 2^22*(b+3)^19*spend w*invU w^2
def strong (b w : ℕ) := {n ∈ range (2^b) |
  longSum b w n ≤ -((horiz b:ℝ)*(1/invU w))}

theorem strong_bound (g : LargeAt n w) :
    horiz (bits n)*(strong (bits n) w).card ≤ 2^bits n*tailRate (bits n) w := by
  have hw := g.wide
  have hl := g.linear
  have hr : 0 < startQ (bits n) w := (by decide : 0<2).trans_le (g.zone.trans g.qzone)
  have he := energy_scaled (by omega : 2≤bits n) hr (spend_pos hw) g.full.2
  unfold tailRate
  apply energy_to_count (f:=longSum (bits n) w) (filter_subset ..)
    (by unfold horiz;positivity) (invU_pos hw) (fun i h => (mem_filter.mp h).2)
  rw [Nat.cast_pow]
  exact he

end
end A262954.Window
