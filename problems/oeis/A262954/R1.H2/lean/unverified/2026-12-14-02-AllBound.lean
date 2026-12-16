import ByBase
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

theorem four_geom (B : ℕ) : ∑ j ∈ range (B+1), 4^j ≤ 2*4^B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem all_small (h : 2^63≤2*B) :
    (atMostOne B).card ≤ 2^(3*B)*(1+128*outerRate (4*B)) := by
  apply ((card_le_card (by_base B)).trans (card_union_le ..)).trans
  rw [mul_add,mul_one]
  apply Nat.add_le_add (short_block_count _) (card_biUnion_le.trans _)
  apply (sum_le_sum fun j hj => full_count h (Nat.le_of_lt_succ (mem_range.mp hj))).trans
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ (four_geom B)).trans
  have he : 2^B*4^B = 2^(3*B) := by rw [← mul_pow,pow_mul];rfl
  change 64*outerRate (4*B)*2^B*(2*4^B) ≤ _
  rw [← he]
  exact le_of_eq (by ring)

end
end A262954.Window
