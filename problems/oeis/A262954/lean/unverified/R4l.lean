import R4k
import R4g
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

theorem line_sum {α : Type} [AddCommMonoid α] (hr : r < m) (f : ℕ → α) (H : ℕ) :
    ∑ i ∈ range (len m H r), f (r+m*i) = ∑ u ∈ line H m r, f u := by
  have hp : 0 < m := by omega
  refine sum_bij' (fun i _ => r+m*i) (fun u _ => u/m) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((len_spec hr).mp (mem_range.mp hi)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
  · intro u hu
    obtain ⟨hu,h⟩ := mem_filter.mp hu
    exact mem_range.mpr ((len_spec hr).mpr (by rw [← h,Nat.mod_add_div]; exact mem_range.mp hu))
  · intro i _
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,zero_add]
  · intro u hu
    rw [← (mem_filter.mp hu).2,Nat.mod_add_div]

theorem predict_le (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hy : Y ≤ Z^K) (X : ℕ) :
    |(predict n Z X Y:ℝ)| ≤ cap K := by
  have hs : modSet Z X Y ⊆ roughSet Z Y := by
    intro d hd
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact mem_rough.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl,hu,hr⟩
  rw [predict,Rat.cast_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
    (absolute_cap hg hk hy)

theorem signal_le (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hy : Y ≤ Z^K)
    (hm : smooth Z m) (hr : r < m) (hn : (2*H)^4 ≤ n)
    (hi : i < len m H r) (X : ℕ) :
    ‖signal n m r Z X Y i‖ ≤ 2^K+(cap K:ℝ) := by
  rw [signal_eq hg.1 hm hn ((len_spec hr).mp hi),Complex.norm_ratCast,Rat.cast_sub]
  apply le_trans (abs_sub ..)
  refine add_le_add ?_ (predict_le hg hk hy _)
  rw [← Rat.cast_abs]
  exact_mod_cast Bands.window_le hg.1 hk X Y (r+m*i)

theorem rounding_error (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hy : Y ≤ Z^K)
    (hm : smooth Z m) (hr : r < m) (hn : (2*H)^4 ≤ n) (X : ℕ) :
    ‖(diff n H m r Z X Y:ℂ) -
      ∑ i ∈ range (len m H r), signal n m r Z X Y i‖ ≤ cap K := by
  rw [sum_congr rfl (fun i hi => signal_eq hg.1 hm hn ((len_spec hr).mp (mem_range.mp hi)) X Y),
    ← Rat.cast_sum,sum_sub_distrib,line_sum hr,← Bands.signed_eq hn,sum_const,card_range,
    nsmul_eq_mul,diff,← Rat.cast_sub]
  rw [show (signed n H Z X Y m r - H/(m:ℚ)*predict n Z X Y) -
      (signed n H Z X Y m r - len m H r*predict n Z X Y) =
      ((len m H r:ℚ)-H/m)*predict n Z X Y by ring]
  rw [Complex.norm_ratCast,Rat.cast_mul,abs_mul]
  have he : |(((len m H r:ℚ)-H/m:ℚ):ℝ)| ≤ 1 := by
    rw [← Rat.cast_abs]
    exact_mod_cast len_error (H:=H) (r:=r) (by omega : 0 < m)
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (predict_le hg hk hy _)


theorem smooth_error (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hy : Y ≤ Z^K)
    (hm : smooth Z m) (hr : r < m) (hn : (2*H)^4 ≤ n) (X : ℕ)
    (hw : 0 < W) (ha : A+q*W = len m H r) :
    ‖(diff n H m r Z X Y:ℂ) - low n m r Z X Y W A q‖ ≤
      cap K + q*(W:ℝ)*(2^K+cap K) + Y*cap K * ((A:ℝ)*(1/2)^q) := by
  have he := smear_error hw (fun i hi => signal_le hg hk hy hm hr hn hi X)
    (by omega : 0+A+q*W ≤ len m H r)
  rw [show len m H r-A = q*W by omega,Nat.cast_mul] at he
  have ht := add_le_add (add_le_add (rounding_error hg hk hy hm hr hn X) he)
    (high_error hg hk hy hw m r X A q)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (smear W A q (signal n m r Z X Y) 0) _).trans
    ((add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _
      (∑ i ∈ range (len m H r), signal n m r Z X Y i) _) _).trans ht)

def steps (j K : ℕ) := K*2^j + (8*(K+7)+1) + (240*j+130)
def shrink (j K : ℕ) := 2^(240*j+130)*cap K
def shrinkQ (j K : ℕ) := shrink j K * steps j K
def width (H m j K : ℕ) := H/(m*shrinkQ j K)
def inside (H m r j K : ℕ) := len m H r - steps j K * width H m j K

theorem cap_lower (K : ℕ) : 2^K ≤ cap K :=
  Nat.pow_le_pow_right (by decide) (by omega : K ≤ 8*(K+7)+1)

theorem shrink_pos (j K : ℕ) : 0 < shrink j K := by
  have := cap_pos K
  unfold shrink
  positivity

theorem steps_pos (j K : ℕ) : 0 < steps j K := by unfold steps; omega

theorem shrinkQ_pos (j K : ℕ) : 0 < shrinkQ j K :=
  Nat.mul_pos (shrink_pos ..) (steps_pos ..)

theorem shrink_bound (hj : K ≤ j) : shrink j K ≤ cutoff j^498 := by
  rw [shrink,cap,← pow_add,cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by have := Nat.lt_two_pow_self (n:=j); omega)

theorem high_decay (hy : Y ≤ (cutoff j)^K) :
    (Y:ℝ)*cap K*(1/2)^steps j K ≤ 1/(2:ℝ)^(240*j+130) := by
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : Y * cap K * 2^(240*j+130) ≤ 2^steps j K := by
    rw [steps,pow_add 2 (K*2^j+(8*(K+7)+1)),pow_add 2 (K*2^j),cap]
    have ht : Y ≤ 2^(K*2^j) := by rw [mul_comm K, pow_mul]; exact hy
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
  exact_mod_cast he

end
end LowFreq


end A262954
