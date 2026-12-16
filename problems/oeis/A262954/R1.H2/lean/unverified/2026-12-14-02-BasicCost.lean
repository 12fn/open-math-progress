import Narrow
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open OMA.S_oeis_a262954 (a)
open Majority (row)

def oriented (α β : ℝ) := |α|≤1 ∧ |β|≤1
def factor (α β : ℝ) (d : ℕ) := (α*chi 1 d + β*chi 2 d) * chi 2 d

theorem oriented.fee (hv : oriented α β) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |α*x+β*y| ≤ x+y := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
  exact add_le_add (mul_le_of_le_one_left hx hv.1) (mul_le_of_le_one_left hy hv.2)

theorem amp_chi (c d : ℕ) : |(chi c d:ℝ)| = 1 := by
  unfold chi;split <;> norm_num

theorem oriented.factor_bound (hv : oriented α β) (d : ℕ) :
    |factor α β d| ≤ 2 := by
  rw [factor,abs_mul,amp_chi,mul_one]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,amp_chi,amp_chi,mul_one,mul_one]
  linarith only [hv.1,hv.2]

theorem factor_at (α β : ℝ) (d : ℕ) :
    factor α β d * chi 2 d = α * chi 1 d + β * chi 2 d := by
  unfold factor
  have he : (chi 2 d:ℝ) * chi 2 d = 1 := by unfold chi;split <;> norm_num
  rw [mul_assoc,he,mul_one]

def norms (n i : ℕ) (α β : ℝ) :=
  α * sigma 1 (res n i) + β * sigma 2 (res n i)

theorem oriented.norms_le (hv : oriented α β) (h : i^4<n) (hi : i ∈ range H) :
    |norms n i α β| ≤ 4*((atX n i).ncard:ℝ) +
        if i ∈ Full.skipped n (range H) then 4 else 0 := by
  have he : res n i % 2 = 1 := by unfold res;omega
  apply (hv.fee (by exact_mod_cast sigma_nonneg (Or.inl rfl) he :
    (0:ℝ) ≤ sigma 1 (res n i)) (by exact_mod_cast sigma_nonneg (Or.inr rfl) he :
    (0:ℝ) ≤ sigma 2 (res n i))).trans
  have hp := atX_lower h
  split at hp
  · rename_i hh
    rw [if_pos (show i∈Full.skipped n (range H) from mem_filter.mpr ⟨hi,h,_,hh⟩)]
    exact_mod_cast hp
  have hh : (sigma 1 (res n i):ℝ)+sigma 2 (res n i) ≤ 4*((atX n i).ncard:ℝ)+0 := by
    exact_mod_cast hp
  exact hh.trans (add_le_add le_rfl (by split <;> norm_num))

def budget (n : ℕ) := 4*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n)

theorem oriented.all_norms (hv : oriented α β) (hn : 40000000<n) :
    ∑ i ∈ range (height n), |norms n i α β| ≤ budget n := by
  apply (sum_le_sum fun i hi => hv.norms_le ((Wide.setup hn).lt (mem_range.mp hi)) hi).trans
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show Full.skipped n (range (height n)) ⊆ range (height n)
      from filter_subset ..),sum_const,nsmul_eq_mul]
  unfold budget LogBound.tau
  rw [mul_add,mul_comm _ (4:ℝ)]
  exact_mod_cast (Nat.add_le_add (Nat.mul_le_mul_left 4 (sum_atX n (range (height n))))
    (Nat.mul_le_mul_left 4 (Full.skipped_bound (by omega : 0<n) (range (height n)))))

end
end A262954.Window
