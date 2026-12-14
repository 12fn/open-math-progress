import R3au
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def halfVal (b m : ℕ) : ℝ :=
  if m < b/m then (chi 1 m:ℝ) else if m = b/m then (chi 1 m:ℝ)/2 else 0

def far (X b : ℕ) : ℝ := ∑ m ∈ b.divisors with X < m, halfVal b m

theorem complement_chi {b : ℕ} (hb : b%8=1) (hm : m ∣ b) :
    chi 1 (b/m) = chi 1 m := by
  have hv : m*(b/m)%8 = 1 := by rw [Nat.mul_div_cancel' hm,hb]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → b.val = a.val := by decide
  have he : b/m%8 = m%8 := hh ⟨m%8,by omega⟩ ⟨b/m%8,by omega⟩ hv
  simp only [chi,valid,he]

theorem half_val {b : ℕ} (hb : b%8=1) (hm : m ∣ b) :
    halfVal b m + halfVal b (b/m) = (chi 1 m:ℝ) := by
  rw [halfVal,halfVal,Nat.div_div_self hm (by omega),complement_chi hb hm]
  rcases lt_trichotomy m (b/m) with h|h|h
  · simp [h,h.not_gt,h.ne']
  · rw [if_neg (by omega : ¬ m < b/m),if_pos h,if_neg (by omega : ¬ b/m < m),if_pos h.symm]
    ring
  · simp [h,h.not_gt,h.ne']

theorem half_sum {b : ℕ} (hb : b%8=1) :
    ∑ m ∈ b.divisors, halfVal b m = (DivSum.sigma 1 b:ℝ)/2 := by
  have he (m : ℕ) (hm : m ∈ b.divisors) : b/m ∈ b.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1,by omega⟩
  have hv (m : ℕ) (hm : m ∈ b.divisors) : b/(b/m) = m :=
    Nat.div_div_self (Nat.mem_divisors.mp hm).1 (by omega)
  have hh : (∑ m ∈ b.divisors, halfVal b (b/m)) = ∑ m ∈ b.divisors, halfVal b m :=
    sum_bij' (fun m _ => b/m) (fun m _ => b/m) he he hv hv (fun _ _ => rfl)
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [← hh]
  rw [← sum_add_distrib,DivSum.sigma,Int.cast_sum]
  exact sum_congr rfl fun _ hm => half_val hb (Nat.mem_divisors.mp hm).1

theorem near_far {b : ℕ} (hb : b%8=1) (hx : X^2 < b) :
    near X b + far X b = (DivSum.sigma 1 b:ℝ)/2 := by
  rw [← half_sum hb]
  have he := sum_filter_add_sum_filter_not b.divisors (fun m => m ≤ X) (halfVal b)
  simp only [not_le] at he
  rw [← he]
  apply congrArg (· + far X b)
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,hl⟩ := mem_filter.mp hm
  have ho := Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
  have ht := (Nat.pow_le_pow_left hl 2).trans_lt hx
  have hu : m < b/m := by nlinarith
  rw [halfVal,if_pos hu]


theorem pool_sigma (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ pool n H Z, (DivSum.sigma 1 (Sift.residual n i):ℝ) ≤ 8 := by
  let S := (pool n H Z).image (point n)
  have h : ∀ x ∈ S, eligible n x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact phase_spec hn (pool_lt hi)
  have hv := second_bound hf h
  unfold total S at hv
  rw [sum_image (by intro i _ j _ hij; unfold point at hij; omega)] at hv
  unfold Sift.residual
  unfold point at hv
  exact_mod_cast hv

theorem pool_size (hn : (4*H)^4 ≤ n) (hx : X ≤ H) (hi : i < H) :
    X^2 < Sift.residual n i := by
  have hp : phase n + 2*i < 2*H := by unfold phase; split <;> omega
  have he := Nat.pow_le_pow_left hp.le 4
  have ht := (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  rw [mul_pow] at he hn
  unfold Sift.residual
  omega

theorem pool_far (hn : (4*H)^4 ≤ n) (hx : X ≤ H) (hf : ¬GoalAt n) (Z : ℕ) :
    (∑ i ∈ pool n H Z, near X (Sift.residual n i)) +
      ∑ i ∈ pool n H Z, far X (Sift.residual n i) ≤ 4 := by
  have he := pool_sigma (le_trans (Nat.pow_le_pow_left (by omega) 4) hn : (2*H)^4 ≤ n) hf Z
  rw [← sum_add_distrib]
  have ht (i : ℕ) (hi : i ∈ pool n H Z) := near_far
    (show (Sift.residual n i)%8=1 by unfold Sift.residual; omega)
    (pool_size hn hx (pool_lt hi))
  rw [sum_congr rfl ht,← sum_div]
  linarith only [he]

end
end Straight

end A262954
