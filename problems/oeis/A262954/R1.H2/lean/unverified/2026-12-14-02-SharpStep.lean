import Unions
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

def sharpSum (n D Y : ℕ) :=
   ∑ t ∈ (stock Y).divisors, stepB n t * (if t≤D then 1 else 0)

theorem sharp_eq (hs : shallow n D) :
    sharpSum n D D = ∑ q ∈ Icc 1 D,stepB n q := by
  have he : (stock D).divisors.filter (fun d => d≤D) ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨h,h₁⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,h₁⟩
  simp only [sharpSum,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_subset he fun d hd h => ?_
  by_contra hw
  exact h (mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨step_support hs (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hw,(stock_pos D).ne'⟩,(mem_Icc.mp hd).2⟩)

def sharpAt (n D d p : ℕ) :=
  ∑ k ∈ range 4, stepB n (p^(k+1))*(if d*p^(k+1)≤D then 1 else 0)

theorem sharpSum_prime (hp : p.Prime) (n D : ℕ) :
    sharpSum n D p - sharpSum n D (p-1) =
      ∑ d ∈ (stock (p-1)).divisors, stepB n d * sharpAt n D d p := by
  rw [sharpSum,sharpSum,stock_update hp,divisor_product (stock_coprime hp),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,mul_one,add_sub_cancel_right,
    sharpAt,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := Nat.Coprime.of_dvd (Nat.mem_divisors.mp hd).1
    (pow_dvd_pow p (show k+1≤4 from mem_range.mp hk)) (stock_coprime hp)
  rw [step_mul hc,mul_assoc]


theorem sharpSum_one (hp : p≤D) (n : ℕ) :
    sharpSum n D p - sharpSum n D (p-1) =
      ∑ d ∈ (stock D).divisors, stepB n d *
        (if p.Prime ∧ d∣stock (p-1) then sharpAt n D d p else 0) := by
  by_cases h : p.Prime
  · have he : (stock (p-1)).divisors =
      (stock D).divisors.filter (fun d => p.Prime ∧ d∣stock (p-1)) := by
      ext d
      simp [mem_filter,Nat.mem_divisors,(stock_pos D).ne',(stock_pos (p-1)).ne',
        h,and_true,true_and]
      exact fun hd => hd.trans (stock_dvd (by omega))
    simp_rw [mul_ite,mul_zero,← sum_filter,sharpSum_prime h,he]
  simp [sharpSum,stock_same h,h]

theorem sharpSum_range (hy : Z≤Y) (hD : Y≤D) (n : ℕ) :
    sharpSum n D Y - sharpSum n D Z =
      ∑ d ∈ (stock D).divisors, stepB n d * ∑ p ∈ recent Z Y d,sharpAt n D d p := by
  have h : sharpSum n D Y-sharpSum n D Z = ∑ p ∈ Ioc Z Y, (sharpSum n D p - sharpSum n D (p-1)) := by
    induction Y,hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy, Nat.add_sub_cancel,← ih (by omega)]
      ring
  rw [h,sum_congr rfl (fun p hp => sharpSum_one ((mem_Ioc.mp hp).2.trans hD) n),sum_comm]
  exact sum_congr rfl fun d _ => by rw [recent,sum_filter,← mul_sum]

end
end A262954.Window
