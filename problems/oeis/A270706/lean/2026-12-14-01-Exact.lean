import Base
import Smooth
namespace A270706.Smooth
open Finset
noncomputable section

def mid (D : ℕ) := Ico D (6*D)
def scaleOK (D m : ℕ) := 3*D^2 ≤ m ∧ m ≤ 6*D^2

lemma wt_sum {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) {a : ℕ}
    (_ha : D ≤ a) (ha' : a ≤ 6*D) :
    ∑ d ∈ Ico a (6*D), wt D d m = W D a m := by
  have hd : 0 < (D:ℝ) := by positivity
  have he := sum_Ico_sub (fun d => - W D d m) ha'
  have h6 : W D (↑(6*D:ℕ)) m = 0 :=
    W_right hd (by push_cast; linarith) (by exact_mod_cast hm.2)
  simpa only [wt, h6,neg_zero,zero_sub,neg_neg,neg_sub_neg,Nat.cast_add,Nat.cast_one]
    using he

lemma wt_all {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) :
    ∑ d ∈ mid D, wt D d m = 1 := by
  rw [mid,wt_sum hD hm le_rfl (by omega)]
  exact W_left (by positivity) (by positivity) le_rfl (by exact_mod_cast hm.1)

lemma wt_tail {D m k : ℕ} (hD : 0 < D) (hm : scaleOK D m) (hk : 0 < k) :
    ∑ d ∈ mid D with k ≤ d, wt D d m = W D k m := by
  rcases le_or_gt k D with h|h
  · rw [filter_true_of_mem (fun d (hd : d ∈ mid D) => h.trans (mem_Ico.mp hd).1),wt_all hD hm]
    exact (W_left (by positivity) (by positivity) (by exact_mod_cast h)
      (by exact_mod_cast hm.1)).symm
  have he : (mid D).filter (k ≤ ·) = Ico k (6*D) := by ext; simp [mid]; omega
  rw [he]
  rcases le_or_gt k (6*D) with hu|hu
  · exact wt_sum hD hm h.le hu
  rw [Ico_eq_empty_of_le hu.le,sum_empty]
  exact (W_right (by positivity) (by exact_mod_cast hu.le) (by exact_mod_cast hm.2)).symm

lemma flip_sum {D m : ℕ} (hD : 0 < D) (hm : m%8=1) :
    2 * ∑ k ∈ m.divisors, W D k m * chi k = (total m:ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have h (k : ℕ) (hk : k ∈ m.divisors) := (Nat.mem_divisors.mp hk).1
  have h' (k : ℕ) (hk : k ∈ m.divisors) : m/k ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (h k hk),hm0⟩
  have eq : ∑ k ∈ m.divisors, W D k m * chi k =
      ∑ k ∈ m.divisors, W D (m/k:ℕ) m * chi k := by
    symm
    apply sum_bij' (fun k _ => m/k) (fun k _ => m/k) h' h'
      (fun k hk => Nat.div_div_self (h k hk) hm0)
      (fun k hk => Nat.div_div_self (h k hk) hm0)
    intro k hk
    rw [chi_complement hm (h k hk)]
  rw [two_mul,eq,←eq, total,Int.cast_sum]
  conv_lhs => rhs; rw [eq]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk0 := Nat.pos_of_mem_divisors hk
  have he0 := Nat.pos_of_mem_divisors (h' k hk)
  have hf := W_flip (D := D) (d := k) (e := (m/k:ℕ)) (by positivity)
    (by positivity) (by positivity)
  rw [←Nat.cast_mul,Nat.mul_div_cancel' (h k hk)] at hf
  rw [←add_mul,hf,one_mul]

theorem smooth_exact {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) (h8 : m%8=1) :
    2 * ∑ d ∈ mid D, wt D d m * truncSum d m = (total m:ℝ) := by
  rw [←flip_sum hD h8]
  have hm0 : 0 < m := by omega
  simp only [trunc_eq hm0,Int.cast_sum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [←wt_tail hD hm (Nat.pos_of_mem_divisors hk),sum_filter,sum_mul]
  simp only [Int.cast_ite,Int.cast_zero,mul_sum,mul_ite,mul_zero,ite_mul,zero_mul]
end
end A270706.Smooth
