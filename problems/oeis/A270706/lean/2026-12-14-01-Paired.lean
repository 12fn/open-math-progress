import KernelSum
namespace A270706.Grid
open Finset Real Filter
noncomputable section
open scoped Classical

open Smooth (mid scaleOK W wt wt_tail W_flip)
def mate (m : ℕ) (f : ℕ → ℂ) (d : ℕ) := f d + f (m/d)

lemma pair_W {D m : ℕ} (hD : 0 < D) (hm : m ≠ 0) (f : ℕ → ℂ) :
    ∑ d ∈ m.divisors, (W D d m:ℂ)*mate m f d = ∑ d ∈ m.divisors, f d := by
  have h (k : ℕ) (hk : k ∈ m.divisors) := (Nat.mem_divisors.mp hk).1
  have h' (k : ℕ) (hk : k ∈ m.divisors) : m/k ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (h k hk),hm⟩
  have eq : ∑ d ∈ m.divisors, (W D d m:ℂ)*f (m/d) =
      ∑ d ∈ m.divisors, (W D (m/d:ℕ) m:ℂ)*f d := by
    apply sum_bij' (fun d _ => m/d) (fun d _ => m/d) h' h'
      (fun d hd => Nat.div_div_self (h d hd) hm)
      (fun d hd => Nat.div_div_self (h d hd) hm)
    intro d hd
    rw [Nat.div_div_self (h d hd) hm]
  simp only [mate,mul_add,sum_add_distrib]
  rw [eq,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk0 := Nat.pos_of_mem_divisors hk
  have he0 := Nat.pos_of_mem_divisors (h' k hk)
  have hf := W_flip (D := D) (d := k) (e := (m/k:ℕ)) (by positivity)
    (by positivity) (by positivity)
  rw [←Nat.cast_mul,Nat.mul_div_cancel' (h k hk)] at hf
  rw [←add_mul,←Complex.ofReal_add,hf,Complex.ofReal_one,one_mul]

def halfSum (m u : ℕ) (f : ℕ → ℂ) :=
  ∑ d ∈ m.divisors with d ≤ u, mate m f d

lemma pair_exact {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) (f : ℕ → ℂ) :
    ∑ u ∈ mid D, (wt D u m:ℂ)*halfSum m u f = ∑ d ∈ m.divisors, f d := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm.1
  rw [←pair_W hD hm0.ne']
  simp only [halfSum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [←wt_tail hD hm (Nat.pos_of_mem_divisors hk),Complex.ofReal_sum,sum_filter,sum_mul]
  simp only [mul_ite,mul_zero,ite_mul,zero_mul]

lemma paired_expansion {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) (h8 : m%8=1)
    (z b : ℂ) :
    ∑ u ∈ mid D, (wt D u m:ℂ)*halfSum m u (coeff z b) =
      z^(offending m).card * splitProd b m := by
  rw [pair_exact hD hm,weighted_expansion h8]

end
end A270706.Grid
