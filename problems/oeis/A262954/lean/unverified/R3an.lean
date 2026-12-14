import R3am
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def redPrefix (Z X : ℕ) (v : ℝ) :=
  ∑ p ∈ ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v),
    g p * Real.log p

theorem redPrefix_bound (hz : 0 < Z) (hx : 0 < X) (hv : v ≤ Real.log X) :
    |redPrefix Z X v - max (v - Real.log Z) 0| ≤ 2*C := by
  rcases le_or_gt (Real.log Z) v with h|h
  · have ht := (Real.log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ Z)).trans h
    let Y := min X ⌊Real.exp v⌋₊
    obtain ⟨hy,hl,hu⟩ := floor_log hx ht
    rw [min_eq_left hv] at hu
    have he : ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v) =
        logPrimes X v \ primes Z := by
      ext p
      simp only [mem_sdiff,mem_primes,logPrimes,mem_filter,mem_ps]
      grind
    have hm : primes Z ⊆ logPrimes X v := by
      intro p hp
      obtain ⟨ha,hb,hc⟩ := mem_primes.mp hp
      have hj : Z ≤ X := by
        exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hz : (0:ℝ) < Z)
          (by exact_mod_cast hx)).mp (h.trans hv)
      exact mem_filter.mpr ⟨mem_primes.mpr ⟨ha,hb,hc.trans hj⟩,
        (Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast hc : (p:ℝ) ≤ Z)).trans h⟩
    rw [redPrefix,he,sum_sdiff_eq_sub hm,max_eq_left (sub_nonneg.mpr h)]
    have hg := logPrimes_ge hx ht
    rw [min_eq_left hv] at hg
    have hh := (Q_bounds hz).1
    have hi := (Q_bounds hz).2
    unfold Q at hh hi
    rw [abs_le]
    constructor
    · linarith only [hg,hi]
    · rw [logPrimes_eq]
      linarith only [g_sum hy,hl,hh,C_ge]
  · have he : ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hl := (mem_ps.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have ht := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z)
        (by exact_mod_cast hl.le : (Z:ℝ) ≤ p)
      exact h.not_ge (ht.trans (mem_filter.mp hp).2)
    rw [redPrefix,he,sum_empty,max_eq_right (by linarith),sub_zero,abs_zero]
    linarith [C_ge]


theorem red_swap (Z X : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    redTerm (ps Z X) a t =
    ∑ d ∈ (ps Z X).powerset, w a d * redPrefix Z X (t-height d) := by
  simp only [redTerm,part,redPrefix,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter (s := (ps Z X).filter (fun p => p%4=3))]
  refine sum_congr rfl fun p _ => ?_
  simp only [cut,le_sub_iff_add_le,add_comm (height d)]
  split <;> ring

theorem red_bound (hz : 0 < Z) (hx : 0 < X) (a : ℕ → ℝ) (ht : t ≤ Real.log X) :
    redTerm (ps Z X) a t ≤ area (ps Z X) a (t-Real.log Z) + 2*C*V (ps Z X) a := by
  rw [red_swap,← sub_le_iff_le_add',area,V,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,ramp,sub_right_comm t]
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_comm (2*C)]
  exact mul_le_mul_of_nonneg_left (redPrefix_bound hz hx
    ((sub_le_self t (height_nn ps_pos hd)).trans ht)) (abs_nonneg _)

def loss (Z X : ℕ) (a : ℕ → ℝ) := (2*C+16*(Real.log X+7)/Z)*V (ps Z X) a

theorem delay (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a) (ht : t ≤ Real.log X)
    (hh : ∀ v, 0 ≤ v → v ≤ t - Real.log Z → 0 ≤ part (ps Z X) a v) :
    area (ps Z X) a t - area (ps Z X) a (t-Real.log Z) - loss Z X a ≤
      t*part (ps Z X) a t := by
  unfold loss
  linarith only [worst hz hx ha hh,red_bound hz hx a ht]

end
end Straight

end A262954
