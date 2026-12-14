import R3ak
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def ps (Z X : ℕ) := (Ioc Z X).filter Nat.Prime

def Valid (Z X : ℕ) (a : ℕ → ℝ) := ∀ p ∈ ps Z X,
  |a p| ≤ 4/p ∧ -(if p%4=3 then g p else 0) ≤ a p

def w (a : ℕ → ℝ) (d : Finset ℕ) := ∏ p ∈ d, a p
def V (P : Finset ℕ) (a : ℕ → ℝ) := ∑ d ∈ P.powerset, |w a d|
def part (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ P.powerset, w a d * cut t (height d)
def area (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ P.powerset, w a d * ramp t d

theorem mem_ps : p ∈ ps Z X ↔ Z < p ∧ p ≤ X ∧ p.Prime := by
  simp only [ps,mem_filter,mem_Ioc,and_assoc]

theorem height_nn (hs : ∀ p ∈ P, 0 < p) (hd : d ∈ P.powerset) :
    0 ≤ height d :=
  sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast hs p (mem_powerset.mp hd hp))

theorem V_nn (P : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ V P a := sum_nonneg fun _ _ => abs_nonneg _

theorem part_neg (hs : ∀ p ∈ P, 0 < p) (a : ℕ → ℝ) (ht : t < 0) :
    part P a t = 0 := by
  refine sum_eq_zero fun d hd => ?_
  rw [cut,if_neg (not_le.mpr (ht.trans_le (height_nn hs hd))),mul_zero]

theorem ps_pos (p : ℕ) (hp : p ∈ ps Z X) : 0 < p := (mem_ps.mp hp).2.2.pos

theorem part_start (hz : 0 < Z) (a : ℕ → ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.log Z) :
    part (ps Z X) a t = 1 := by
  unfold part
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [w,height,cut,ht]
  intro d hd he
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  have ha : Real.log Z < Real.log p :=
    Real.log_lt_log (by exact_mod_cast hz) (by exact_mod_cast (mem_ps.mp (mem_powerset.mp hd hp)).1)
  have hb : Real.log p ≤ height d := single_le_sum
    (fun q hq => Real.log_nonneg (by exact_mod_cast ps_pos q (mem_powerset.mp hd hq))) hp
  rw [cut,if_neg (by linarith),mul_zero]


theorem log_first (hx : 0 < X) (ha : Valid Z X a) :
    ∑ p ∈ ps Z X, |a p| * Real.log p ≤ 4*(Real.log X+7) := by
  have hs : ps Z X ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨ps_pos p hp,(mem_ps.mp hp).2.1⟩
  have hm : ∑ p ∈ ps Z X, Λ p / p ≤ Real.log X+7 := by
    apply le_trans _ (mertens_le hx)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [vonMangoldt_apply_prime (mem_ps.mp hp).2.2]
  have he := mul_le_mul_of_nonneg_right (ha p hp).1
    (Real.log_nonneg (by exact_mod_cast ps_pos p hp : (1:ℝ) ≤ p))
  exact he.trans_eq (by ring)

theorem log_second (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a) :
    ∑ p ∈ ps Z X, |a p|^2 * Real.log p ≤ 16*(Real.log X+7)/Z := by
  have he := mul_le_mul_of_nonneg_left (log_first hx ha) (by positivity : (0:ℝ) ≤ 4/Z)
  apply le_trans _ (he.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sq,← mul_assoc]
  have hl : |a p| ≤ 4/Z := (ha p hp).1.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by exact_mod_cast (mem_ps.mp hp).1.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    (Real.log_nonneg (by exact_mod_cast ps_pos p hp))

theorem V_le (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X) (ha : Valid Z X a) :
    V (ps Z X) a ≤ Real.exp (4*(Real.log X+7)/Real.log Z) := by
  have he : ∑ p ∈ ps Z X, |a p| ≤ 4*(Real.log X+7)/Real.log Z := by
    rw [le_div_iff₀ hl,sum_mul]
    apply le_trans _ (log_first hx ha)
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast (mem_ps.mp hp).1.le))
      (abs_nonneg _)
  apply le_trans _ (Real.exp_le_exp.mpr he)
  rw [Real.exp_sum]
  have hv : V (ps Z X) a = ∏ p ∈ ps Z X, (1+|a p|) := by
    simp only [V,w,abs_prod,prod_one_add]
  rw [hv]
  apply prod_le_prod (by intros; positivity)
  intro p _
  linarith [Real.add_one_le_exp |a p|]

end
end Straight

end A262954
