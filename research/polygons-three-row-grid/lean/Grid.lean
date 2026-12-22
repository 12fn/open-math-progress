import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
namespace ThreeRows

lemma shuffle (m i j : ℕ) (hi : i ≤ m) :
    (i+j).choose i = ∑ k ∈ range (m+1), i.choose k * j.choose k := by
  rw [Nat.add_comm i j, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => j.choose a * i.choose b)]
  refine (sum_subset (s₁ := range (i+1)) (s₂ := range (m+1))
    (f := fun k => i.choose k * j.choose k) (range_mono (by omega)) ?_).symm.trans ?_ |>.symm
  · intro k _ hk
    simp only [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (show i < k by omega), zero_mul]
  · refine sum_congr rfl ?_
    intro k hk
    simp only [mem_range] at hk
    rw [Nat.choose_symm (show k ≤ i by omega), mul_comm]

variable {R : Type*} [CommSemiring R]

lemma row (m k : ℕ) (hk : k ≤ m) (t : R) :
    ∑ i ∈ range (m+1), (m.choose i : R) * t^i * (i.choose k : R) =
    (m.choose k : R) * t^k * (1+t)^(m-k) := by
  let f := fun i => (m.choose i : R) * t^i * (i.choose k : R)
  rw [← sum_range_add_sum_Ico f (show k ≤ m+1 by omega)]
  have hz : ∑ i ∈ range k, f i = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hz, zero_add, sum_Ico_eq_sum_range, show m+1-k = m-k+1 by omega,
    add_comm (1 : R), add_pow, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  dsimp [f]
  have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := m) (Nat.le_add_right k i))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at e
  rw [pow_add, one_pow]
  calc
    _ = ((m.choose (k+i) : R) * ((k+i).choose k : R)) * (t^k*t^i) := by ring
    _ = _ := by rw [e]; ring

def core (m : ℕ) (t : R) :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
    ((m.choose i : R) * t^i) * ((m.choose j : R) * t^j) * ((i+j).choose i : R)

theorem collapse (m : ℕ) (t : R) :
    core m t = ∑ k ∈ range (m+1), ((m.choose k : R) * t^k * (1+t)^(m-k))^2 := by
  let g := fun i k => (m.choose i : R) * t^i * (i.choose k : R)
  calc
    core m t = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), ∑ k ∈ range (m+1),
        g i k * g j k := by
      refine sum_congr rfl ?_
      intro i hi
      refine sum_congr rfl ?_
      intro j _
      rw [shuffle m i j (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.cast_sum, mul_sum]
      refine sum_congr rfl ?_
      intro k _
      rw [Nat.cast_mul]
      dsimp [g]
      ring
    _ = ∑ i ∈ range (m+1), ∑ k ∈ range (m+1), ∑ j ∈ range (m+1),
        g i k * g j k := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k hk
      rw [← row m k (Nat.le_of_lt_succ (mem_range.mp hk)) t, sq, sum_mul]
      exact sum_congr rfl (fun i _ => (mul_sum _ _ _).symm)

theorem cleared (m : ℕ) (t x y : R) (h : t*y = x) (u : (1+t)*y = 1) :
    ((1+2*t)^2 * core m t) * y^(2*(m+1)) =
    (1+x)^2 * ∑ k ∈ range (m+1), (m.choose k : R)^2 * x^(2*k) := by
  have side : (1+2*t)*y = 1+x := by
    calc
      _ = (1+t)*y+t*y := by ring
      _ = _ := by rw [u,h]
  rw [collapse, show 2*(m+1)=2+ m*2 by ring, pow_add, pow_mul,
    mul_mul_mul_comm, ← mul_pow, side, sum_mul]
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  have ek := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← mul_pow, show 2*k=k*2 by ring, pow_mul x, ← mul_pow]
  congr 1
  calc
    _ = (m.choose k : R) * (t*y)^k * ((1+t)*y)^(m-k) := by
      rw [mul_pow, mul_pow, show y^m = y^k*y^(m-k) by rw [← pow_add,Nat.add_sub_of_le ek]]; ring
    _ = _ := by rw [h, u, one_pow, mul_one]

noncomputable def D := Real.pi * Real.sqrt ((445+199*Real.sqrt 5)/2)

theorem enclosure : 66.27113294 < D ∧ D < 66.27113295 := by
  have s := Real.sq_sqrt (show (5 : ℝ) ≥ 0 by norm_num)
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have slo : 2.23606797749978 < Real.sqrt 5 := by
    by_contra! h
    nlinarith
  have shi : Real.sqrt 5 < 2.23606797749980 := by
    by_contra! h
    nlinarith
  let x := (445+199*Real.sqrt 5)/2
  have e := Real.sq_sqrt (show 0 ≤ x by unfold x; positivity)
  have a := Real.sqrt_nonneg x
  have lo : 21.0947567836 < Real.sqrt x := by
    by_contra! h
    unfold x at *
    nlinarith
  have hi : Real.sqrt x < 21.0947567837 := by
    by_contra! h
    unfold x at *
    nlinarith
  constructor
  · have p := Real.pi_gt_d20
    change _ < Real.pi * Real.sqrt x
    nlinarith [mul_pos (sub_pos.mpr p) (sub_pos.mpr lo)]
  · have p := Real.pi_lt_d20
    change Real.pi * Real.sqrt x < _
    nlinarith [mul_pos (sub_pos.mpr p) (show Real.sqrt x > 0 by linarith)]


theorem saddle (s : ℝ) (hs : s^2 = 5) (hp : 2 < s) (hq : s < 3) :
    let r := s-2
    let a := (s-1)/8
    let d := (s+1)/8
    2*r/(1+r) + 2*r/(1-r) = 1 ∧
    (1+r)^2 / (r*(1-r)^2) = ((1+s)/2)^5 ∧
    r/(1+r)^2 = a ∧ r/(1-r)^2 = d ∧
    a*(1-r)/(1+r) = (3-s)/8 ∧ d*(1+r)/(1-r) = (3+s)/8 ∧
    4*(2*(a+d))*(2*a)/r^4 = (445+199*s)/2 := by
  have r0 : 0 < s-2 := by linarith
  have r1 : 0 < 1-(s-2) := by linarith
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> grind

theorem correction (s : ℝ) (hs : s^2 = 5) :
    let a := (s-1)/8
    let d := (s+1)/8
    let b := (3-s)/8
    let e := (3+s)/8
    let c := a-6*a^2
    let f := d+6*d^2
    let X := 2*s/5
    let Y := s+1
    let A := 2*(b+e)
    let B := 6*b
    a*Y - 2*X + (3*A*X^2+B*X*Y)/3 +
    (6*(c+f)*X^2+12*c*X*Y+6*c*Y^2)/24 -
    (15*A^2*X^3+6*A*B*X^2*Y+3*B^2*X*Y^2)/72 =
    (26-11*s)/10 := by
  dsimp only
  grind


-- Evaluate (1) by integer factorials for a small independent kernel test.
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def negCoeff (n k : ℕ) : ℕ :=
  if k+2 ≤ n then binom (2*n+(n-2-k)-1) (n-2-k) else 0

def entry (n : ℕ) : ℕ :=
  ((List.range n).map fun j =>
    binom (n-1) j ^ 2 *
    (negCoeff n (2*j) + 2 * negCoeff n (2*j+1) + negCoeff n (2*j+2))).sum

theorem table : ((List.range 22).map fun i => entry (i+1)) =
    [0,1,8,62,532,4846,45712,441458,4337468,43187630,434602280,4411598154,
    45107210436,464047175770,4799184825632,49860914628042,520109726201420,
    5444641096394926,57176049036449464,602125661090565914,6357215467283967404,
    67274331104623532042] := by decide +kernel
end ThreeRows
#print axioms ThreeRows.cleared
#print axioms ThreeRows.enclosure
#print axioms ThreeRows.saddle
#print axioms ThreeRows.correction
#print axioms ThreeRows.binom_eq
#print axioms ThreeRows.table
