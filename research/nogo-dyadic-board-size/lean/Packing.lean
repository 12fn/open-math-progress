import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Packing

-- n = e-1. The bottom array is nonempty in this file.
def ceilRoot (m : ℕ) := Nat.sqrt (m-1) + 1
def side (n : ℕ) := ceilRoot (53*n) + 20 + ((ceilRoot (53*n) + 20 + 5*n + 5) % 2)
def width (s : ℕ) := (s-7)/8
def height (n k : ℕ) := (n-1)/k + 1

theorem fit (n : ℕ) (hn : n ≥ 1) :
    let s := side n
    let k := width s
    let r := height n k
    let x := 7*s-20 + (19*n+3+7*(r-1))
    let h := 5*n+5
    s ≤ ceilRoot (53*n) + 21 ∧ 2 ≤ k ∧ 8*k+7 ≤ s ∧
    (r-1)*k < n ∧ n ≤ r*k ∧ 8+6*r < s ∧
    ∃ L : ℕ, L ≤ (s-8-6*r)*s ∧ 2*(x+L)+h = s*s := by
  intro s k r x h
  let t := ceilRoot (53*n)
  have root : 53*n ≤ t*t := by
    have := Nat.lt_succ_sqrt (53*n-1)
    change 53*n-1 < t*t at this
    omega
  have big : 8 ≤ t := by
    by_contra! a
    have := Nat.mul_self_le_mul_self (show t ≤ 7 by omega)
    omega
  have sr : s = t + 20 + ((t + 20 + 5*n + 5) % 2) := rfl
  have wk : k = (s-7)/8 := rfl
  have lo : 2 ≤ k := by omega
  have rdef : r = (n-1)/k + 1 := rfl
  have r1 : 1 ≤ r := Nat.succ_pos _
  have start : (r-1)*k < n := by
    rw [rdef, Nat.add_sub_cancel]
    have := Nat.div_mul_le_self (n-1) k
    omega
  have stop : n ≤ r*k := by
    rw [rdef, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ k]
    have := Nat.mod_add_div (n-1) k
    have := Nat.mod_lt (n-1) (show 0 < k by omega)
    omega
  have hr : 2*r ≤ n+1 := by
    have := Nat.mul_le_mul_left (r-1) lo
    omega
  have main : 53*n+40*s ≤ s*s+400 := by
    have := Nat.mul_le_mul_left t (show t+20 ≤ s by omega)
    have := Nat.mul_le_mul_left s (show t+20 ≤ s by omega)
    nlinarith
  have wt : t ≤ 8*k := by omega
  have row : 53*(r-1) ≤ 8*t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    nlinarith [Nat.mul_le_mul_left (r-1) wt]
  have tall : 8+6*r < s := by omega
  have cost : 12*r*s+520 ≤ 12*s+96*n+26*s := by
    have narrow := Nat.mul_le_mul_left (r-1) (show s ≤ 8*k+14 by omega)
    have aux : 168*(r-1)+520 ≤ 26*s := by omega
    nlinarith [Nat.sub_add_cancel r1]
  have fmt : x+27 = 7*s+19*n+3+7*r := by unfold x; omega
  have even : (s*s)%2 = h%2 := by
    have m := Nat.mul_mod s s 2
    unfold h
    rcases Nat.mod_two_eq_zero_or_one s with a | a <;> rw [a] at m <;> omega
  have cap : (s-8-6*r)*s + 8*s + 6*r*s = s*s := by
    have := congrArg (fun i => i*s) (show s-8-6*r+8+6*r = s by omega)
    simpa [Nat.add_mul] using this
  have hv : h = 5*n + 5 := rfl
  have double : 12*r*s = 2*(6*r*s) := by ring
  exact ⟨by change s ≤ t+21; omega, lo, by omega, start, stop, tall,
    (s*s-h)/2-x, by omega, by omega⟩
end Packing
#print axioms Packing.fit
