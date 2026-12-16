import TargetRed
namespace TernaryBound
open Finset

def seed (x : ℕ) : ℕ :=
  if 12 ≤ x then 1098 + 168 * (x-12)
  else [0,1,6,18,46,101,185,303,438,599,762,930][x]?.getD 0

def trinum : ℕ → ℕ → ℕ
  | 0, x => seed x
  | j+1, x => trinum j x + trinum j (x-1) + trinum j (x-2)

def lane (b z j : ℕ) := z / b^j % b

lemma lane_zero (b z : ℕ) : lane b z 0 = z % b := by simp [lane]
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j := by
  rw [lane, lane, pow_succ', Nat.div_div_eq_div_mul]

lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n := by
  induction n generalizing x y with
  | zero =>
    have h₀ := h 0 le_rfl
    simp only [lane_zero] at h₀ ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h₀]
  | succ n ih =>
    have h₀ := h 0 (Nat.zero_le _)
    simp only [lane_zero] at h₀
    rw [lane_succ, lane_succ, lane_succ, Nat.add_div, if_neg (by omega), add_zero]
    apply ih
    intro i hi
    rw [← lane_succ, ← lane_succ]
    exact h (i+1) (by omega)
    omega

lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1) := by
  cases i with
  | zero => simp [lane_zero] at h ⊢; exact h.symm
  | succ i => rw [lane_succ, Nat.mul_div_cancel_left _ hb, Nat.succ_sub_one]

def pack (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => seed i + b*pack b n (i+1)

lemma small_seed {i : ℕ} (hi : i ≤ 1800) : seed i ≤ 310000 := by
  unfold seed
  split
  · omega
  · interval_cases i <;> decide

lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 1801)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    have hs := lt_of_le_of_lt (small_seed (i := i) (by omega)) hb
    rw [pack]
    cases j with
    | zero => rw [lane_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, add_zero]
    | succ j =>
      rw [lane_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add,
        ih (by omega) (by omega), show i+1+j=i+(j+1) by omega]

