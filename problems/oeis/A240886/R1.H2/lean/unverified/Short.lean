import Convolve
namespace TernaryBound.Short
open Finset
def seed (x : ℕ) := x

def trinum : ℕ → ℕ → ℕ
  | 0, x => seed x
  | j+1, x => trinum j x + trinum j (x-1) + trinum j (x-2)

def pack (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => seed i + b*pack b n (i+1)

lemma small_seed {i : ℕ} (hi : i ≤ 410) : seed i ≤ 310000 := by unfold seed; omega

lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 411)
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

def rad : ℕ := 2^700
def table (k : ℕ) := pack rad 411 0 * (1+rad+rad^2)^k
lemma trinum_zero (k : ℕ) : trinum k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trinum, ih]

lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 410) :
    trinum k i ≤ 310000 * 3^k := by
  induction k generalizing i with
  | zero => simpa [trinum] using small_seed hi
  | succ k ih =>
    rw [trinum, pow_succ, ← mul_assoc]
    have h₁ := ih (i := i-1) (by omega)
    have h₂ := ih (i := i-2) (by omega)
    have h₃ := ih hi
    omega

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 2000 in
lemma table_lane {k : ℕ} (hk : k ≤ 410) (i : ℕ) (hi : i ≤ 410) :
    lane rad (table k) i = trinum k i := by
  have hr : 310000 < rad := by decide +kernel
  have hp : 0 < rad := by decide +kernel
  induction k generalizing i with
  | zero =>
    rw [table, pow_zero, mul_one, lane_pack hr (by decide) (by omega), zero_add, trinum]
  | succ k ih =>
    have hi' := ih (by omega)
    let z := table k
    have hz : lane rad z 0 = 0 := (hi' 0 (by decide)).trans (trinum_zero k)
    have hz' : lane rad (rad*z) 0 = 0 := (lane_mul hp hz 0).trans hz
    have hstep (j : ℕ) (hj : j ≤ 410) :
        lane rad z j + lane rad (rad*z) j + lane rad (rad*(rad*z)) j < rad := by
      rw [lane_mul hp hz' j, lane_mul hp hz, lane_mul hp hz]
      change lane rad (table k) j + lane rad (table k) (j-1) +
        lane rad (table k) (j-1-1) < _
      rw [hi' j hj, hi' _ (by omega), hi' _ (by omega)]
      have s := trinum_bound (k+1) hj
      rw [trinum] at s
      exact s.trans_lt ((Nat.mul_le_mul_left 310000 (Nat.pow_le_pow_right (by decide) hk)).trans_lt
        (by decide +kernel : 310000*3^410 < rad))
    have h₁ (j : ℕ) (hj : j ≤ 410) :
        lane rad (z+rad*z) j = lane rad z j + lane rad (rad*z) j := by
      apply lane_add
      intro u hu
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hstep u (hu.trans hj))
    have he : table (k+1) = z + rad*z + rad*(rad*z) := by
      unfold z table
      rw [pow_succ]
      ring
    rw [he, lane_add (by
      intro u hu
      rw [h₁ u (hu.trans hi)]
      exact hstep u (hu.trans hi)), h₁ i hi, lane_mul hp hz',
      lane_mul hp hz, lane_mul hp hz]
    unfold z
    rw [hi' _ hi, hi' _ (by omega), hi' _ (by omega)]
    rfl


def value (d x : ℕ) := (table d >>> (700*x)) % rad
def test (d : ℕ) : Bool :=
  decide (10000 * value d (d-10) ≤ 68 * d * 3^d ∧
          1000 * value d (d-13) ≤ 5 * d * 3^d)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma tested : (List.range 176).all (fun i => test (i+235)) = true := by decide +kernel

theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 410) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 1000 * trinum d (d-13) ≤ 5*d*3^d := by
  have h := List.all_eq_true.mp tested (d-235) (List.mem_range.mpr (by omega))
  have e (x : ℕ) (hx : x ≤ 410) : value d x = trinum d x := by
    rw [value, Nat.shiftRight_eq_div_pow, pow_mul, ← table_lane hi x hx]
    rfl
  simp only [Nat.sub_add_cancel lo, test, decide_eq_true_eq, e (d-10) (by omega),
    e (d-13) (by omega)] at h
  exact h
