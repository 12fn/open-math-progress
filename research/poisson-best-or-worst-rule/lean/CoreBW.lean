import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BW
noncomputable section
open Real
set_option maxHeartbeats 800000

def b (x : ℝ) (k : ℕ) : ℝ :=
  x ^ k / k.factorial / (k * ((k:ℝ)-1))

def series (x c : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ((↑(n+k) : ℝ)-c) * b x (n+k)

def bonus (x : ℝ) (l : ℕ) := if l = 2 then x/2 else 0

def D (x : ℝ) (l : ℕ) := series x (2*l-1) l - bonus x l

def F (x : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then exp (-x) * (x + 2 * series x 1 2)
  else exp (-x) * (2*r * series x r (r+1))

variable {x : ℝ} {k l : ℕ}

lemma bpos (hx : 0 < x) (hk : 2 ≤ k) : 0 < b x k := by
  have h : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  unfold b
  have := Nat.factorial_pos k
  have := sub_pos.mpr h
  positivity

lemma bsum (hx : 0 < x) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => b x (n+k)) := by
  apply Summable.of_nonneg_of_le (fun n => (bpos hx (by omega)).le) _
    ((summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial x))
  intro n
  have h : (2:ℝ) ≤ ↑(n+k) := by exact_mod_cast (show 2 ≤ n+k by omega)
  unfold b
  apply div_le_self (by positivity)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

lemma ssum (hx : 0 < x) (hk : 2 ≤ k) (c : ℝ) :
    Summable (fun n : ℕ => ((↑(n+k):ℝ)-c)*b x (n+k)) := by
  have ha : Summable (fun n : ℕ => (↑(n+k):ℝ)*b x (n+k)) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (bpos hx (by omega)).le) _
      ((summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial x))
    intro n
    have h : (2:ℝ) ≤ ↑(n+k) := by exact_mod_cast (show 2 ≤ n+k by omega)
    unfold b
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by linarith : (↑(n+k):ℝ) ≠ 0)]
    apply div_le_self (by positivity) (by linarith)
  simp only [sub_mul]
  exact ha.sub ((bsum hx hk).mul_left c)

lemma series_step (hx : 0 < x) (hk : 2 ≤ k) (c : ℝ) :
    series x c k = (k-c)*b x k + series x c (k+1) := by
  unfold series
  rw [(ssum hx hk c).tsum_eq_zero_add]
  simp only [zero_add, Nat.add_assoc, Nat.add_comm 1 k]

lemma brec (hx : 0 < x) (hk : 2 ≤ k) :
    b x (k+1) = b x k * (x*(k-1)/(k+1)^2) := by
  have h : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have h' : (0:ℝ) < k := by linarith
  have h'' : (0:ℝ) < k-1 := by linarith
  unfold b
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

lemma jump (hx : 0 < x) (hl : 2 ≤ l) :
    F x l - F x (l-1) = 2 * exp (-x) * series x (2*l-1) l := by
  have hp : l-1 ≠ 0 := by omega
  have h : (l:ℝ)*series x l l - (l-1:ℝ)*series x (l-1) l =
      series x (2*l-1) l := by
    unfold series
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((ssum hx hl l).mul_left (l:ℝ)).tsum_sub ((ssum hx hl (l-1)).mul_left (l-1:ℝ))]
    apply tsum_congr
    intro n
    ring
  rw [series_step hx hl l, sub_self, zero_mul, zero_add] at h
  simp only [F, if_neg hp, if_neg (show l ≠ 0 by omega), Nat.sub_add_cancel (by omega : 1 ≤ l),
    Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  rw [← h]
  ring

def idx (i : ℕ) := if i=1 then 0 else i

lemma edge (hx : 0 < x) (hl : 2 ≤ l) :
    F x l - F x (idx (l-1)) = 2 * exp (-x) * D x l := by
  by_cases h : l=2
  · subst l
    have he : F x 0 = F x 1 + exp (-x)*x := by
      norm_num [F]; ring
    have hj := jump hx (show 2 ≤ 2 by decide)
    norm_num [idx, D, bonus, he] at hj ⊢
    linarith
  simp only [idx, if_neg (show l-1 ≠ 1 by omega), D, bonus, if_neg h, sub_zero]
  exact jump hx hl

lemma strictD {y : ℝ} (hx : 0 < x) (hxy : x < y) (hl : 2 ≤ l) :
    (y/x)^(2*l-1) * D x l < D y l := by
  have hy := hx.trans hxy
  let a := y/x
  have ha : 1 ≤ a := (one_le_div hx).mpr hxy.le
  have he : a*x = y := div_mul_cancel₀ _ hx.ne'
  have hb : bonus y l ≤ a^(2*l-1) * bonus x l := by
    unfold bonus
    split
    · have hw : a ≤ a^(2*l-1) := by
        simpa using pow_le_pow_right₀ ha (show 1 ≤ 2*l-1 by omega)
      nlinarith
    · simp
  unfold D
  rw [mul_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_lt_add_of_lt_of_le _ (neg_le_neg hb)
  unfold series
  rw [← tsum_mul_left]
  refine Summable.tsum_lt_tsum (i:=0) ?_ ?_ ((ssum hx hl _).mul_left _) (ssum hy hl _)
  swap
  ·
    simp only [zero_add]
    have hp : b y l = a^l*b x l := by
      unfold b
      rw [← he, mul_pow]; ring
    rw [hp, mul_comm ((y/x)^_), mul_comm (a^l), ← mul_assoc _ (b x l)]
    have hi : (2:ℝ) ≤ l := by exact_mod_cast hl
    exact mul_lt_mul_of_neg_left (pow_lt_pow_right₀ ((one_lt_div hx).mpr hxy)
      (show l < 2*l-1 by omega)) (mul_neg_of_neg_of_pos (by linarith) (bpos hx hl))
  intro n
  have hp : b y (n+l) = a^(n+l)*b x (n+l) := by
    unfold b
    rw [← he, mul_pow]; ring
  dsimp only
  rw [hp]
  have hbn := bpos hx (show 2 ≤ n+l by omega)
  rw [mul_comm ((y/x)^_), mul_comm (a^(n+l)), ← mul_assoc _ (b x (n+l))]
  by_cases h : 2*l-1 ≤ n+l
  · have hi : 2*(l:ℝ)-1 ≤ ↑(n+l) := by
      have := (show 2*(l:ℝ) ≤ ↑(n+l)+1 by exact_mod_cast (show 2*l ≤ n+l+1 by omega))
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha h) (mul_nonneg (sub_nonneg.mpr hi) hbn.le)
  · have hi : (↑(n+l):ℝ) ≤ 2*l-1 := by
      have := (show (↑(n+l):ℝ)+1 ≤ 2*l by exact_mod_cast (show n+l+1 ≤ 2*l by omega))
      linarith
    exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ ha (by omega : n+l ≤ 2*l-1))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) hbn.le)

lemma monoD {y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hl : 2 ≤ l) :
    (y/x)^(2*l-1) * D x l ≤ D y l := by
  rcases hxy.eq_or_lt with h|h
  · subst y; simp [hx.ne']
  exact (strictD hx h hl).le

lemma lower {y : ℝ} (hx : 0 < x) (h : x ≤ y) (hl : 2 ≤ l) (hd : 0 < D x l) :
    0 < D y l :=
  lt_of_lt_of_le (by have hy := hx.trans_le h; positivity) (monoD hx h hl)

lemma upper {y : ℝ} (hx : 0 < x) (h : x ≤ y) (hl : 2 ≤ l) (hd : D y l < 0) :
    D x l < 0 := by
  have hy := hx.trans_le h
  by_contra! hn
  exact (not_lt.mpr (show 0 ≤ D y l from (le_trans (by positivity) (monoD hx h hl)))) hd
