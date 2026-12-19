import Game

noncomputable section
namespace LCTR
open Finset

/-- Index j corresponds to a rectangle of height j+1. -/
def width (n j : ℕ) : ℝ := (n:ℝ)^2 / (j+1 : ℝ)

def profile (n j i : ℕ) : ℝ := if i ≤ j then width n j else 0

def weight (s : Shape) (n j : ℕ) : ℝ :=
  ((s.w j:ℝ) - s.w (j+1)) * (j+1 : ℝ) / (n:ℝ)^2

theorem width_nonneg (n j : ℕ) : 0 ≤ width n j := by unfold width; positivity

theorem width_area (n j : ℕ) : ((j+1:ℕ):ℝ) * width n j = (n:ℝ)^2 := by
  rw [width, Nat.cast_add, Nat.cast_one]
  field_simp

theorem width_square {j n : ℕ} (hn : 0 < n) (hj : j+1 = n) : width n j = n := by
  have ha := width_area n j
  rw [hj, sq] at ha
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) ha

theorem weight_nonneg (s : Shape) (n j : ℕ) : 0 ≤ weight s n j := by
  have hd : (s.w (j+1) : ℝ) ≤ s.w j := by exact_mod_cast s.mono (Nat.le_succ j)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hd) (by positivity)) (by positivity)

theorem expand (s : Shape) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (∑ j ∈ range s.r, weight s n j * profile n j i) = (s.w i : ℝ) := by
  by_cases hi : i ≤ s.r
  · have hterm (j : ℕ) : weight s n j * profile n j i =
        if i ≤ j then (s.w j:ℝ) - s.w (j+1) else 0 := by
      unfold profile weight width
      split
      · field_simp
      · simp
    simp_rw [hterm]
    rw [← sum_filter, ← sum_range_sub_sum_range hi,
      sum_range_sub' (fun j => (s.w j:ℝ)), sum_range_sub' (fun j => (s.w j:ℝ)), s.stop,
      Nat.cast_zero]
    ring
  · rw [s.tail_zero (by omega : s.r ≤ i), Nat.cast_zero]
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [profile, show ¬i ≤ j by omega]

theorem sum_profile {r j : ℕ} (hj : j ∈ range r) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) (n : ℕ) :
    (∑ i ∈ range r, f i (profile n j i)) =
    ∑ i ∈ range (j+1), f i (width n j) := by
  have hs : range (j+1) ⊆ range r := range_mono (mem_range.mp hj)
  calc
    _ = ∑ i ∈ range (j+1), f i (profile n j i) := by
      symm
      apply sum_subset hs
      intro i hi hn
      simp only [mem_range] at hn
      rw [profile, if_neg (by omega), hf]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [profile, if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem weight_sum (s : Shape) {n : ℕ} (hn : 0 < n) (ha : s.area = n^2) :
    ∑ j ∈ range s.r, weight s n j = 1 := by
  apply mul_right_cancel₀ (by positivity : (n:ℝ)^2 ≠ 0)
  rw [sum_mul, one_mul]
  calc
    _ = ∑ j ∈ range s.r, ∑ i ∈ range s.r, weight s n j * profile n j i := by
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum, sum_profile hj (fun _ x => x) (fun _ => rfl),
        sum_const, card_range, nsmul_eq_mul, width_area]
    _ = _ := by
      rw [sum_comm]
      simp_rw [expand s hn]
      unfold Shape.area at ha
      exact_mod_cast ha

def value (n j : ℕ) : ℝ := rect (j+1) (width n j) 0

theorem mix_bound (s : Shape) {n : ℕ} (hn : 0 < n) (ha : s.area = n^2) :
    score s + 1 ≤ ∑ j ∈ range s.r, weight s n j * value n j := by
  have hs := weight_sum s hn ha
  have hr (i : ℕ) : row i (s.w i) ≤
      ∑ j ∈ range s.r, weight s n j * row i (profile n j i) := by
    have h := (row_convex i).map_sum_le
      (fun j _ => weight_nonneg s n j) hs (p := fun j => profile n j i)
      (fun j _ => show 0 ≤ profile n j i by
        unfold profile
        split
        · exact width_nonneg _ _
        · exact le_rfl)
    simpa only [smul_eq_mul, expand s hn] using h
  calc
    _ ≤ (∑ i ∈ range s.r, ∑ j ∈ range s.r, weight s n j * row i (profile n j i)) + 1 :=
      add_le_add_left (sum_le_sum (fun i _ => hr i)) _
    _ = _ := by
      rw [sum_comm, ← hs, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum, sum_profile hj row row_zero, value, ← row_sum, mul_add, mul_one]

end LCTR
