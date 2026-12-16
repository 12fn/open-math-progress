import Mean
namespace TernaryBound
open Finset

theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x := by
  induction w generalizing x with
  | zero => simp [Short.trinum, Short.seed]
  | succ w ih =>
    rw [pow_succ, sum_rect, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      zero_add, Short.trinum]
    have blk (d : ℕ) (hd : d < 3) :
        (∑ i ∈ range (3^w), ((Nat.digits 3 (3^w*d+i)).sum+x-2*(w+1))) =
        Short.trinum w (x-(2-d)) := by
      have dd : (Nat.digits 3 d).sum = d := by interval_cases d <;> decide
      rw [← ih]
      apply sum_congr rfl
      intro i hi
      rw [digit_sep _ _ _ (mem_range.mp hi),dd]
      have := s_le (mem_range.mp hi)
      omega
    rw [blk 0 (by decide),blk 1 (by decide),blk 2 (by decide)]
    simp only [Nat.sub_zero, Nat.reduceSub]
    omega

lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n := by
  let g := fun x : ℕ => x-(w+t)
  have mp := mean_prefix w n g (by intro x y h; dsimp [g]; omega) hn
  have he : total g (3^w) = Short.trinum w (w-t) := by
    rw [← extra_exact]
    apply sum_congr rfl
    intro i _
    dsimp [g]
    omega
  rw [he] at mp
  change D * total g n ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 3^w by positivity)
  linarith only [Nat.mul_le_mul_left D mp, Nat.mul_le_mul_left n h]

lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n := by
  have h := digit_mean (t := 10) hn (by omega) (Short.computed lo hi).1
  have hr : (10000:ℝ)*(∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 68*w*n := by exact_mod_cast h
  linarith only [hr]

lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.005*w*(3:ℝ)^w := by
  have h := digit_mean (t := 13) (n := 3^w) le_rfl (by omega) (Short.computed lo hi).2
  have hr : (1000:ℝ)*(∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 5*w*(3:ℝ)^w := by
    exact_mod_cast h
  linarith only [hr]

