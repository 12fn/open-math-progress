import Mixture

namespace LCTR
open Finset

theorem value_le {n : ℕ} (hn : 0 < n) (j : ℕ) : value n j ≤ rect n n 0 := by
  by_cases hj : j+1 = n
  · rw [value, width_square hn hj, hj]
  · exact (rect_lt hn (width_nonneg n j) (width_area n j) hj).le

theorem square_bound (s : Shape) {n : ℕ} (hn : 0 < n) (ha : s.area = n^2) :
    score s ≤ score (square n) ∧
      (score s = score (square n) → s.w = (square n).w) := by
  have hw := weight_sum s hn ha
  have hm := mix_bound s hn ha
  have hj (j : ℕ) (_ : j ∈ range s.r) : weight s n j * value n j ≤
      weight s n j * rect n n 0 :=
    mul_le_mul_of_nonneg_left (value_le hn j) (weight_nonneg s n j)
  have hu : (∑ j ∈ range s.r, weight s n j * rect n n 0) = score (square n) + 1 := by
    rw [← sum_mul, hw, one_mul, score_square]
  constructor
  · exact le_of_add_le_add_right ((hm.trans (sum_le_sum hj)).trans_eq hu)
  intro he
  have eq := (sum_eq_sum_iff_of_le hj).mp
    (le_antisymm (sum_le_sum hj) (by rw [hu, ← he]; exact hm))
  funext i
  have hp : (s.w i : ℝ) = ((square n).w i : ℝ) := by
    rw [← expand s hn i]
    calc
      _ = ∑ j ∈ range s.r, weight s n j * ((square n).w i : ℝ) := by
        apply sum_congr rfl
        intro j hmem
        by_cases hz : weight s n j = 0
        · rw [hz, zero_mul, zero_mul]
        have heq : value n j = rect n n 0 := mul_left_cancel₀ hz (eq j hmem)
        have hh : j+1 = n := by
          by_contra hne
          exact (rect_lt hn (width_nonneg n j) (width_area n j) hne).ne heq
        rw [profile, width_square hn hh]
        simp only [square, Nat.cast_ite, Nat.cast_zero, show (i ≤ j) = (i < n) by
          exact propext (by omega)]
      _ = _ := by rw [← sum_mul, hw, one_mul]
  exact_mod_cast hp

theorem nodes_max (e : ℕ) (s : Shape) {n : ℕ} (hn : 0 < n) (ha : s.area = n^2) :
    nodes e s ≤ nodes e (square n) ∧
      (nodes e s = nodes e (square n) → s.w = (square n).w) := by
  obtain ⟨hb, hu⟩ := square_bound s hn ha
  have hp : (0:ℝ) < e+1 := by positivity
  constructor
  · have : (nodes e s:ℝ) ≤ (nodes e (square n):ℝ) := by
      rw [nodes_formula, nodes_formula]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hb hp.le) _
    exact_mod_cast this
  intro he
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  rw [nodes_formula, nodes_formula] at he'
  exact hu (mul_left_cancel₀ hp.ne' (add_right_cancel he'))

/-- Gottlieb, Krnc and Muršič, Conjecture 27, with uniqueness. -/
theorem conjecture27 (n : ℕ) (s : Shape) (ha : s.area = n^2) :
    downright s ≤ downright (square n) ∧
    lctr s ≤ lctr (square n) ∧
    (downright s = downright (square n) ∨ lctr s = lctr (square n) →
      s.w = (square n).w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz (i : ℕ) : s.w i = 0 := by
      by_cases hi : i < s.r
      · have hu := single_le_sum (f := s.w) (fun j _ => Nat.zero_le (s.w j)) (mem_range.mpr hi)
        change s.w i ≤ s.area at hu
        simpa [ha] using hu
      · exact s.tail_zero (by omega)
    have hempty (e : ℕ) : nodes e s = nodes e (square 0) := by
      rw [nodes, if_pos (hz 0), nodes, if_pos (by simp [square])]
    exact ⟨(hempty 0).le, (hempty 1).le, fun _ => funext (fun i => by simp [hz, square])⟩
  obtain ⟨hd, ed⟩ := nodes_max 0 s hn ha
  obtain ⟨hl, el⟩ := nodes_max 1 s hn ha
  exact ⟨hd, hl, fun h => h.elim ed el⟩

/-- Exact counts, written with addition to avoid truncated subtraction. -/
theorem square_counts (n : ℕ) :
    downright (square n) + 1 = (2*n).choose n ∧
    lctr (square n) + 1 = 2 * (2*n).choose n := by
  have hc := score_square n
  rw [rect_nat, ← two_mul] at hc
  have hd : (downright (square n) : ℝ) + 1 = ((2*n).choose n : ℝ) := by
    rw [downright, nodes_formula, Nat.cast_zero]
    linarith
  have hl : (lctr (square n) : ℝ) + 1 = 2 * ((2*n).choose n : ℝ) := by
    rw [lctr, nodes_formula]
    push_cast
    linarith
  exact_mod_cast And.intro hd hl

/-- Zero padding does not affect the count. -/
theorem nodes_ext (e : ℕ) {s t : Shape} (hw : s.w = t.w) : nodes e s = nodes e t := by
  have pad (u : Shape) (k : ℕ) (hk : u.r ≤ k) :
      score u = ∑ i ∈ range k, row i (u.w i) := by
    apply sum_subset (range_mono hk)
    intro i _ hi
    rw [u.tail_zero (le_of_not_gt (fun h => hi (mem_range.mpr h))), Nat.cast_zero, row_zero]
  have hs : score s = score t := by
    rw [pad s _ (le_max_left s.r t.r), pad t _ (le_max_right s.r t.r), hw]
  have he : (nodes e s : ℝ) = (nodes e t : ℝ) := by rw [nodes_formula, nodes_formula, hs]
  exact_mod_cast he

theorem node_relation (s : Shape) : lctr s = 2 * downright s + 1 := by
  have he : (lctr s : ℝ) = 2 * (downright s : ℝ) + 1 := by
    rw [lctr, downright, nodes_formula, nodes_formula, Nat.cast_zero, Nat.cast_one]
    ring
  exact_mod_cast he

theorem sharp_bounds (n : ℕ) (s : Shape) (ha : s.area = n^2) :
    downright s + 1 ≤ (2*n).choose n ∧
    lctr s + 1 ≤ 2 * (2*n).choose n ∧
    (downright s + 1 = (2*n).choose n ↔ s.w = (square n).w) ∧
    (lctr s + 1 = 2 * (2*n).choose n ↔ s.w = (square n).w) := by
  obtain ⟨hd, hl, hu⟩ := conjecture27 n s ha
  obtain ⟨cd, cl⟩ := square_counts n
  refine ⟨by omega, by omega, ⟨fun h => hu (.inl (by omega)), ?_⟩,
    ⟨fun h => hu (.inr (by omega)), ?_⟩⟩
  · intro h
    exact (congrArg (· + 1) (nodes_ext 0 h)).trans cd
  · intro h
    exact (congrArg (· + 1) (nodes_ext 1 h)).trans cl

end LCTR

#print axioms LCTR.conjecture27
#print axioms LCTR.square_counts
#print axioms LCTR.square_area
#print axioms LCTR.node_relation
#print axioms LCTR.sharp_bounds
