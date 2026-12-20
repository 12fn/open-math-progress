import Glue

namespace Grid
noncomputable section
open Filter Topology Real

/-- Negative log count indexed by vertex dimensions, with empty rectangles. -/
def cost : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 0
  | m+1, n+1 => -log (a0 m n 0 0)

theorem transpose (m n) : cost m n = cost n m := by
  cases m <;> cases n <;> simp only [cost]
  rw [Grid.symm]

theorem sub (m : ℕ) : Subadditive (cost m) := by
  rintro (n|n) (k|k)
  all_goals cases m
  all_goals try solve | simp [cost]
  rename_i m
  rw [show n+1+(k+1) = (n+1+k)+1 by omega, cost, cost, cost, ← neg_add,
    neg_le_neg_iff, ← log_mul (by exact_mod_cast (positive m n).ne')
      (by exact_mod_cast (positive m k).ne')]
  apply log_le_log
  · exact_mod_cast Nat.mul_pos (positive m n) (positive m k)
  · exact_mod_cast super m n k

theorem lower (m n : ℕ) : (-log 79 * m) * n ≤ cost m n := by
  cases m with
  | zero => simp [cost]
  | succ m =>
    cases n with
    | zero => simp [cost]
    | succ n =>
      have p := integer_bound m n 0 0
      have h := log_le_log
        (show (0:ℝ) < (a0 m n 0 0 : ℝ) ^ 4 by exact_mod_cast Nat.pow_pos (positive m n))
        (show (a0 m n 0 0 : ℝ)^4 ≤ 79 ^ ((m+1)*(n+1)) by exact_mod_cast p)
      rw [log_pow, log_pow] at h
      rw [cost]
      push_cast at *
      have z : 0 ≤ (m+1:ℝ)*(n+1:ℝ)*log 79 := by
        have u := log_nonneg (by norm_num : (1:ℝ) ≤ 79)
        positivity
      linarith

theorem below {u : ℕ → ℝ} {C : ℝ} (hc : C ≤ 0)
    (h : ∀ n : ℕ, C*n ≤ u n) : ∀ n : ℕ, C ≤ u n / n := by
  intro n
  cases n
  · simpa using hc
  · exact (le_div_iff₀ (by positivity)).mpr (h _)

def line (m : ℕ) := (sub m).lim

theorem stripLimit (m : ℕ) :
    Tendsto (fun n : ℕ => cost m n / n) atTop (𝓝 (line m)) := by
  apply (sub m).tendsto_lim
  refine ⟨-log 79 * m, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact below (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (log_nonneg (by norm_num))) (by positivity)) (lower m) n

theorem subline : Subadditive line := by
  intro i j
  apply le_of_tendsto_of_tendsto' (stripLimit (i+j)) ((stripLimit i).add (stripLimit j))
  intro n
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [transpose (i+j), transpose i, transpose j]
  exact sub n i j

def bulk := subline.lim

theorem bulkLimit :
    Tendsto (fun m : ℕ => line m / m) atTop (𝓝 bulk) := by
  apply subline.tendsto_lim
  have neg := neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 79))
  refine ⟨-log 79, ?_⟩
  rintro _ ⟨m,rfl⟩
  apply below neg _ m
  intro i
  exact ge_of_tendsto (stripLimit i) (Eventually.of_forall (below
    (mul_nonpos_of_nonpos_of_nonneg neg (by positivity)) (lower i)))

def stripRate (m : ℕ) : ℝ := Real.exp (-(line (m+1) / (m+1 : ℕ)))
def alpha0 : ℝ := Real.exp (-bulk)

theorem strips (m : ℕ) :
    Tendsto (fun n => rate m n 0 0) atTop (𝓝 (stripRate m)) := by
  have u := (stripLimit (m+1)).comp (tendsto_add_atTop_nat 1)
  apply (Real.continuous_exp.continuousAt.tendsto.comp
    ((u.div_const ((m+1 : ℕ) : ℝ)).neg) : Tendsto _ _ (𝓝 (stripRate m))).congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply, cost, rate,
    Real.rpow_def_of_pos (by exact_mod_cast positive m n : (0:ℝ) < a0 m n 0 0),
    Nat.cast_mul]
  congr 1
  ring

theorem lattice : Tendsto stripRate atTop (𝓝 alpha0) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    (bulkLimit.comp (tendsto_add_atTop_nat 1)).neg

theorem square_grid :
    (∀ m, Tendsto (fun n => rate m n 0 0) atTop (𝓝 (stripRate m))) ∧
    Tendsto stripRate atTop (𝓝 alpha0) ∧ alpha0 ≤ cap ∧ cap < 3 :=
  ⟨strips, lattice, iterated_bound stripRate alpha0 strips lattice⟩

#print axioms Grid.square_grid
end
end Grid
