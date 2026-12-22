import Polar
noncomputable section
namespace Centre
open Finset
variable {k : ℕ} {ρ : ℕ → ℝ}

def anchor (c : Fin k) (x : Fin k → ℝ) (i : Fin k) :=
  x i - if i = c then ∑ j, x j else 0

lemma dotAnchor (c : Fin k) (x f : Fin k → ℝ) :
    ∑ i, f i * anchor c x i = ∑ i, (f i - f c) * x i := by
  simp only [anchor, mul_sub, sub_mul, sum_sub_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true, mul_sum]

lemma Qanchor (c : Fin k) (x : Fin k → ℝ) :
    Q ρ (anchor c x) =
      ∑ i, ∑ j, (K ρ i j - K ρ c j - (K ρ i c - K ρ c c)) * x i * x j := by
  unfold Q
  rw [sum_comm]
  have h (j : Fin k) : ∑ i, K ρ i j * anchor c x i * anchor c x j =
      (∑ i, (K ρ i j - K ρ c j) * x i) * anchor c x j := by
    rw [← sum_mul, dotAnchor c x (fun i => K ρ i j)]
  simp_rw [h]
  rw [dotAnchor c x (fun j => ∑ i, (K ρ i j - K ρ c j) * x i)]
  simp only [← sum_sub_distrib, sum_mul, sub_mul]
  rw [sum_comm]

def PositiveDiff (ρ : ℕ → ℝ) (k : ℕ) :=
  ∀ c i j : Fin k, 0 ≤ K ρ i j - K ρ c j - (K ρ i c - K ρ c c)

lemma Qabs (h : PositiveDiff ρ k) (c : Fin k) (x : Fin k → ℝ) :
    Q ρ (anchor c x) ≤ Q ρ (anchor c (fun i => |x i|)) := by
  rw [Qanchor, Qanchor]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc, mul_assoc _ |x i|, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (h c i j)

lemma sqFree (s : Fin k) (x : Fin k → ℝ) :
    Free s x = ∑ i, if i = s then 0 else x i ^ 2 := by
  have a (i : Fin k) : (if i = s then 0 else x i ^ 2) =
      x i ^ 2 - if i = s then x i ^ 2 else 0 := by split <;> simp
  simp only [a, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, Free]

lemma absStep (h : PositiveDiff ρ k) (c : Fin k) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = 0 ∧ w c ≤ 0 ∧ (∀ i, i ≠ c → 0 ≤ w i) ∧
      Free c w = Free c z ∧ Q ρ z ≤ Q ρ w := by
  let x := fun i => if i = c then (0 : ℝ) else z i
  have xc : x c = 0 := by simp [x]
  have t (i : Fin k) : x i = z i - if i = c then z i else 0 := by
    unfold x; split <;> simp
  have sx : ∑ i, x i = -z c := by
    simp only [t, sum_sub_distrib, hz, sum_ite_eq', mem_univ, if_true, zero_sub]
  have a : anchor c x = z := by
    funext i; unfold anchor; rw [sx]
    by_cases e : i = c <;> simp [x,e]
  refine ⟨anchor c (fun i => |x i|), ?_, ?_, ?_, ?_, ?_⟩
  · simp [anchor, sum_sub_distrib]
  · simpa [anchor, xc] using (sum_nonneg (s := univ) (fun i _ => abs_nonneg (x i)))
  · intro i hi; simp [anchor,hi]
  · rw [sqFree, sqFree]
    apply sum_congr rfl
    intro i _
    by_cases e : i = c <;> simp [anchor, x, e, sq_abs]
  · exact a ▸ Qabs (ρ := ρ) h c x

lemma arAnti {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Antitone (fun n : ℕ => r ^ n) :=
  fun _ _ h => pow_le_pow_of_le_one hr hr' h

lemma arPositive {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    PositiveDiff (fun n => r ^ n) k := by
  intro c i j
  have e := arAnti hr hr' (show Nat.dist i j ≤ Nat.dist i c + Nat.dist c j by
    unfold Nat.dist; omega)
  dsimp only at e
  rw [pow_add] at e
  unfold K
  simp only [Nat.dist_self, pow_zero]
  have a : r ^ Nat.dist i c ≤ 1 := pow_le_one₀ hr hr'
  have b : r ^ Nat.dist c j ≤ 1 := pow_le_one₀ hr hr'
  linarith only [e, mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

end Centre
