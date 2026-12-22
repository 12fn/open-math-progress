import Gap
open Finset
namespace Fast
noncomputable section

def D (q : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, q i
def R (q : ℕ → ℝ) (n i : ℕ) := ∑ b ∈ range (n-i), q (i+b)
def holding (q : ℕ → ℝ) (n i : ℕ) :=
    1/((n-i : ℕ) : ℝ)/q i + 1/(i : ℝ)/q (i-1)
def time (q : ℕ → ℝ) (n : ℕ) :=
    ∑ l ∈ range (n-1), (n : ℝ) * D q (l+1) * R q n (l+1) * holding q n (l+1) / D q n

lemma splitD (q : ℕ → ℝ) (n i : ℕ) (hi : i ≤ n) :
    D q i + R q n i = D q n := by
  unfold D R
  rw [← sum_range_add, Nat.add_sub_of_le hi]

lemma row (q : ℕ → ℝ) (n l : ℕ) (hl : l+1 < n) :
    ∑ a ∈ range (l+1), ∑ b ∈ range (n-(l+1)), (A q n l a b + B q l a b) =
      D q n - D q (l+1) * R q n (l+1) * holding q n (l+1) := by
  have h1 : ((n-(l+1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-(l+1) ≠ 0 by omega)
  have h2 : ((l+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs : ∀ a b, A q n l a b + B q l a b =
      q a / ((n-(l+1) : ℕ) : ℝ) + q (l+1+b) / ((l+1 : ℕ) : ℝ) -
      q a * q (l+1+b) * holding q n (l+1) := by
    intros
    simp only [A,B,holding,Nat.add_sub_cancel]
    ring
  rw [← splitD q n (l+1) hl.le]
  simp_rw [hs, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, div_eq_mul_inv, ← sum_mul]
  simp only [← mul_sum, ← sum_mul]
  unfold D R
  field_simp

theorem time_bound {q : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (s : Shape q n) :
    time q n ≤ (n : ℝ) * (n-1 : ℝ) := by
  have h := gap s
  have he : ∀ l ∈ range (n-1),
      (∑ a ∈ range (l+1), ∑ b ∈ range (n-(l+1)), (A q n l a b + B q l a b)) =
      D q n - D q (l+1) * R q n (l+1) * holding q n (l+1) := by
    intro l hl
    exact row q n l (by simp at hl; omega)
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_nonneg] at h
  have hd : 0 < D q n := sum_pos (fun i hi => s.pos i (mem_range.mp hi))
    ⟨0,mem_range.mpr (by omega)⟩
  unfold time
  simp_rw [mul_assoc, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  simp_rw [mul_assoc] at h
  rw [← div_eq_mul_inv, div_le_iff₀ hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)
