import Fast
open Finset
namespace Fast
noncomputable section

lemma combine {m : ℕ} (w : ℕ → ℝ) (hz : w 0 = 0)
    (f : ℕ × ℕ → ℕ)
    (hf : ∀ p ∈ tri m, f p ≤ m) (Z : ℕ × ℕ → ℝ) :
    ∑ k ∈ range m, (w (k+1)-w k) * ∑ p ∈ tri m with k+1 ≤ f p, Z p =
    ∑ p ∈ tri m, w (f p) * Z p := by
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have he : (range m).filter (fun k => k+1 ≤ f p) = range (f p) := by
    ext k
    have := hf p hp
    simp; omega
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, he, ← sum_mul, sum_range_sub, hz, sub_zero]

lemma weighted (m : ℕ) (w : ℕ → ℝ) (hz : w 0 = 0)
    (hw : ∀ k < m, w k ≤ w (k+1)) (X Y : ℕ × ℕ → ℝ)
    (hp : ∀ a i b j, a < i → i ≤ m → b < j → b ≤ a → a ≤ j → j ≤ i →
      -X (a,i) ≤ Y (b,j)) :
    0 ≤ ∑ p ∈ tri m, (w p.2 * X p + w (m-p.1) * Y p) := by
  rw [sum_add_distrib, add_comm, ← neg_le_iff_add_nonneg, ← sum_neg_distrib]
  simp_rw [← mul_neg]
  rw [← combine w hz Prod.snd (by rintro ⟨a,i⟩ h; exact (mem_tri.mp h).2),
      ← combine w hz (fun p => m-p.1) (by intros; omega)]
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hw k (mem_range.mp hk)))
  have h : (fun p : ℕ × ℕ => k+1 ≤ m-p.1) = (fun p => p.1+(k+1) ≤ m) := by
    funext p; exact propext (by omega)
  simpa only [h] using layer m (k+1) X Y hp
