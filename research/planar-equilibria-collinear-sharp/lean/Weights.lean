import Line

/-! Exact constructions and the nonvanishing of the Schur complement. -/
noncomputable section
open Finset
namespace Sharp

variable {n : ℕ} {a m w v : Fin n → ℝ} {x y : ℝ}

theorem prescribe (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (h0 : ∑ i, w i * a i = 0) (hp : ∀ i, 0 < L a x y i) :
    ∃ m, (∀ i, 0 < m i) ∧ Special a m x y := by
  let m (i) := w i * (Real.sqrt (L a x y i))^3
  have pos (i) := pow_pos (Real.sqrt_pos_of_pos (hp i)) 3
  have he : wt a m x y = w := by
    ext i
    exact mul_div_cancel_right₀ _ (pos i).ne'
  refine ⟨m, fun i => mul_pos (hw i) (pos i), ⟨⟨hp, ?_, ?_⟩, by rw [he, hw1]⟩⟩
  · rw [he]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← Finset.sum_mul, hw1, h0, one_mul, sub_zero]
  · rw [he, hw1, one_mul]

def modelSite (i : Fin n) : ℝ := (i.val : ℝ) - (n-1 : ℝ)/2

theorem sharp_and_singular (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, StrictMono a ∧
      (∃ m, (∀ i, 0 < m i) ∧ (roots a m).encard = n + 3 ∧ ∀ b, ¬ Special a m b 0) ∧
      (∀ b, (∀ i, b ≠ a i) → ∃ m, (∀ i, 0 < m i) ∧ Special a m b 0) := by
  let a : Fin n → ℝ := modelSite
  let w (_ : Fin n) := 1/(n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : StrictMono a := by
    intro i j hij
    exact sub_lt_sub_right (Nat.cast_lt.mpr (show i.val < j.val from hij)) _
  have hw (i) : 0 < w i := one_div_pos.mpr hn'
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, sum_const, card_fin, nsmul_eq_mul]
    field_simp
  have h0 : ∑ i, w i * a i = 0 := by
    have hrev (i : Fin n) : w (Fin.revPerm i) * a (Fin.revPerm i) = -(w i * a i) := by
      simp only [w, a, modelSite, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub
        (show i.val + 1 ≤ n by omega), Nat.cast_add, Nat.cast_one]
      ring
    have he := Equiv.sum_comp Fin.revPerm (fun i => w i * a i)
    simp_rw [hrev, sum_neg_distrib] at he
    linarith
  refine ⟨a, ha, ?_, ?_⟩
  · have hp (i) : 0 < L a 0 1 i := by unfold L; positivity
    obtain ⟨m, hm, h⟩ := prescribe hw hw1 h0 hp
    exact ⟨m, hm, pair_count ha hm hn h.toRoot one_ne_zero⟩
  · intro b hb
    exact prescribe hw hw1 h0 (by simp [L, sq_pos_iff, sub_ne_zero, hb])

def mean (w v : Fin n → ℝ) := ∑ i, w i * v i
def second (w v : Fin n → ℝ) := ∑ i, w i * (v i)^2

lemma variance (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hv : Function.Injective v) (hn : 2 ≤ n) :
    0 < second w v - (mean w v)^2 := by
  let b := mean w v
  have he : second w v - b^2 = ∑ i, w i * (v i - b)^2 := by
    have e (i) : w i * (v i - b)^2 = w i * (v i)^2 - w i * v i * (2*b) + w i * b^2 := by
      ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1]
    unfold second
    dsimp [b, mean]
    ring
  rw [he]
  apply sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have h : ∃ i, v i ≠ b := by
    by_contra! H
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    exact (show i ≠ j by simp [i, j]) (hv ((H i).trans (H j).symm))
  obtain ⟨i, hi⟩ := h
  exact ⟨i, mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

theorem schur_positive (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : Special a m x 0) :
    let W := wt a m x 0
    let V := fun i => (x-a i)⁻¹
    let B := 3 * mean W V / 2
    let C := 3 * second W V / 4
    0 < C - B^2/3 ∧ 12 * (C - B^2/3) = 9 * (second W V - (mean W V)^2) := by
  have hw (i) : 0 < wt a m x 0 i :=
    div_pos (hm i) (pow_pos (Real.sqrt_pos_of_pos (h.pos i)) 3)
  have hv : Function.Injective (fun i => (x-a i)⁻¹) :=
    fun _ _ e => ha.injective (sub_right_injective (inv_injective e))
  have hvp := variance hw h.normed hv hn
  dsimp only
  constructor
  · linarith
  · ring

#print axioms sharp_and_singular
#print axioms schur_positive
end Sharp
