import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Finset
noncomputable section
namespace Gasket

/-- Number of matchings of a complete graph, evaluated in the reals. -/
def I : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => I (n+1) + (n+1 : ℝ) * I n

lemma I_pos (n : ℕ) : 0 < I n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [I]
  | one => simp [I]
  | more n a b => rw [I]; positivity

def ratio (n : ℕ) := I (n+1) / I n

lemma ratio_pos (n : ℕ) : 0 < ratio n := div_pos (I_pos _) (I_pos _)

lemma ratio_rec (n : ℕ) : ratio (n+1) = 1 + (n+1 : ℝ) / ratio n := by
  unfold ratio
  rw [I]
  have h := I_pos n
  have h' := I_pos (n+1)
  field_simp

lemma ratio_bounds (n : ℕ) :
    1 ≤ ratio n ∧ n + ratio n ≤ ratio n ^ 2 ∧ ratio n ^ 2 ≤ (n+1 : ℝ) + ratio n := by
  induction n with
  | zero => norm_num [ratio, I]
  | succ n ih =>
    rw [ratio_rec, Nat.cast_succ]
    obtain ⟨ha, hb, hc⟩ := ih
    have hr := ratio_pos n
    refine ⟨by simpa using div_nonneg (by positivity : 0 ≤ (n+1 : ℝ)) hr.le, ?_, ?_⟩
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n+1 : ℝ))]
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n+2 : ℝ))]

lemma ratio_mono : Monotone ratio := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [ratio_rec, ← sub_le_iff_le_add', le_div_iff₀ (ratio_pos n)]
  nlinarith [(ratio_bounds n).2.2]

lemma I_mono : Monotone I := by
  refine monotone_nat_of_le_succ fun n => ?_
  simpa using (le_div_iff₀ (I_pos n)).mp (ratio_bounds n).1

lemma shift {c b : ℕ} (h : c ≤ b) (k : ℕ) :
    I (c+k) * I b ≤ I c * I (b+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recI (n : ℕ) : I (n+1) = ratio n * I n := by
      exact (div_mul_cancel₀ _ (I_pos n).ne').symm
    rw [← Nat.add_assoc, ← Nat.add_assoc, recI (c+k), recI (b+k), mul_assoc, mul_left_comm (I c)]
    exact mul_le_mul (ratio_mono (Nat.add_le_add_right h k)) ih
      (mul_pos (I_pos _) (I_pos _)).le (ratio_pos _).le

variable {A : Type} [DecidableEq A] [Fintype A]

abbrev Weight (A : Type) := Finset A → ℝ

structure Good (w : Weight A) : Prop where
  pos (s) : 0 < w s
  anti : Antitone w
  symm (p : Equiv.Perm A) (s) : w (s.map p.toEmbedding) = w s
  lsm (s t) : w s * w t ≤ w (s ∩ t) * w (s ∪ t)

/-- Exact stage-one count at a specified occupied set of corners. -/
def base (s : Finset A) : ℝ := I (Fintype.card A - s.card)

lemma base_good : Good (base (A := A)) where
  pos _ := I_pos _
  anti _ _ h := I_mono (Nat.sub_le_sub_left (Finset.card_le_card h) _)
  symm p s := by simp [base]
  lsm s t := by
    unfold base
    have h₁ := card_le_card (subset_union_left (s₁ := s) (s₂ := t))
    have h₂ := card_le_card (subset_union_right (s₁ := s) (s₂ := t))
    have h₃ := card_union_add_card_inter s t
    have h₄ := card_le_univ (s ∪ t)
    have h₅ := card_le_univ (s ∩ t)
    let c := Fintype.card A - (s ∪ t).card
    let b := Fintype.card A - t.card
    let k := (s ∪ t).card - s.card
    have he : c + k = Fintype.card A - s.card := by unfold c k; omega
    have hf : b + k = Fintype.card A - (s ∩ t).card := by unfold b k; omega
    have hs := shift (c := c) (b := b) (by unfold c b; omega) k
    rw [he, hf, mul_comm (I c)] at hs
    exact hs
end Gasket
