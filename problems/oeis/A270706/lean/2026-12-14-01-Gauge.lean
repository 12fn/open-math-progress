import Sixteen
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def headSet (b : ℕ) := first (b+1)
def level (l : ℝ) (b : ℕ) := U l (headSet b)/Interval.V l (headSet b)
def W (l : ℝ) (b : ℕ) := 14/5 * level l b

lemma head_iff {p b : ℕ} : p ∈ headSet b ↔ p ≤ b ∧ Inert p := by
  rw [headSet,first_spec,Nat.lt_succ_iff]

lemma head_inert (b : ℕ) : ∀ p ∈ headSet b, Inert p :=
  fun p hp => (head_iff.mp hp).2

lemma level_pos {l : ℝ} (hl : 0 < l) (b : ℕ) : 0 < level l b :=
  div_pos (U_pos ..) (V_pos hl (head_inert _))

lemma W_pos {l : ℝ} (hl : 0 < l) (b : ℕ) : 0 < W l b :=
  mul_pos (by norm_num) (level_pos hl _)

lemma head_step {p : ℕ} (hp : Inert (p+1)) :
    headSet (p+1) = insert (p+1) (headSet p) := by
  ext q
  simp only [head_iff,mem_insert]
  grind

lemma level_step {p : ℕ} (hp : Inert (p+1)) (l : ℝ) :
    level l (p+1) = (1+w l (p+1))/(1-w l (p+1))*level l p := by
  have hn : p+1 ∉ headSet p := by simp [head_iff]
  rw [level,level,head_step hp,U,Interval.V,U,Interval.V,prod_insert hn,prod_insert hn,div_mul_div_comm]

lemma level_fixed {p : ℕ} (hp : ¬ Inert (p+1)) (l : ℝ) : level l (p+1) = level l p := by
  have he : headSet (p+1) = headSet p := by
    ext q
    simp only [head_iff]
    grind
  rw [level,he];rfl

lemma level_mono {l : ℝ} (hl : 0 < l) : Monotone (level l) := by
  apply monotone_nat_of_le_succ
  intro p
  by_cases hp : Inert (p+1)
  · rw [level_step hp]
    apply le_mul_of_one_le_left (level_pos hl _).le
    have h : 0 < 1-w l (p+1) := by simpa [Interval.V] using V_pos hl (s := {p+1}) (by simpa using hp)
    rw [le_div_iff₀ h]
    linarith [w_nn l (p+1)]
  · exact (level_fixed hp l).ge

lemma head_lower {l : ℝ} (hl : 0 < l) {z : ℕ} (hz : 0 < z) :
    3/8 * taper l z * log z ≤ level l (z-1) := by
  rw [level,headSet,Nat.sub_add_cancel hz,le_div_iff₀ (V_pos hl
    (show ∀ p ∈ first z, Inert p from fun _ hp => (first_spec.mp hp).2))]
  linarith [initial hl hz]

lemma W_long {l : ℝ} (hl : 0 < l) {b : ℕ} (hb : 0 < b) (h : log b ≤ l/25) :
    log b ≤ W l b := by
  have h1 : 24/25 ≤ taper l b := by
    rw [taper]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    have hh := (div_le_iff₀ hl).mpr (show log b ≤ (1/25)*l by linarith)
    linarith
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have hv := (head_lower hl hb).trans (level_mono hl (Nat.sub_le ..))
  unfold W
  linarith [mul_le_mul_of_nonneg_right h1 h2]

end
end A270706.Selective
