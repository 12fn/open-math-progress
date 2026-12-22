import Cutoff
import Mathlib.Analysis.Normed.Group.FunctionSeries
namespace BW
noncomputable section
set_option maxHeartbeats 800000

variable {x t : ℝ} {l : ℕ}
lemma left_pos (hl : 2 ≤ l) : 0 < (left l:ℝ) := by
  exact_mod_cast (show 0 < left l by unfold left; split <;> omega)

lemma cont {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (hl : 2 ≤ l) :
    ContinuousOn (fun x => D x l) (Set.Icc a z) := by
  have hs : ContinuousOn (fun x => series x (2*l-1) l) (Set.Icc a z) := by
    unfold series
    refine continuousOn_tsum (f:=fun i x => ((↑(i+l):ℝ)-(2*l-1))*b x (i+l))
      ?_ (ssum hz hl (2*l-1)).abs ?_
    · intro i
      unfold b
      fun_prop
    · intro n x hx
      have hp := ha.trans_le hx.1
      have hk : 2 ≤ n+l := by omega
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (bpos hp hk), abs_of_pos (bpos hz hk)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hi : (2:ℝ) ≤ ↑(n+l) := by exact_mod_cast hk
      have h : (0:ℝ) < ↑(n+l)-1 := by linarith
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hp.le hx.2 _) (by positivity)) (by positivity)
  apply hs.sub
  unfold bonus
  split
  · exact continuousOn_id.div_const 2
  · exact continuousOn_const

def IsRoot (l : ℕ) (t : ℝ) := 0 < t ∧ D t l = 0

lemma before (hl : 2 ≤ l) (ht : IsRoot l t) (hx : 0 < x) (h : x < t) :
    D x l < 0 := by
  have hh := strictD hx h hl
  rw [ht.2] at hh
  by_contra! hn
  have := ht.1
  exact (not_lt.mpr (by positivity)) hh

lemma after (hl : 2 ≤ l) (ht : IsRoot l t) (h : t < x) : 0 < D x l := by
  have hh := strictD ht.1 h hl
  rwa [ht.2, mul_zero] at hh

theorem root (hl : 2 ≤ l) : ∃! t, IsRoot l t := by
  have hp := left_pos hl
  have hz : 0 < (↑(left l):ℝ)+1 := by positivity
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by linarith : (left l:ℝ) ≤ ↑(left l)+1)
    (cont hp hz hl) (show (0:ℝ) ∈ Set.Icc (D (left l) l) (D (↑(left l)+1) l)
      from ⟨(signs hl).1.le,(signs hl).2.le⟩)
  have hr : IsRoot l t := ⟨hp.trans_le ht.1,he⟩
  refine ⟨t,hr,?_⟩
  intro y hy
  rcases lt_trichotomy y t with h|h|h
  · exact False.elim ((before hl hr hy.1 h).ne hy.2)
  · exact h
  · exact False.elim ((after hl hr h).ne' hy.2)

def tau (l : ℕ) : ℝ := if h : 2 ≤ l then Classical.choose (root h).exists else 0

lemma hit (hl : 2 ≤ l) : IsRoot l (tau l) := by
  rw [tau,dif_pos hl]
  exact Classical.choose_spec (root hl).exists

theorem strip (hl : 2 ≤ l) :
    (left l:ℝ) < tau l ∧ tau l < (left l:ℝ)+1 := by
  have hh := hit hl
  constructor
  · by_contra! hn
    exact (upper hh.1 hn hl (signs hl).1).ne hh.2
  · by_contra! hn
    exact (lower (by positivity) hn hl (signs hl).2).ne' hh.2
