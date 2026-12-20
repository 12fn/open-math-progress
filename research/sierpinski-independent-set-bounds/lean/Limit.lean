import Bounds

open Finset Filter Topology Real
noncomputable section
namespace Gasket
variable {A : Type} [DecidableEq A] [Fintype A] {w : Weight A}
local notation "q" => (Fintype.card A : ℝ)

def total (w : Weight A) := ∑ s, w s

/-- Normalization from (2.3) of the preprint. -/
def perSite (m : ℕ) (w : Weight A) := log (total w) / (q * (q ^ m + 1) / 2)

def bulk (m : ℕ) (w : Weight A) := 2 * log (w ∅) / q ^ (m+1)

omit [DecidableEq A] in
lemma gap {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    bulk m w ≤ bound m w r ∧ bound m w r ≤ bulk m w + log 2 / q^m := by
  unfold bulk bound
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (log_nonneg (by nlinarith)) (by positivity))
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right (log_le_log (by positivity) ?_)
      (by positivity))
    nlinarith

lemma free_gap (hq : 1 < q) (h : Good w) (m : ℕ) :
    bulk m w ≤ 2 * log (total w) / q^(m+1) ∧
    2 * log (total w) / q^(m+1) ≤ bulk m w + (2 * log 2) / q^m := by
  have hp := h.pos ∅
  have hl : w ∅ ≤ total w := single_le_sum (fun s _ => (h.pos s).le) (mem_univ ∅)
  have hu : total w ≤ 2 ^ Fintype.card A * w ∅ := by
    simpa [total, nsmul_eq_mul, Fintype.card_finset] using
      sum_le_card_nsmul univ w (w ∅) (fun s _ => h.anti (empty_subset _))
  have hn : 0 < q := by linarith
  unfold bulk
  constructor
  · gcongr
  · calc
      _ ≤ 2 * log (2 ^ Fintype.card A * w ∅) / q^(m+1) := by
        have := hp.trans_le hl
        gcongr
      _ = _ := by
        rw [log_mul (by positivity) hp.ne', log_pow, pow_succ]
        field_simp
        ring

omit [DecidableEq A] in
lemma site_eq (hq : 1 < q) (m : ℕ) :
    perSite m w = (2 * log (total w) / q^(m+1)) / (1 + 1/q^m) := by
  have hn : 0 < q := by linarith
  unfold perSite
  rw [pow_succ]
  field_simp

/-- Any first positive-stage signature satisfying Good gives the conjectured bounds. -/
theorem entropy (hq : 1 < q) (h : Good w) (i : A) :
    ∃ z : ℝ, Tendsto (fun n => perSite (n+1) (seq w n)) atTop (𝓝 z) ∧
    ∀ n, lower w i n ≤ z ∧ z ≤ upper w i n := by
  obtain ⟨hl,hu,hlu⟩ := nested hq h i
  let z := ⨆ n, lower w i n
  have hb : BddAbove (Set.range (lower w i)) := by
    refine ⟨upper w i 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hlu n).trans (hu n.zero_le)
  have hL : Tendsto (lower w i) atTop (𝓝 z) := tendsto_atTop_ciSup hl hb
  have small (c : ℝ) : Tendsto (fun n : ℕ => c / q^(n+1)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_add_atTop_nat 1)).const_div_atTop c
  have ga (n : ℕ) := gap (m := n+1) (w := seq w n) (alpha_pos (good_seq h n) i).le
    ((alpha_le_zeta (good_seq h n) i).trans (zeta_le (good_seq h n) i))
  have gz (n : ℕ) := gap (m := n+1) (w := seq w n) (zeta_pos (good_seq h n) i).le
    (zeta_le (good_seq h n) i)
  have hB : Tendsto (fun n => bulk (n+1) (seq w n)) atTop (𝓝 z) := by
    have hsub := hL.sub (small (log 2))
    rw [sub_zero] at hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub hL (fun n => ?_) (fun n => (ga n).1)
    exact sub_le_iff_le_add.mpr (ga n).2
  have hU : Tendsto (upper w i) atTop (𝓝 z) := by
    have hadd := hB.add (small (log 2))
    rw [add_zero] at hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hB hadd
      (fun n => (gz n).1) (fun n => (gz n).2)
  refine ⟨z, ?_, fun n => ⟨hl.ge_of_tendsto hL n, hu.le_of_tendsto hU n⟩⟩
  have hF : Tendsto (fun n => 2 * log (total (seq w n)) / q^(n+1+1)) atTop (𝓝 z) := by
    have hadd := hB.add (small (2 * log 2))
    rw [add_zero] at hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hB hadd
      (fun n => (free_gap hq (good_seq h n) _).1) (fun n => (free_gap hq (good_seq h n) _).2)
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).add (small 1)
  rw [add_zero] at hd
  have hdv := hF.div hd one_ne_zero
  rw [div_one] at hdv
  simp_rw [site_eq hq]
  exact hdv

end Gasket
