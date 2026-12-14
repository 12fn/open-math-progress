import R3an
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def inside (P : Finset ℕ) (u v : ℝ) :=
  P.powerset.filter fun d => u < height d ∧ height d < v

theorem area_step (P : Finset ℕ) (a : ℕ → ℝ) (huv : u ≤ v) (he : inside P u v = ∅) :
    area P a v - area P a u = (v-u)*part P a u := by
  rw [area,area,part,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : height d ≤ u
  · rw [ramp,ramp,cut,if_pos h,max_eq_left (sub_nonneg.mpr (h.trans huv)),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  have hv : v ≤ height d := by
    by_contra! k
    exact (eq_empty_iff_forall_notMem.mp he) d
      (mem_filter.mpr ⟨hd,lt_of_not_ge h,k⟩)
  rw [ramp,ramp,cut,if_neg h,max_eq_right (sub_nonpos.mpr hv),
    max_eq_right (sub_nonpos.mpr (huv.trans hv))]
  ring

theorem area_lower (P : Finset ℕ) (a : ℕ → ℝ) {b u v : ℝ} (huv : u ≤ v)
    (hl : ∀ t, u ≤ t → t ≤ v → b ≤ part P a t) :
    (v-u)*b ≤ area P a v - area P a u := by
  by_cases he : inside P u v = ∅
  · rw [area_step P a huv he]
    exact mul_le_mul_of_nonneg_left (hl u le_rfl huv) (sub_nonneg.mpr huv)
  obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hd
  have hleft : (inside P u (height d)).card < (inside P u v).card := by
    refine card_lt_card ⟨?_,fun h => (lt_irrefl _) (mem_filter.mp (h hd)).2.2⟩
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1,
      (mem_filter.mp he).2.2.trans h₂⟩
  have hright : (inside P (height d) v).card < (inside P u v).card := by
    refine card_lt_card ⟨?_,fun h => (lt_irrefl _) (mem_filter.mp (h hd)).2.1⟩
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,h₁.trans (mem_filter.mp he).2.1,
      (mem_filter.mp he).2.2⟩
  have fl := area_lower P a h₁.le (fun t ht hu => hl t ht (hu.trans h₂.le))
  have fr := area_lower P a h₂.le (fun t ht hu => hl t (h₁.le.trans ht) hu)
  linarith only [fl,fr]
termination_by (inside P u v).card
decreasing_by all_goals assumption


theorem part_min (P : Finset ℕ) (a : ℕ → ℝ) (huv : u ≤ v) :
    ∃ y, u ≤ y ∧ y ≤ v ∧ ∀ t, u ≤ t → t ≤ v → part P a y ≤ part P a t := by
  classical
  let R := (P.powerset.powerset.image (fun s => ∑ d ∈ s, w a d)).filter
    (fun c => ∃ t, u ≤ t ∧ t ≤ v ∧ part P a t = c)
  have hr : ∀ t, u ≤ t → t ≤ v → part P a t ∈ R := by
    intro t h k
    refine mem_filter.mpr ⟨?_,t,h,k,rfl⟩
    refine mem_image.mpr ⟨P.powerset.filter (fun d => height d ≤ t),
      mem_powerset.mpr (filter_subset _ _),?_⟩
    simp [part,cut,sum_filter]
  obtain ⟨c,hc,hl⟩ := exists_min_image R id ⟨_,hr u le_rfl huv⟩
  obtain ⟨y,hy,hy',rfl⟩ := (mem_filter.mp hc).2
  exact ⟨y,hy,hy',fun t ht ht' => hl _ (hr t ht ht')⟩

end
end Straight

end A262954
