import Crossing
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem denom_mod_two (i : ℕ) : denom i % 2 = 1 := by
  have he := denom_eq i
  by_contra! h
  have hm : 2 ∣ denom i := by omega
  have : 2 ∣ X i := he ▸ dvd_mul_of_dvd_left hm _
  unfold X at this
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem half_cross (hc : ¬(X n).Prime) : ∃ j, CrossesAt b n 1 2 j := by
  have hx : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs := sieve_sqrt_bound ((show 13*3^2 ≤ X N₂ by decide +kernel).trans hx)
  apply h.cross_exists hc (by decide)
  have : 0 < X b := by unfold X;omega
  omega

theorem half_cases {j : ℕ} (hj : CrossesAt b n 1 2 j) :
    denom j = 2 * postNum j + 1 ∨
    ∃ u ∈ ({1,3,5,7,9,11} : Finset ℕ), denom j = 2*(postNum j + 1) + u ∧
      u * g j + 2 ≤ 12 * gapTime b n j ∧
      g j < 12 * gapTime b n j ∧ ((g j).Prime ∨ g j < 144) := by
  have hd := (h.crossing_data hj).1
  have hm := denom_mod_two j
  by_cases hr : 2 * (postNum j+1) < 1 * denom j
  · obtain ⟨he,hu,hg,hp⟩ := h.crossing_run hj (by decide) hr
    refine .inr ⟨1*denom j - 2*(postNum j+1),?_,by omega,he,hg,hp⟩
    simp only [mem_insert,mem_singleton]
    omega
  · exact .inl (by omega)


theorem height_wait {j p : ℕ} (hj : j ∈ events b n) (hp : 1 < p)
    (hd : p ∣ heightBefore j) : gapTime b n j ≤ p := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  have hv := h.gap_window hl hr.le _ hp
    (by rw [h.candidate_pre hl hr]; exact dvd_mul_of_dvd_left hd _)
  omega

theorem half_thirds {j u : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2*(postNum j+1)+u) (hu : 3 ∣ u)
    (he : u * g j + 2 ≤ 12 * gapTime b n j) :
    gapTime b n j ≤ 3 ∧ u * g j ≤ 34 := by
  have hw : gapTime b n j ≤ 3 := h.height_wait hj.jump (by decide)
    (by unfold heightBefore heightAfter; omega)
  omega

theorem half_direct {j : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2 * postNum j + 1) :
    2 * a j = X j + g j ∧ 2 * a (j+1) + g j = X j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj.jump
  rw [h.pre_eq hl hr,h.post_eq hl.le hr,denom_eq j,hd]
  constructor <;> ring

end Cycle
end ZeroSpacing

