import Sound
import Census
import All
namespace Six

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem length_check : census.length = 2410 := by decide +kernel
theorem equality : census = submitted := by decide +kernel

theorem order18 :
    ∀ t ∈ census, valid t = true ∧ ∃ u, valid u = true ∧
      ∀ x, pc 18 x = 6 → Broken x t u := by
  rw [equality]
  intro t ht
  obtain ⟨u,g⟩ := ok_submitted t ht
  obtain ⟨h,hu,hb⟩ := sound g
  exact ⟨h,u,hu,hb⟩
#print axioms order18
#print axioms length_check
end Six
