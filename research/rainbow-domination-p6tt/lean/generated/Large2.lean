import Anchor20
import Anchor21
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def out2 := blob% "outside2"
theorem out2Guard : Guard 2 100 15 out2 := by decide +kernel
theorem out2C0 : Check 100 15 7 37 cut2 out2 out2 (0 : D 2) := by decide +kernel
theorem out2C1 : Check 100 15 7 37 cut2 out2 out2 (1 : D 2) := by decide +kernel
theorem out2C2 : Check 100 15 7 37 cut2 out2 out2 (2 : D 2) := by decide +kernel
theorem out2C3 : Check 100 15 7 37 cut2 out2 out2 (3 : D 2) := by decide +kernel
theorem out2C4 : Check 100 15 7 37 cut2 out2 out2 (4 : D 2) := by decide +kernel
theorem out2Bound : Bound (k := 2) 7 37 cut2 (level 100 out2) (level 100 out2) := by
  apply check_sound (p := 15) (by decide) out2Guard
  intro c; fin_cases c
  · exact out2C0
  · exact out2C1
  · exact out2C2
  · exact out2C3
  · exact out2C4
theorem large2 {t w : ℕ} (ht : 4 ≤ t) (h : Trace 2 t w) : f2 t ≤ w := by
  apply lowerLarge out2Bound (@outside2) _ ht h
  intro x hx
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hx
  apply orbit_ok perms2Ok _ x hm
  simp only [roots2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact Anchor20.result
  · exact Anchor21.result
end Rainbow
