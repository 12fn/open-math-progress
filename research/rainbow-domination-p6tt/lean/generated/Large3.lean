import Anchor30
import Anchor31
import Anchor32
import Anchor33
import Anchor34
import Anchor35
import Anchor36
import Anchor37
namespace Rainbow
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def out3 := blob% "outside3"
theorem out3Guard : Guard 3 42 5 out3 := by decide +kernel
theorem out3C0 : Check 42 5 3 20 cut3 out3 out3 (0 : D 3) := by decide +kernel
theorem out3C1 : Check 42 5 3 20 cut3 out3 out3 (1 : D 3) := by decide +kernel
theorem out3C2 : Check 42 5 3 20 cut3 out3 out3 (2 : D 3) := by decide +kernel
theorem out3C3 : Check 42 5 3 20 cut3 out3 out3 (3 : D 3) := by decide +kernel
theorem out3C4 : Check 42 5 3 20 cut3 out3 out3 (4 : D 3) := by decide +kernel
theorem out3C5 : Check 42 5 3 20 cut3 out3 out3 (5 : D 3) := by decide +kernel
theorem out3Bound : Bound (k := 3) 3 20 cut3 (level 42 out3) (level 42 out3) := by
  apply check_sound (p := 5) (by decide) out3Guard
  intro c; fin_cases c
  · exact out3C0
  · exact out3C1
  · exact out3C2
  · exact out3C3
  · exact out3C4
  · exact out3C5
theorem large3 {t w : ℕ} (ht : 4 ≤ t) (h : Trace 3 t w) : f3 t ≤ w := by
  apply lowerLarge out3Bound (@outside3) _ ht h
  intro x hx
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hx
  apply orbit_ok perms3Ok _ x hm
  simp only [roots3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Anchor30.result
  · exact Anchor31.result
  · exact Anchor32.result
  · exact Anchor33.result
  · exact Anchor34.result
  · exact Anchor35.result
  · exact Anchor36.result
  · exact Anchor37.result
end Rainbow
