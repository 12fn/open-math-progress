import Bishop
namespace Bishop
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option Elab.async false

-- Finite certificates, split to bound kernel memory. One dummy bit on odd.
theorem e0 : runChecks 0 23 0 = full 23 := by decide +kernel
theorem e1 : runChecks 0 23 1 = full 23 := by decide +kernel
theorem e2 : runChecks 0 23 2 = full 23 := by decide +kernel
theorem e3 : runChecks 0 23 3 = full 23 := by decide +kernel
theorem o0 : runChecks 1 23 0 = full 23 := by decide +kernel
theorem o1 : runChecks 1 23 1 = full 23 := by decide +kernel
theorem o2 : runChecks 1 23 2 = full 23 := by decide +kernel
theorem o3 : runChecks 1 23 3 = full 23 := by decide +kernel

theorem computed (p hi : Nat) (hp : p < 2) (hh : hi < 4) :
    runChecks p 23 hi = full 23 := by
  have : p = 0 ∨ p = 1 := by omega
  have : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 := by omega
  rcases ‹p = 0 ∨ p = 1› with rfl | rfl <;>
    rcases ‹hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3› with rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact o0
  · exact o1
  · exact o2
  · exact o3
end Bishop
