import Witness
namespace Lift
-- Change the proposed square root by 10⁻¹². It should fail the residual bound.
def badStart : Start := fun i => center i + if i = 1 then 10^12 else 0
-- Delete the derivative direction for the first equation.
def badRight : Dir := fun i k => if k = 0 then 0 else right i k

theorem badStart_rejected : valid badStart right 0 (system 0) = false := by decide +kernel
theorem badRight_rejected : valid center badRight 0 (system 0) = false := by decide +kernel
#print axioms Lift.badStart_rejected
#print axioms Lift.badRight_rejected
end Lift
