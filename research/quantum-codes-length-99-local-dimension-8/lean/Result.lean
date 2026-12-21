import Flag
import Upper

namespace Q99

-- 'Feasible k d' is necessary if all errors of weight ≤ d are detectable.
def ClosedCell (r t k : ℕ) := Parameters r t k ∧ ¬ Feasible k (r+1)

theorem result :
    ClosedCell 3 1 92 ∧ ClosedCell 4 0 90 ∧ ClosedCell 5 2 87 ∧
    ClosedCell 6 1 85 ∧ ClosedCell 7 0 83 := by
  obtain ⟨p,q,r,s,t⟩ := records
  refine ⟨⟨p,?_⟩,⟨q,?_⟩,⟨r,?_⟩,⟨s,?_⟩,⟨t,?_⟩⟩
  all_goals apply upper <;> decide +kernel

-- Mutations: flip the singleton coefficient bit, then one non-radical
-- bit of the first symbol in the weight-four witness.
theorem negative_controls :
    moments (entry 0x1473023648212a0a57483c58213f00) 19 = false ∧
    test 3 1 0x1a0a6258 = false := by decide +kernel

#print axioms result
#print axioms negative_controls
end Q99
