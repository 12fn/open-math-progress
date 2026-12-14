import Fast5
namespace PiPrefix.Coeffs
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem box5 (sector0 : boxCheck 5 fast5 4 [-5,1] = true)
(sector1 : boxCheck 5 fast5 4 [-4,1] = true)
(sector2 : boxCheck 5 fast5 4 [-3,1] = true)
(sector3 : boxCheck 5 fast5 4 [-2,1] = true)
(sector4 : boxCheck 5 fast5 4 [-1,1] = true)
(sector5 : boxCheck 5 fast5 4 [0,1] = true)
(sector6 : boxCheck 5 fast5 4 [1,1] = true)
(sector7 : boxCheck 5 fast5 4 [2,1] = true)
(sector8 : boxCheck 5 fast5 4 [3,1] = true)
(sector9 : boxCheck 5 fast5 4 [4,1] = true)
(sector10 : boxCheck 5 fast5 4 [5,1] = true) : boxCheck 5 (allowedOrLarge 5) 6 [] = true := by
  apply boxCheck_mono 5 fast5 _ fast5_sound
  change (boxCheck 5 fast5 5 [1] && true) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, rfl⟩
  apply List.all_eq_true.mpr
  intro x hx
  have hr : -5 ≤ x ∧ x ≤ 5 := by
    change x ∈ (List.range 11).map (fun j : ℕ => (j : ℤ)-5) at hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    omega
  interval_cases x <;> first | exact sector0 | exact sector1 | exact sector2 | exact sector3 |
    exact sector4 | exact sector5 | exact sector6 | exact sector7 | exact sector8 | exact sector9 | exact sector10

end PiPrefix.Coeffs
