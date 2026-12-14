import BoxGroups

namespace OMA.DecimalMultinomial

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem exclude_45 : excluded 45 := by
  apply elimination 45 8 339475682190214834160325 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_48 : excluded 48 := by
  apply elimination 48 10 14678928497904889429092453 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_51 : excluded 51 := by
  apply elimination 51 9 218349061406335230257750238375 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_54 : excluded 54 := by
  apply elimination 54 10 90265501985378984188553948544225 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_63 : excluded 63 := by
  apply elimination 63 10 1525982787132297473567488805384420078263125 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_72 : excluded 72 := by
  apply elimination 72 16 649404903871115524925563696791134148447200794161 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_81 : excluded 81 := by
  apply elimination 81 18 16942183898720526081649375780881903226872163050826341523035 (by decide +kernel)
  apply boxFromGroups _ _ 20 2 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

theorem exclude_90 : excluded 90 := by
  apply elimination 90 19 5982730109492921683424368743154462482692710860201879455827717070996025 (by decide +kernel)
  apply boxFromGroups _ _ 20 3 (by decide) (by decide)
  intro x k
  fin_cases x <;> fin_cases k <;> decide +kernel

end OMA.DecimalMultinomial
