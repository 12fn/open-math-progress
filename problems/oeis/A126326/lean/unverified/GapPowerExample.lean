namespace A126326Gaps

def exampleSet : Finset ℤ := {1,2,5,6,11,15}
def exampleHoles (z : ℤ) : Prop := z=4 ∨ z=10

theorem example_geometry : geometry 15 10 4 exampleHoles := by
  norm_num [geometry,exampleHoles]

theorem sumReach_iff_mem_image (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ z∈S.powerset.image (fun U => ∑ u∈U,u) := by
  simp only [sumReach,Finset.mem_image,Finset.mem_powerset]

theorem example_subset_sums (z : ℤ) : sumReach exampleSet z ↔ pattern 40 exampleHoles z := by
  have h : exampleSet.powerset.image (fun U => ∑ u∈U,u) = Finset.Icc 0 40 \ {4,10,30,36} := by
    decide +kernel
  rw [sumReach_iff_mem_image,h]
  simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton,
    pattern,exampleHoles]
  omega

theorem example_candidate_is_power : OMA.S_oeis_a126326.Covered [1,2,5,6,11,15] 36 := by
  right
  exact ⟨6,by decide,2,by decide,by norm_num⟩

end A126326Gaps
