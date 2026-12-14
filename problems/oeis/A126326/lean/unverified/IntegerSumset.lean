namespace A126326Gaps

def sumReach (S : Finset ℤ) (z : ℤ) : Prop := ∃ U ⊆ S, ∑ u ∈ U, u = z

theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x) := by
  constructor
  · rintro ⟨U,hU,he⟩
    by_cases h : x∈U
    · right
      have hh := Finset.add_sum_erase U (fun t : ℤ => t) h
      rw [he] at hh
      exact ⟨U.erase x,Finset.subset_insert_iff.mp hU,by omega⟩
    · exact Or.inl ⟨U,(Finset.subset_insert_iff_of_notMem h).mp hU,he⟩
  · rintro (⟨U,hU,he⟩ | ⟨U,hU,he⟩)
    · exact ⟨U,hU.trans (Finset.subset_insert x S),he⟩
    · refine ⟨insert x U,Finset.insert_subset_insert x hU,?_⟩
      rw [Finset.sum_insert (fun h => hx (hU h)),he]
      omega

theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z) := by
  have hforward (t : ℤ) : sumReach S t → sumReach S ((∑ u ∈ S,u)-t) := by
    rintro ⟨U,hU,he⟩
    refine ⟨S\U,Finset.sdiff_subset,?_⟩
    have h := Finset.sum_sdiff hU (f := fun t : ℤ => t)
    rw [he] at h
    omega
  constructor
  · exact hforward z
  · intro h
    have hh := hforward _ h
    simpa only [sub_sub_cancel] using hh

theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z := by
  have hd : 0<d := hg.1
  have hdh : 2*d<h := hg.2.1
  have hhe : h<e := hg.2.2.1
  have hx : 2*e+h-d∉S := by
    intro h
    have hb := hbound _ h
    omega
  have hy : 2*e+2*h-d∉insert (2*e+h-d) S := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have hb := hbound _ h
      omega
  rw [sumReach_insert _ _ _ hy,sumReach_insert _ _ _ hx,sumReach_insert _ _ _ hx]
  simp only [hs]
  exact pair_pattern hg z

end A126326Gaps
