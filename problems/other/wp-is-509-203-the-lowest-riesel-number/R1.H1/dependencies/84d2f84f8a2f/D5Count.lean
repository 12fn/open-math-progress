import D5Rows
namespace RieselBatch

def selectedCount : List TaskRow → List (List Piece) → ℕ
  | (k,n,_,j,_)::rs, ps::rest => gapSteps (selectedDepth k n) j ps + selectedCount rs rest
  | _, _ => 0

def selectedRemaining : List TaskRow → ℕ
  | [] => 0
  | (k,n,_,j,_)::rs => selectedDepth k n - j + selectedRemaining rs

theorem selectedCount_eq {rs groups} (h : SelectedLinked rs groups) :
    selectedCount rs groups + (groups.map certifiedSteps).sum = selectedRemaining rs := by
  induction rs generalizing groups with
  | nil =>
    cases groups with
    | nil => rfl
    | cons p ps => simp [SelectedLinked] at h
  | cons r rs ih =>
    rcases r with ⟨k,n,u,j,y⟩
    cases groups with
    | nil => simp [SelectedLinked] at h
    | cons ps rest =>
      rw [SelectedLinked] at h
      have hh := steps_partition h.1
      have ht := ih h.2
      rw [selectedCount,List.map_cons,List.sum_cons,selectedRemaining]
      omega

def savings (rs : List TaskRow) : ℕ :=
  (rs.map (fun r => tuned r.1 r.2.1 - selectedDepth r.1 r.2.1)).sum

theorem selected_savings {rs groups}
    (hn : ∀ r ∈ rs, r.2.2.2.1 ≤ selectedDepth r.1 r.2.1 ∧
        selectedDepth r.1 r.2.1 ≤ tuned r.1 r.2.1)
    (h : SelectedLinked rs groups) (hg : Linked rs groups) :
    selectedCount rs groups + savings rs = gapCount rs groups := by
  have he : selectedRemaining rs + savings rs = prefixRemainder rs := by
    clear h hg
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rcases r with ⟨k,n,u,j,y⟩
      have hn' : j ≤ selectedDepth k n ∧ selectedDepth k n ≤ tuned k n :=
        hn _ List.mem_cons_self
      have hh := ih (fun r hr => hn _ (List.mem_cons_of_mem _ hr))
      simp only [selectedRemaining,prefixRemainder,savings,List.map_cons,List.sum_cons] at hh ⊢
      omega
  have h1 := selectedCount_eq h
  have h2 := gapCount_eq hg
  omega

end RieselBatch
#print axioms RieselBatch.selectedCount_eq
#print axioms RieselBatch.selected_savings
