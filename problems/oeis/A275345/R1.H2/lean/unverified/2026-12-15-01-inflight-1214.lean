import OMAReductions.R_oeis_a275345_R1

-- Step oeis-a275345.R1.H2: hypothesis H2 of reduction oeis-a275345.R1

-- H2 := ∀ m n : ℕ, 0 < m → 0 < n → (signature m).sum = (signature n).sum →     let B := fun k => (B k).submatrix       (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)       (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)     let r := fun k => max ((B k).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) 1     r m = r n → signature m = signature n

theorem OMA.solution : OMA.R_oeis_a275345_R1.H2 := by
  sorry

