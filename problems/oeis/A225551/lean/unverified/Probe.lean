import Mathlib
#check Set.finite_iUnion
#check Set.Subsingleton.finite
#check IsLeast.unique
#check Set.Finite.bddAbove
#check Nat.sSup_mem
#check csSup_mem
#check Set.Finite.csSup_mem
#check Set.finite_Ico
#check Set.Finite.prod
#check Set.finite_range
example {ι : Type} [Finite ι] (P : ι → ℕ → Prop) :
    Set.Finite {k | ∃ i, IsLeast {j | P i j} k} := by
  have hf (i : ι) : Set.Finite {k | IsLeast {j | P i j} k} :=
    Set.Subsingleton.finite (fun _ hx _ hy => hx.unique hy)
  simpa only [Set.iUnion_setOf_eq] using Set.finite_iUnion hf
