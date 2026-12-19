import Theorem

/- The public statement below uses only standard types and operations.
   Time has index none. The spatial axes have indices some i. -/

theorem problem_9_10
    (d : ℕ) {G : Type} [Group G] [Finite G]
    (F : ((Fin d → ℤ) → G) →* ((Fin d → ℤ) → G))
    (N : Set (Fin d → ℤ)) (hN : N.Finite)
    (locality : ∃ φ : (N → G) → G, ∀ c i, F c i = φ (fun j => c (i + j.val)))
    (c : (Fin d → ℤ) → G) (hc : {i | c i ≠ 1}.Finite)
    (p : ℕ) (hp : Nat.Prime p) (ρ r : ℕ) :
    ∃ (P : G → G),
      (∀ g a : G, a = P g ↔
        ∃ (b : G) (k m : ℕ), g = a * b ∧ a * b = b * a ∧
          a ^ (p ^ k) = 1 ∧ Nat.Coprime p m ∧ b ^ m = 1) ∧
      ∃ (Q : Type) (_ : Finite Q) (start : Q)
        (transition : Q → (Option (Fin d) → Fin p) → Q) (out : Q → G),
        ∀ word : List (Option (Fin d) → Fin p),
          let x := word.foldl (fun (z : Option (Fin d) → ℕ) a i => p * z i + (a i).val) 0
          out (word.foldl transition start) =
            P (F^[x none] c (fun i => (x (some i) : ℤ) - ((ρ:ℤ) * x none + r))) := by
  have : Finite N := hN.to_subtype
  refine ⟨GCA.part hp, ?_, ?_⟩
  · intro g a
    constructor
    · rintro rfl
      exact (GCA.part_spec hp g).1
    · exact (GCA.part_spec hp g).2 a
  · exact GCA.higher_dimensions hp F (v := fun j : N => j.val)
      Subtype.val_injective locality c hc ρ r

#print axioms problem_9_10

