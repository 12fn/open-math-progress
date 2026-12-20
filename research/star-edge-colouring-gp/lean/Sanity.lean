/- Sanity checks on the definitions (non-vacuity / faithfulness), not needed for the theorems. -/
import StarGP

namespace StarGP

instance (n k : ℕ) : DecidableRel (GP n k).Adj := by
  unfold GP; infer_instance

/-- GP(5,2) (the Petersen graph) is 3-regular with 15 edges -/
example : ∀ v : Bool × ZMod 5, (Finset.univ.filter ((GP 5 2).Adj v)).card = 3 := by decide
example : ∀ v : Bool × ZMod 7, (Finset.univ.filter ((GP 7 2).Adj v)).card = 3 := by decide
example : ∀ v : Bool × ZMod 7, (Finset.univ.filter ((GP 7 3).Adj v)).card = 3 := by decide
/-- the edges are the expected ones -/
example : ∀ i : ZMod 7, (GP 7 2).Adj (false, i) (false, i + 1) ∧ (GP 7 2).Adj (false, i) (true, i) ∧
    (GP 7 2).Adj (true, i) (true, i + 2) := by decide
/-- GP(n,k) ≅-symmetric in the sense k ↔ n-k is NOT used; girth sanity: GP(5,2) has no triangle -/
example : ∀ a b c : Bool × ZMod 5, ¬ ((GP 5 2).Adj a b ∧ (GP 5 2).Adj b c ∧ (GP 5 2).Adj c a) := by decide

/-- the definition of star edge colouring rejects a constant colouring -/
example : ¬ IsStarEdgeColoring (GP 5 2) (fun _ => (0 : Fin 5)) := by
  intro h
  exact h.proper (false, 0) (false, 1) (false, 2) (by decide) (by decide) (by decide) rfl

/-- … and rejects a proper colouring pattern `a b a b` on a 4-path: any star edge colouring of a graph
gives distinct colour pairs along a path with four edges. -/
example {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Fin 5) (h : IsStarEdgeColoring G c)
    (v0 v1 v2 v3 v4 : V) (a01 : G.Adj v0 v1) (a12 : G.Adj v1 v2) (a23 : G.Adj v2 v3) (a34 : G.Adj v3 v4)
    (n02 : v0 ≠ v2) (n03 : v0 ≠ v3) (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n24 : v2 ≠ v4) :
    ¬ (c s(v0, v1) = c s(v2, v3) ∧ c s(v1, v2) = c s(v3, v4)) := by
  rintro ⟨e1, e2⟩
  refine h.star v0 v1 v2 v3 v4 a01 a12 a23 a34 n02 n03 n13 n14 n24 ⟨c s(v0, v1), c s(v1, v2), ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [e1, e2]

end StarGP
