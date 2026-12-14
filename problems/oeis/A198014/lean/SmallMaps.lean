import Definitions
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem connected_of_descent {α : Type*} (r : α → α → Prop) (S : α → Prop)
    (root : α) (parent : α → α) (height : α → ℕ)
    (symm : ∀ a b, r a b → r b a)
    (desc : ∀ a, S a → a = root ∨
      (S (parent a) ∧ r a (parent a) ∧ height (parent a) < height a)) :
    ∀ a b, S a → S b → Relation.ReflTransGen r a b := by
  have reaches : ∀ k a, height a = k → S a → Relation.ReflTransGen r a root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha hs
      rcases desc a hs with hr | ⟨hp,he,hd⟩
      · rw [hr]
      · exact (Relation.ReflTransGen.single he).trans
          (ih (height (parent a)) (by omega) (parent a) rfl hp)
  intro a b ha hb
  exact (reaches _ a rfl ha).trans (Relation.ReflTransGen.mono (fun x y h => symm y x h) root b (reaches _ b rfl hb).swap)

theorem adjacent_symm (M : MapData) (hf : ∀ d, M.flip (M.flip d) = d)
    (a b : Fin M.size) (h : adjacent M a b) : adjacent M b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [← h, hf])

theorem avoiding_symm (M : MapData) (hf : ∀ d, M.flip (M.flip d) = d)
    (v a b : Fin M.size) (h : avoiding M v a b) : avoiding M v b a := by
  exact ⟨h.2.1,h.1,adjacent_symm M hf a b h.2.2⟩

def patchOne : MapData where
  size := 40
  flip := {
    toFun := ![39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 13, 12, 11, 10, 18, 34, 16, 9, 8, 23, 35, 21, 7, 6, 5, 29, 36, 27, 4, 3, 2, 37, 17, 22, 28, 33, 1, 0]
    invFun := ![39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 13, 12, 11, 10, 18, 34, 16, 9, 8, 23, 35, 21, 7, 6, 5, 29, 36, 27, 4, 3, 2, 37, 17, 22, 28, 33, 1, 0]
    left_inv := by decide
    right_inv := by decide }
  turn := {
    toFun := ![34, 39, 33, 32, 31, 27, 26, 25, 21, 20, 16, 15, 14, 0, 12, 11, 19, 35, 17, 10, 9, 24, 36, 22, 8, 7, 6, 30, 37, 28, 5, 4, 3, 38, 13, 18, 23, 29, 2, 1]
    invFun := ![13, 39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 34, 12, 11, 10, 18, 35, 16, 9, 8, 23, 36, 21, 7, 6, 5, 29, 37, 27, 4, 3, 2, 0, 17, 22, 28, 33, 1]
    left_inv := by decide
    right_inv := by decide }
  root := 0

theorem patchOne_flip : ∀ d, patchOne.flip (patchOne.flip d) = d ∧ patchOne.flip d ≠ d := by decide
theorem patchOne_no_loops : ∀ d, ¬ patchOne.turn.SameCycle d (patchOne.flip d) := by decide
theorem patchOne_simple : ∀ d e, patchOne.turn.SameCycle d e → patchOne.turn.SameCycle (patchOne.flip d) (patchOne.flip e) → d = e := by decide
end OMA.A198014Work
