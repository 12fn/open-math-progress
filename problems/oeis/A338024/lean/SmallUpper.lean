import Core
import Sequence
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Lower
open OMA.S_oeis_a338024
instance {n : ℕ} (s : Config n) (k : Fin n) : Decidable (Legal s k) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j < k → s j ≠ s k ∧ s j ≠ s k+1))

def runMoves {n : ℕ} (s : Config n) : List (Fin n) → Option (Config n)
  | [] => some s
  | k::ks => if Legal s k then runMoves (Function.update s k (s k+1)) ks else none

lemma runMoves_path {n : ℕ} {s t : Config n} {ks : List (Fin n)}
    (h : runMoves s ks = some t) : Path s t ks := by
  induction ks generalizing s with
  | nil => simp only [runMoves, Option.some.injEq] at h; subst t; exact Path.nil _
  | cons k ks ih =>
    by_cases hl : Legal s k
    · simp only [runMoves, if_pos hl] at h
      exact Path.cons k hl (ih h)
    · simp [runMoves, hl] at h
def rawRoutes : List (List ℕ) := [[], [0], [0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 3, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 0, 0, 0], [0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 0, 0, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0, 0], [0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 1, 0, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 0, 0, 0], [0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 4, 1, 1, 5, 0, 0, 0, 2, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 5, 1, 1, 3, 0, 0, 0, 2, 2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 2, 2, 5, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 2, 3, 0, 0, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 0, 0, 0, 3, 2, 0, 0, 1, 3, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0, 0]]
def route (n : ℕ) : List (Fin n) :=
  ((rawRoutes.getD n []).filterMap (fun k => if h : k < n then some ⟨k,h⟩ else none))
theorem small_run : ∀ n : Fin 8, runMoves (fun _ : Fin n.val => 0) (route n.val) = some (fun _ => 1) := by decide +kernel
theorem small_length : ∀ n : Fin 8, (route n.val).length = predicted n.val := by decide +kernel

theorem small_solvable (n : ℕ) (hn : n < 8) : Solvable n (predicted n) := by
  have hp := runMoves_path (small_run ⟨n,hn⟩)
  have hs := hp.solvable
  rwa [small_length ⟨n,hn⟩] at hs
end Lower
