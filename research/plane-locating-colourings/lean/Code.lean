import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

open Function Fintype
namespace Plane
variable {X A : Type} [Fintype X] [Fintype A] {t : ℕ}

/-- Compression proof of simultaneous separation. Two rows agree in at most
one coordinate. Replace the first endpoint bits of a collision by an arbitrary
word, saving their common or exceptional entry for recovery. -/
theorem code (eval : X → Fin t → A)
    (agree : ∀ x y, x ≠ y → ∃ j, ∀ i, i ≠ j → eval x i ≠ eval y i)
    (bound : card X * card X * 2 < 2^t) :
    ∃ M : Fin t → A → Bool, Injective (fun x i => M i (eval x i)) := by
  classical
  by_contra fail
  let B := Fin t → A → Bool
  have bad (M : B) : ∃ p : X × X, p.1 ≠ p.2 ∧
      ∀ i, M i (eval p.1 i) = M i (eval p.2 i) := by
    by_contra h
    apply fail
    refine ⟨M, ?_⟩
    intro x y eq
    by_contra ne
    exact h ⟨(x, y), ne, fun i => congrFun eq i⟩
  choose p ne same using bad
  -- The exceptional index must be a function only of the pair.
  let h (r : X × X) (hr : r.1 ≠ r.2) := (agree _ _ hr).choose
  let save (r : X × X) (hr : r.1 ≠ r.2) (M : B) (w : Fin t → Bool) :
      Bool × B := (M (h r hr) (eval r.1 (h r hr)), fun i a =>
        if a = eval r.1 i then w i else M i a)
  let enc : B × (Fin t → Bool) → (X × X) × Bool × B := fun (M,w) =>
    (p M, save (p M) (ne M) M w)
  have local_inj (r : X × X) (hr : r.1 ≠ r.2) (M N : B) (w u : Fin t → Bool)
      (hm : ∀ i, M i (eval r.1 i) = M i (eval r.2 i))
      (hn : ∀ i, N i (eval r.1 i) = N i (eval r.2 i))
      (e : save r hr M w = save r hr N u) : (M,w) = (N,u) := by
    have es := congrArg Prod.fst e
    have ef := congrArg Prod.snd e
    dsimp [save] at es ef
    apply Prod.ext
    · show M = N
      funext i a
      by_cases he : a = eval r.1 i
      · subst a
        by_cases hi : i = h r hr
        · subst i
          exact es
        have hd : eval r.2 i ≠ eval r.1 i :=
          ((agree _ _ hr).choose_spec i hi).symm
        rw [hm, hn]
        simpa only [if_neg hd] using congrFun (congrFun ef i) (eval r.2 i)
      · simpa only [if_neg he] using congrFun (congrFun ef i) a
    · show w = u
      funext i
      simpa using congrFun (congrFun ef i) (eval r.1 i)
  have inj : Injective enc := by
    rintro ⟨M,w⟩ ⟨N,u⟩ eq
    have ep : p M = p N := congrArg Prod.fst eq
    have ee : save (p M) (ne M) M w = save (p N) (ne N) N u := congrArg Prod.snd eq
    have sm := same M
    rw [ep] at sm
    have conv : ∀ (r s : X × X) (hr : r.1 ≠ r.2) (hs : s.1 ≠ s.2),
        r = s → save r hr M w = save s hs N u → save s hs M w = save s hs N u := by
      rintro r s hr hs rfl ee
      exact ee
    exact local_inj (p N) (ne N) M N w u sm (same N) (conv _ _ (ne M) (ne N) ep ee)
  have inequality := card_le_of_injective enc inj
  have pos : 0 < card B := card_pos
  simp only [card_prod, card_fun, card_bool, card_fin] at inequality pos
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right bound pos))
    (by rw [mul_assoc (card X * card X), mul_comm (2^t)]; exact inequality)
end Plane
