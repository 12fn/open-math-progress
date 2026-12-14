import Quadrilateral
namespace OMA.A198014Work

def sixValid (a b c d e f : ℕ) : Prop :=
  2*a+b+f = c+2*d+e ∧ a+2*b+c = d+2*e+f
instance (a b c d e f : ℕ) : Decidable (sixValid a b c d e f) := by
  unfold sixValid
  infer_instance

def fiveWays (a b c d e : ℕ) : ℕ :=
  ((Finset.range a).filter (fun i => sixValid (a-1-i) b c d (e-1) (i+1))).card +
  if sixValid 0 (b-1) c d (e-1) a then 1 else 0

theorem sixValid_insert (a b c d e i : ℕ) (hb : 0<b) (he : 0<e) (hi : i<a) :
    sixValid (a-1-i) b c d (e-1) (i+1) ↔ a=c+d ∧ b+c=e+i := by
  unfold sixValid
  omega

theorem sixValid_end (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    sixValid 0 (b-1) c d (e-1) a ↔ a=c+d ∧ b=d+e := by
  unfold sixValid
  omega

theorem fiveWays_formula (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    fiveWays a b c d e = if a=c+d ∧ b≤d+e ∧ e≤b+c then 1 else 0 := by
  have hi : (Finset.range a).filter (fun i => sixValid (a-1-i) b c d (e-1) (i+1)) =
      if a=c+d ∧ b<d+e ∧ e≤b+c then {b+c-e} else ∅ := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range]
    by_cases h : a=c+d ∧ b<d+e ∧ e≤b+c
    · rw [if_pos h,Finset.mem_singleton]
      constructor
      · rintro ⟨hi,hv⟩
        have := (sixValid_insert a b c d e i hb he hi).mp hv
        omega
      · intro hi
        have hia : i<a := by omega
        exact ⟨hia,(sixValid_insert a b c d e i hb he hia).mpr (by omega)⟩
    · rw [if_neg h]
      simp only [Finset.notMem_empty,iff_false,not_and]
      intro hi hv
      have := (sixValid_insert a b c d e i hb he hi).mp hv
      omega
  unfold fiveWays
  rw [hi]
  split_ifs <;> simp_all [sixValid] <;> omega

theorem fiveValid_rotate (a b c d e : ℕ) :
    fiveValid a b c d e ↔ fiveValid b c d e a := by
  unfold fiveValid
  omega

theorem fiveValid_peel (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    (if fiveValid a b c d e then 1 else 0) =
      (if fiveValid (a+1) (b-1) c d (e-1) then 1 else 0) + fiveWays a b c d e := by
  rw [fiveWays_formula a b c d e hb he]
  by_cases h0 : fiveValid a b c d e <;>
    by_cases h1 : fiveValid (a+1) (b-1) c d (e-1) <;>
    simp only [h0,h1,if_true,if_false] <;>
    split_ifs <;> unfold fiveValid at * <;> omega

def fiveMoves (a b c d e : ℕ) : Prop :=
  (0<b ∧ 0<e) ∨ (0<c ∧ 0<a) ∨ (0<d ∧ 0<b) ∨ (0<e ∧ 0<c) ∨ (0<a ∧ 0<d)

theorem fiveValid_stalled (a b c d e : ℕ) (hm : ¬ fiveMoves a b c d e) :
    fiveValid a b c d e ↔ a+b+c+d+e=0 := by
  unfold fiveValid fiveMoves at *
  omega

structure FiveRecurrence (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  rotate : ∀ a b c d e, Q a b c d e = Q b c d e a
  stalled : ∀ a b c d e, ¬ fiveMoves a b c d e →
    Q a b c d e = if a+b+c+d+e=0 then 1 else 0
  peel : ∀ a b c d e, 0<b → 0<e →
    Q a b c d e = Q (a+1) (b-1) c d (e-1) + fiveWays a b c d e

namespace FiveRecurrence
variable {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (h : FiveRecurrence Q)
include h

theorem formula (a b c d e : ℕ) : Q a b c d e = if fiveValid a b c d e then 1 else 0 := by
  suffices main : ∀ N a b c d e, a+b+c+d+e=N →
      Q a b c d e = if fiveValid a b c d e then 1 else 0 by
    exact main _ a b c d e rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have step (a b c d e : ℕ) (hn : a+b+c+d+e=N) (hb : 0<b) (he : 0<e) :
        Q a b c d e = if fiveValid a b c d e then 1 else 0 := by
      rw [h.peel a b c d e hb he,
        ih ((a+1)+(b-1)+c+d+(e-1)) (by omega) (a+1) (b-1) c d (e-1) rfl]
      exact (fiveValid_peel a b c d e hb he).symm
    intro a b c d e hn
    by_cases hm : fiveMoves a b c d e
    · rcases hm with hm | hm | hm | hm | hm
      · exact step a b c d e hn hm.1 hm.2
      · simp only [h.rotate a b c d e, fiveValid_rotate a b c d e]
        exact step b c d e a (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a]
        exact step c d e a b (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,h.rotate c d e a b,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a,fiveValid_rotate c d e a b]
        exact step d e a b c (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,h.rotate c d e a b,h.rotate d e a b c,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a,
          fiveValid_rotate c d e a b,fiveValid_rotate d e a b c]
        exact step e a b c d (by omega) hm.1 hm.2
    · simp only [h.stalled a b c d e hm, fiveValid_stalled a b c d e hm]

end FiveRecurrence
end OMA.A198014Work
