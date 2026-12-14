import Peak
open OMA.S_oeis_a239430
namespace A239430.Record

def NeighborBound : Prop :=
  ∀ n ≥ 1000000,
    (∀ u, 21 ≤ u → u ≤ n → 2 ≤ a u) →
    (∃ k m, edgePair k m ∧ (k+m = n ∨ k+m = n+1)) →
    (∃ b : ℕ, 9*(2^b*2^b) < n+1 ∧
      3 * (stage (n+1) (2^(b+1))).card < (removed (n+1) (2^b)).card + 3) →
    persistent (n-1) + starts (n-1) ≤ 1 →
    joins n = 0 →
    (∀ X K, Sample (n+1) X K → K.card ≤ (available K X).card + 1) →
    (both n).card ≤ 1 + (stopped n).card →
    3 ≤ before n + after n + mixed n

lemma bound_of_target
    (ht : (∀ n : ℕ, 4 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ)))) :
    NeighborBound := by
  intro n hn _ _ _ _ _ _ _
  have hp := ht.1 (n+1) (by omega)
  have hs := ht.2 (n+1) (by omega)
  simp at hs
  rw [split_counts]
  omega

theorem all_of_bound
    (h0 : ∀ t, 21 ≤ t → t ≤ 1000000 → 2 ≤ a t)
    (h : NeighborBound) : ∀ t, 21 ≤ t → 2 ≤ a t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hsmall : t ≤ 1000000
    · exact h0 t ht hsmall
    obtain _|n := t
    · omega
    have hprev : ∀ u, 21 ≤ u → u ≤ n → 2 ≤ a u :=
      fun u hl hu => ih u (by omega) hl
    by_contra! hf
    have hp := hprev n (by omega) le_rfl
    obtain ⟨hedge,hband,hs,hcont⟩ := first_constraints (by omega) hp hf
    have hpack : ∀ X K, Sample (n+1) X K → K.card ≤ (available K X).card + 1 :=
      fun _ _ h => (packing h).trans (Nat.add_le_add_left (show a (n+1) ≤ 1 by omega) _)
    have hrec := send_bound n
    have := h n (by omega) hprev hedge hband hcont (no_join hf) hpack (by omega)
    omega


theorem exact_reduction :
    ((∀ n : ℕ, 4 < n → 0 < a n) ∧
      (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ)))) ↔ NeighborBound := by
  refine ⟨bound_of_target, fun h => reduce_million ?_⟩
  intro t ht
  exact all_of_bound (fun _ hl hu => Packed.million hl hu) h t (by omega)

end A239430.Record
