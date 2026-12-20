import Grid

namespace Princes

abbrev Triple := ℕ × ℕ × ℕ

/-- Check bounds, uniqueness in both directions, and coverage of the full rectangle. -/
def checkBoard (N n : ℕ) (ts : List Triple) : Bool :=
  (ts.all fun (l, a, b) =>
    decide (1 ≤ l ∧ l ≤ N + n - 2 ∧ a < n ∧ b < N) &&
    ts.all fun (k, u, v) => decide (l = k ↔ a = u ∧ b = v)) &&
  (List.range n).all fun r => (List.range N).all fun c =>
    ts.any fun (l, a, b) => Nat.dist a r + Nat.dist b c == l

lemma checked {N n : ℕ} (ts : List Triple) (h : checkBoard N n ts = true) :
    Solvable N n := by
  simp only [checkBoard, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_iff, beq_iff_eq] at h
  let P (l a b : ℤ) := ∃ k u v : ℕ, (k, u, v) ∈ ts ∧ l = k ∧ a = u ∧ b = v
  apply realize (P := P)
  · rintro _ _ _ _ _ _ ⟨k, u, v, hk, rfl, rfl, rfl⟩ ⟨l, a, b, hl, rfl, rfl, rfl⟩
    have hh : k = l ↔ u = a ∧ v = b := (h.1 (k, u, v) hk).2 (l, a, b) hl
    simpa only [Int.ofNat_inj] using hh
  · intro r c hr hr' hc hc'
    obtain ⟨⟨l, a, b⟩, ht, he⟩ := h.2 r.toNat (by omega) c.toNat (by omega)
    have hb : 1 ≤ l ∧ l ≤ N + n - 2 ∧ a < n ∧ b < N := (h.1 (l, a, b) ht).1
    have hd : Nat.dist a r.toNat + Nat.dist b c.toNat = l := he
    refine ⟨l, a, b, ⟨l, a, b, ht, rfl, rfl, rfl⟩, by omega, by omega,
      by omega, by omega, by omega, by omega, ?_⟩
    have e := congrArg Int.ofNat hd
    change ((Nat.dist a r.toNat + Nat.dist b c.toNat : ℕ) : ℤ) = l at e
    rwa [Int.natCast_add, cast_dist, cast_dist, Int.toNat_of_nonneg hr,
      Int.toNat_of_nonneg hc] at e

end Princes
