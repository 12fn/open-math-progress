import StarGP

/- Independent audit supplement for REPORT lines 161–168.
   This theorem assumes the executable Lean checks succeed on a family of
   lists. It does not read a file or discharge those hypotheses for a new k. -/
open StarGP

theorem audit_all_orders (k a N₀ : ℕ) (W : ℕ → List T)
    (hk : 1 ≤ k) (ha : max 4 (2 * k + 1) ≤ a) (hN : 8 * k ≤ N₀)
    (words : ∀ t, max 4 (2 * k + 1) ≤ t → t < N₀ + a →
      (W t).length = t ∧ checkWord (W t) k = true)
    (prefixes : ∀ t, N₀ ≤ t → t < N₀ + a → checkPrefix (W a) (W t) k = true)
    (n : ℕ) (hn : max 4 (2 * k + 1) ≤ n) : StarEdgeColorable5 (GP n k) := by
  by_cases short : n < N₀
  · obtain ⟨len, good⟩ := words n hn (by omega)
    exact small_ok k n (W n) hk (by omega) len good
  let b := N₀ + (n - N₀) % a
  let x := (n - N₀) / a
  have hp : 0 < a := by omega
  have hr := Nat.mod_lt (n - N₀) hp
  have lo : N₀ ≤ b := by unfold b; omega
  have hi : b < N₀ + a := by unfold b; omega
  have decomp : b + a * x = n := by
    unfold b x
    rw [Nat.add_assoc, Nat.mod_add_div]
    omega
  obtain ⟨lenA, goodA⟩ := words a ha (by omega)
  obtain ⟨lenB, goodB⟩ := words b (by omega) hi
  rw [← decomp]
  exact glue_ok k a b (W a) (W b) hk lenA lenB hp (by omega)
    (prefixes b lo hi) goodA goodB x

#print axioms audit_all_orders
