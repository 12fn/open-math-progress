-- Audit: append to a scratch copy of lean/Weekend.lean and run lean/check.sh. Instantiates Season with Table 4.
namespace Weekend
def aa : Fin 8 → Fin 8 → ℕ := ![![0, 3, 1, 4, 6, 0, 5, 2], ![3, 0, 2, 1, 5, 4, 6, 0], ![1, 2, 0, 3, 0, 6, 4, 5], ![4, 1, 3, 0, 2, 5, 0, 6], ![6, 5, 0, 2, 0, 3, 1, 4], ![0, 4, 6, 5, 3, 0, 2, 1], ![5, 6, 4, 0, 1, 2, 0, 3], ![2, 0, 5, 6, 4, 1, 3, 0]]
def zz : Fin 8 → Fin 8 → ℕ := ![![0, 11, 7, 9, 13, 8, 12, 10], ![11, 0, 9, 8, 10, 12, 13, 7], ![7, 9, 0, 12, 8, 10, 11, 13], ![9, 8, 12, 0, 7, 13, 10, 11], ![13, 10, 8, 7, 0, 11, 9, 12], ![8, 12, 10, 13, 11, 0, 7, 9], ![12, 13, 11, 10, 9, 7, 0, 8], ![10, 7, 13, 11, 12, 9, 8, 0]]
def ss : Fin 8 → Fin 8 → ℤ := ![![0, -1, -1, -1, -1, 1, 1, 1], ![1, 0, -1, 1, -1, 1, -1, -1], ![1, 1, 0, -1, -1, 1, -1, 1], ![1, -1, 1, 0, -1, -1, 1, -1], ![1, 1, 1, 1, 0, -1, -1, -1], ![-1, -1, -1, 1, 1, 0, -1, 1], ![-1, 1, 1, -1, 1, 1, 0, -1], ![-1, 1, -1, 1, 1, -1, 1, 0]]
def S8 : Season 7 where
  a := aa
  z := zz
  s := fun i j => (ss i j : ℝ)
  symA := by decide
  symZ := by decide
  opp := fun i j => by exact_mod_cast (by decide : ∀ i j, ss i j = -ss j i) i j
  self := fun i => by exact_mod_cast (by decide : ∀ i, ss i i = 0) i
  sign := fun i j h => by
    rcases (by decide : ∀ i j, i ≠ j → ss i j = 1 ∨ ss i j = -1) i j h with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  first := by decide
  last := by decide
  second := by decide
  compact := by unfold ExistsUnique; decide +kernel
  noRepeat := by decide
theorem S8bal : S8.Balanced := by
  intro i w hw
  have h : ∀ i : Fin 8, ∀ w, w < 7 → (∑ j, ((if aa i j = 2*w then ss i j else 0) - (if zz i j = 2*w then ss i j else 0))) + (∑ j, ((if aa i j = 2*w+1 then ss i j else 0) - (if zz i j = 2*w+1 then ss i j else 0))) = 0 := by decide +kernel
  have := h i w hw
  unfold Season.day
  simp only [S8]
  exact_mod_cast this
theorem S8norm : S8.norm = 32 := by
  have h : (∑ i : Fin 8, ∑ j : Fin 8, (if i = j then (0:ℤ) else |(aa i j : ℤ) + 7 - zz i j|)) = 64 := by decide +kernel
  have h2 : (∑ i, ∑ j, S8.cost i j) = 64 := by
    unfold Season.cost
    simp only [S8]
    exact_mod_cast h
  unfold Season.norm
  rw [h2]; norm_num
#print axioms S8bal
#print axioms S8norm
end Weekend
