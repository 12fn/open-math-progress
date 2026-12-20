import Princes
/-- The theorem restated from the paper's wording, without using the project's definition. -/
theorem restated (m n : ℕ) (hn : 2 ≤ n) (hm : n ≤ m) :
    (∃ (k : ℕ) (pos : Fin k → Fin n × Fin m) (range : Fin k → ℕ),
      Function.Injective pos ∧ Function.Injective range ∧
      (∀ i, 1 ≤ range i ∧ range i ≤ m + n - 2) ∧
      ∀ w, ∃ i, (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph m).dist (pos i) w = range i)
    ↔ (m, n) ∉ ({(2, 2), (4, 2)} : Set (ℕ × ℕ)) := by
  have key := princes m n hn hm
  have rhs : ((m, n) ∉ ({(2, 2), (4, 2)} : Set (ℕ × ℕ))) ↔ ¬ (m = 2 ∧ n = 2) ∧ ¬ (m = 4 ∧ n = 2) := by
    simp [Prod.ext_iff, not_or]
  rw [rhs, ← key]
  constructor
  · rintro ⟨k, pos, range, hp, hr, hb, hc⟩
    classical
    let L : Fin n × Fin m → ℕ := fun v => if h : ∃ i, pos i = v then range h.choose else 0
    have hL : ∀ i, L (pos i) = range i := by
      intro i
      have h : ∃ j, pos j = pos i := ⟨i, rfl⟩
      simp only [L, dif_pos h]
      rw [hp h.choose_spec]
    refine ⟨Finset.univ.image pos, L, ?_, ?_, ?_⟩
    · intro v hv w hw he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      rw [hL, hL] at he
      rw [hr he]
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hL]; exact hb i
    · intro w
      obtain ⟨i, hi⟩ := hc w
      exact ⟨pos i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hL]; exact hi⟩
  · rintro ⟨T, L, hi, hb, hc⟩
    let e := T.equivFin
    refine ⟨T.card, fun i => (e.symm i).1, fun i => L (e.symm i).1, ?_, ?_, ?_, ?_⟩
    · exact fun i j h => e.symm.injective (Subtype.ext h)
    · exact fun i j h => e.symm.injective (Subtype.ext (hi (e.symm i).2 (e.symm j).2 h))
    · exact fun i => hb _ (e.symm i).2
    · intro w
      obtain ⟨v, hv, h⟩ := hc w
      exact ⟨e ⟨v, hv⟩, by simpa using h⟩
#print axioms restated
