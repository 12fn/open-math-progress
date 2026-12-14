open OMA.S_oeis_a264946
namespace A264946Proof
instance goodDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Decidable (Good n v) := by
  unfold Good Before
  infer_instance

theorem a_zero : a 0 = 1 := by
  have h : ∀ v : Fin 3 → Fin 0 → Fin 3, Good 0 v := by
    intro v
    simp [Good]
  simp [a, h]

theorem a_one : a 1 = 1 := by
  unfold a
  trans (Finset.univ.filter (fun v : Fin 3 → Fin 1 → Fin 3 => Good 1 v)).card
  · congr 1
    ext v
    simp
  · decide +kernel

theorem good_first {n : ℕ} (hn : 0 < n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨0, hn⟩ = 0 := by
  by_contra h
  have hc : (0 : Fin 3) < v 0 ⟨0, hn⟩ := Fin.pos_iff_ne_zero.mpr h
  obtain ⟨k, l, hkl, _⟩ := hv.2.2 0 ⟨0, hn⟩ 0 hc
  change k.val < 0 ∨ (k = 0 ∧ l.val < 0) at hkl
  omega

theorem good_second {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨1, by omega⟩ = 1 := by
  have h0 := good_first (by omega : 0 < n) hv
  have hne := hv.2.1 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by rfl)
  rw [h0] at hne
  by_contra h1
  have hc : (1 : Fin 3) < v 0 ⟨1, by omega⟩ := by
    have := (v 0 ⟨1, by omega⟩).isLt
    have hne' : (v 0 ⟨1, by omega⟩).val ≠ 0 := by simpa using Ne.symm hne
    have h1' : (v 0 ⟨1, by omega⟩).val ≠ 1 := by intro he; exact h1 (Fin.ext he)
    exact_mod_cast (by omega : 1 < (v 0 ⟨1, by omega⟩).val)
  obtain ⟨k,l,hkl,heq⟩ := hv.2.2 0 ⟨1, by omega⟩ 1 hc
  have hk : k = 0 := by rcases hkl with hkl | hkl <;> simp_all [Before]
  have hl : l = ⟨0, by omega⟩ := by
    subst k
    have : l.val < 1 := by simpa only [Before, Fin.lt_def, Fin.val_zero, not_lt_zero', false_or, true_and] using hkl
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  subst k
  rw [hl, h0] at heq
  exact (by decide : (0 : Fin 3) ≠ 1) heq

theorem sequential_of_first_two {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (h0 : v 0 ⟨0, by omega⟩ = 0) (h1 : v 0 ⟨1, by omega⟩ = 1) :
    ∀ (i : Fin 3) (j : Fin n) (c : Fin 3), c < v i j →
      ∃ k l, Before k l i j ∧ v k l = c := by
  intro i j c hc
  by_cases hi : i = 0
  · subst i
    by_cases hj : j.val = 0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj', h0] at hc
      exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hc)
    by_cases hj1 : j.val = 1
    · have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj', h1] at hc
      have hc' : c = 0 := by apply Fin.ext; have := c.isLt; simp only [Fin.lt_def] at hc; simp; omega
      subst c
      exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by rw [hj']; exact Nat.zero_lt_one⟩, h0⟩
    · have hc' : c = 0 ∨ c = 1 := by
        have := (v 0 j).isLt
        simp only [Fin.lt_def] at hc
        have : c.val = 0 ∨ c.val = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hc' with rfl | rfl
      · exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by show 0 < j.val; omega⟩, h0⟩
      · exact ⟨0, ⟨1, by omega⟩, Or.inr ⟨rfl, by show 1 < j.val; omega⟩, h1⟩
  · have hc' : c = 0 ∨ c = 1 := by
      have := (v i j).isLt
      simp only [Fin.lt_def] at hc
      have : c.val = 0 ∨ c.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hi' : (0 : Fin 3) < i := Fin.pos_iff_ne_zero.mpr hi
    rcases hc' with rfl | rfl
    · exact ⟨0, ⟨0, by omega⟩, Or.inl hi', h0⟩
    · exact ⟨0, ⟨1, by omega⟩, Or.inl hi', h1⟩

theorem good_iff_first_two {n : ℕ} (hn : 2 ≤ n) (v : Fin 3 → Fin n → Fin 3) :
    Good n v ↔
    (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
    (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l) ∧
    v 0 ⟨0, by omega⟩ = 0 ∧ v 0 ⟨1, by omega⟩ = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, good_first (by omega) h, good_second hn h⟩
  · rintro ⟨hb,hp,h0,h1⟩
    exact ⟨hb,hp,sequential_of_first_two hn h0 h1⟩
end A264946Proof
