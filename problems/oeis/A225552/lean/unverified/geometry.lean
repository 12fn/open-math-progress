namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma ray_right_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1+j,q.2)) ↔
    q.1 < s.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro x hxl hxu
    have hj1 : 1 ≤ (x-q.1).toNat := by omega
    have hj2 : (x-q.1).toNat < k := by dsimp at hxu; omega
    have he : q.1 + ((x-q.1).toNat : ℤ) = x := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hx, hy, hclear⟩
    refine ⟨(s.1-q.1).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · dsimp; omega
      · exact hy.symm
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_left_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1 - k, q.2) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1-j,q.2)) ↔
    s.1 < q.1 ∧ q.2 = s.2 ∧
      ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro x hxl hxu
    have hj1 : 1 ≤ (q.1-x).toNat := by omega
    have hj2 : (q.1-x).toNat < k := by dsimp at hxl; omega
    have he : q.1 - ((q.1-x).toNat : ℤ) = x := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hx, hy, hclear⟩
    refine ⟨(q.1-s.1).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · dsimp; omega
      · exact hy.symm
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_up_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 + k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2+j)) ↔
    q.2 < s.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro y hyl hyu
    have hj1 : 1 ≤ (y-q.2).toNat := by omega
    have hj2 : (y-q.2).toNat < k := by dsimp at hyu; omega
    have he : q.2 + ((y-q.2).toNat : ℤ) = y := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hy, hx, hclear⟩
    refine ⟨(s.2-q.2).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · exact hx.symm
      · dsimp; omega
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma ray_down_iff (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ s = (q.1, q.2 - k) ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1,q.2-j)) ↔
    s.2 < q.2 ∧ q.1 = s.1 ∧
      ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y) := by
  constructor
  · rintro ⟨k, hk, rfl, hclear⟩
    refine ⟨by dsimp; omega, rfl, ?_⟩
    intro y hyl hyu
    have hj1 : 1 ≤ (q.2-y).toNat := by omega
    have hj2 : (q.2-y).toNat < k := by dsimp at hyl; omega
    have he : q.2 - ((q.2-y).toNat : ℤ) = y := by omega
    simpa only [he] using hclear _ hj1 hj2
  · rintro ⟨hy, hx, hclear⟩
    refine ⟨(q.2-s.2).toNat, by omega, ?_, ?_⟩
    · apply Prod.ext
      · exact hx.symm
      · dsimp; omega
    · intro j hj1 hj2
      exact hclear _ (by omega) (by omega)

lemma reach_coordinates (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach blk q s ↔
    (q.1 < s.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, q.1 < x → x < s.1 → ¬ blk (x,q.2)) ∨
    (s.1 < q.1 ∧ q.2 = s.2 ∧ ∀ x : ℤ, s.1 < x → x < q.1 → ¬ blk (x,q.2)) ∨
    (q.2 < s.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, q.2 < y → y < s.2 → ¬ blk (q.1,y)) ∨
    (s.2 < q.2 ∧ q.1 = s.1 ∧ ∀ y : ℤ, s.2 < y → y < q.2 → ¬ blk (q.1,y)) := by
  simp only [Reach, Slide, dirs, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, mul_one, mul_zero, add_zero, mul_neg,
    ← sub_eq_add_neg, ray_right_iff, ray_left_iff, ray_up_iff, ray_down_iff]


lemma clear_horizontal_iff (lo hi y : ℤ) (w : ℤ × ℤ) :
    (∀ x : ℤ, lo < x → x < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.1 ∧ w.1 < hi ∧ y = w.2) := by
  constructor
  · intro h ⟨hl, hh, hy⟩
    exact h w.1 hl hh (Prod.ext rfl hy)
  · intro h x hl hh he
    subst w
    exact h ⟨hl, hh, rfl⟩

lemma clear_vertical_iff (lo hi x : ℤ) (w : ℤ × ℤ) :
    (∀ y : ℤ, lo < y → y < hi → (x,y) ≠ w) ↔
      ¬ (lo < w.2 ∧ w.2 < hi ∧ x = w.1) := by
  constructor
  · intro h ⟨hl, hh, hx⟩
    exact h w.2 hl hh (Prod.ext hx rfl)
  · intro h y hl hh he
    subst w
    exact h ⟨hl, hh, rfl⟩

lemma attacked_coordinates (w q b : ℤ × ℤ) :
    Attacked w q b ↔
    (q.1 < b.1 ∧ q.2 = b.2 ∧ ¬ (q.1 < w.1 ∧ w.1 < b.1 ∧ q.2 = w.2)) ∨
    (b.1 < q.1 ∧ q.2 = b.2 ∧ ¬ (b.1 < w.1 ∧ w.1 < q.1 ∧ q.2 = w.2)) ∨
    (q.2 < b.2 ∧ q.1 = b.1 ∧ ¬ (q.2 < w.2 ∧ w.2 < b.2 ∧ q.1 = w.1)) ∨
    (b.2 < q.2 ∧ q.1 = b.1 ∧ ¬ (b.2 < w.2 ∧ w.2 < q.2 ∧ q.1 = w.1)) := by
  simp only [Attacked, reach_coordinates, clear_horizontal_iff, clear_vertical_iff]

instance (w q b : ℤ × ℤ) : Decidable (Attacked w q b) := by
  exact decidable_of_iff _ (attacked_coordinates w q b).symm

instance (n : ℕ) (s : ℤ × ℤ) : Decidable (OnBoard n s) := by
  unfold OnBoard
  infer_instance

instance (a b : ℤ × ℤ) : Decidable (KAdj a b) := by
  unfold KAdj
  infer_instance

instance (n : ℕ) (w q bk b : ℤ × ℤ) : Decidable (BMove n w q bk b) := by
  unfold BMove
  infer_instance

instance (n : ℕ) (w q b : ℤ × ℤ) : Decidable (Start n w q b) := by
  unfold Start
  infer_instance


lemma reach_or_iff (p₁ p₂ : ℤ × ℤ → Prop) (q s : ℤ × ℤ) :
    Reach (fun t => p₁ t ∨ p₂ t) q s ↔ Reach p₁ q s ∧ Reach p₂ q s := by
  simp only [reach_coordinates, not_or, forall_and]
  constructor
  · tauto
  · rintro ⟨h₁, h₂⟩
    rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
      rcases h₂ with h₂ | h₂ | h₂ | h₂
    all_goals first
      | omega
      | exact Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩
      | exact Or.inr (Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.2.2⟩))

lemma wmove_decomposed (n : ℕ) (w q b w' q' : ℤ × ℤ) :
    WMove n w q b w' q' ↔
    ((q' = q ∧ OnBoard n w' ∧ KAdj w w' ∧ w' ≠ q ∧ w' ≠ b ∧ ¬ KAdj w' b) ∨
      (w' = w ∧ OnBoard n q' ∧ q' ≠ w ∧ q' ≠ b ∧
        Attacked w q q' ∧ Attacked b q q')) := by
  unfold WMove
  rw [reach_or_iff]
  rfl

instance (n : ℕ) (w q b w' q' : ℤ × ℤ) : Decidable (WMove n w q b w' q') :=
  decidable_of_iff _ (wmove_decomposed n w q b w' q').symm

end OMA.A225552Work
