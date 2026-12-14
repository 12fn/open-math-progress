import Basic

lemma reach_of_rank {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (root : α) (rank : α → ℕ) (parent : α → α)
    (hz : ∀ x, P x → rank x = 0 → x = root)
    (hs : ∀ x, P x → rank x ≠ 0 →
      P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x) :
    ∀ x, P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x := by
  have hh : ∀ n x, rank x = n → P x →
      Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hp
      by_cases hn : rank x = 0
      · have he := hz x hp hn
        subst x
        exact ⟨.refl, .refl⟩
      · obtain ⟨hp', hlt, hf, hb⟩ := hs x hp hn
        obtain ⟨h₁,h₂⟩ := ih (rank (parent x)) (by omega) (parent x) rfl hp'
        exact ⟨h₁.head hf, h₂.tail hb⟩
  exact fun x hp => hh (rank x) x rfl hp
