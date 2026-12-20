import AllOrders
namespace Lift

theorem indicator (x u : Bool) : (2 : ℤ)*(if x = u then 1 else 0) = 1+s u*s x := by
  cases x <;> cases u <;> decide

theorem joint (x y u v : Bool) :
    (4 : ℤ)*(if x = u ∧ y = v then 1 else 0) =
      1+s u*s x+s v*s y+(s u*s v)*(s x*s y) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem counts (b : ℕ) :
    ∃ F : Fin 39 → Fin (10+4*b) → Fin (10+4*b) → Bool,
    (∀ a i u, (∑ j, if F a i j = u then (1:ℤ) else 0) = 5 + 2*(b:ℤ)) ∧
    (∀ a j u, (∑ i, if F a i j = u then (1:ℤ) else 0) = 5 + 2*(b:ℤ)) ∧
    (∀ a c, a ≠ c → ∀ u v, (∑ i, ∑ j,
      if F a i j = u ∧ F c i j = v then (1:ℤ) else 0) = (5 + 2*(b:ℤ))^2) := by
  obtain ⟨F, h₁, h₂, h₃⟩ := allOrders b
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a i u
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [Finset.mul_sum]
    simp only [indicator, Finset.sum_add_distrib, ← Finset.mul_sum, h₁]
    simp
    ring
  · intro a j u
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [Finset.mul_sum]
    simp only [indicator, Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
    simp
    ring
  · intro a c ne u v
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    simp only [Finset.mul_sum, joint]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₃ _ _ ne]
    simp
    ring

#print axioms counts
end Lift
