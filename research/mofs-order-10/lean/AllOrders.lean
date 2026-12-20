import Border
import Seed

namespace Lift
variable {b : ℕ} (f : Labels → I → I → Bool) (w : Border b)

def grid (a : Labels) : T b → T b → Bool
  | .inl i, .inl j => f a i j
  | .inl i, .inr z => w.top a.1 z.1 i ^^ direction a.2 z.2
  | .inr z, j => w.bot a.1 z.1 j ^^ direction a.2 z.2

theorem gridRows (h : Good f) (a : Labels) (i : T b) :
    ∑ j, s (grid f w a i j) = 0 := by
  cases i with
  | inl i =>
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [grid, h.1, sx, ← Finset.mul_sum, dirBal, mul_zero, Finset.sum_const_zero, zero_add]
  | inr z =>
    simp only [grid, sx, ← Finset.sum_mul, w.botBal, zero_mul]

theorem gridCols (h : Good f) (a : Labels) (j : T b) :
    ∑ i, s (grid f w a i j) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have bot : ∑ u, ∑ v, s (grid f w a (.inr (u,v)) j) = 0 := by
    simp only [grid, sx, ← Finset.mul_sum, dirBal, mul_zero, Finset.sum_const_zero]
  rw [bot, add_zero]
  cases j with
  | inl j => exact h.2.1 _ _
  | inr z => simp only [grid, sx, ← Finset.sum_mul, w.topBal, zero_mul]

-- Rearrange a cell sum into the old square and the two rectangular pieces.
theorem partitionGrid (g : T b → T b → ℤ) :
    (∑ i, ∑ j, g i j) =
    (∑ i, ∑ j, g (.inl i) (.inl j)) +
    ∑ u, ∑ v, ((∑ i, g (.inl i) (.inr (u,v))) + (∑ j, g (.inr (u,v)) j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e : ∀ i : I, (∑ j, g (.inl i) j) =
      (∑ j, g (.inl i) (.inl j)) + ∑ z, g (.inl i) (.inr z) :=
    fun i => Fintype.sum_sum_type _
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i z => g (.inl i) (.inr z)),
    Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, add_assoc]

theorem factor (x y z t : Bool) :
    s (x ^^ z) * s (y ^^ t) = (s x * s y) * (s z * s t) := by
  rw [sx,sx]
  ring

theorem gridOrth (h : Good f) (a c : Labels) (hne : a ≠ c) :
    ∑ i, ∑ j, s (grid f w a i j) * s (grid f w c i j) = 0 := by
  rw [partitionGrid]
  simp only [grid, factor, h.2.2 _ _ hne, zero_add, ← Finset.sum_mul,
    ← add_mul, ← Finset.mul_sum]
  by_cases hd : a.2 = c.2
  · have ha : a.1 ≠ c.1 := fun e => hne (Prod.ext e hd)
    rw [w.join _ _ ha, zero_mul]
  · rw [dirOrth _ _ hd, mul_zero]

theorem allOrders (b : ℕ) :
    ∃ F : Fin 39 → Fin (10+4*b) → Fin (10+4*b) → Bool, Good F := by
  obtain ⟨f,h⟩ := seed
  obtain ⟨w⟩ := borderExists b
  let e : Fin (10+4*b) ≃ T b := Fintype.equivOfCardEq (by simp [T,I,New,J,mul_comm])
  let p : Fin 39 ≃ Labels := Fintype.equivOfCardEq (by simp [Labels,K,D])
  refine ⟨fun a i j => grid f w (p a) (e i) (e j), ?_, ?_, ?_⟩
  · intro a i
    exact (e.sum_comp (fun j => s (grid f w (p a) (e i) j))).trans (gridRows f w h _ _)
  · intro a j
    exact (e.sum_comp (fun i => s (grid f w (p a) i (e j)))).trans (gridCols f w h _ _)
  · intro a c ne
    let g := fun i j => s (grid f w (p a) i j)*s (grid f w (p c) i j)
    calc
      (∑ i, ∑ j, g (e i) (e j)) = ∑ i, ∑ j, g (e i) j :=
        Finset.sum_congr rfl (fun i _ => e.sum_comp (g (e i)))
      _ = ∑ i, ∑ j, g i j := e.sum_comp (fun i => ∑ j, g i j)
      _ = 0 := gridOrth f w h _ _ (p.injective.ne ne)

#print axioms allOrders
end Lift
