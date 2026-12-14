import D117
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Free (n x : ℕ) :=
  ∃ y z : ℕ, x+y+z=n ∧
    (intervalCount x).Prime ∧ (intervalCount y).Prime ∧ (intervalCount z).Prime ∧
    ¬(intervalCount (x+y)).Prime ∧ ¬(intervalCount (x+z)).Prime ∧
    ¬(intervalCount (y+z)).Prime

theorem free_of_avoids {x y : ℕ} (hx : (intervalCount x).Prime) (hu : x ≤ n)
    (hy : y ∈ ordered (n-x)) (h₁ : x ∉ ordered n)
    (h₂ : y ∉ ordered n) (h₃ : n-x-y ∉ ordered n) : Free n x := by
  obtain ⟨hy,hz⟩ := mem_ordered.mp hy
  have := pos_of_good hz
  refine ⟨y,n-x-y,by omega,hx,hy,hz,?_,?_,?_⟩
  · intro h
    exact h₃ (mem_ordered.mpr ⟨hz,by rwa [show n-(n-x-y)=x+y by omega]⟩)
  · intro h
    exact h₂ (mem_ordered.mpr ⟨hy,by rwa [show n-y=x+(n-x-y) by omega]⟩)
  · intro h
    exact h₁ (mem_ordered.mpr ⟨hx,by rwa [show n-x=y+(n-x-y) by omega]⟩)

theorem avoid_one {x : ℕ} (hp : Previous n) (hx : (intervalCount x).Prime)
    (hb : 53 ≤ n-x) (h₁ : x ∉ ordered n) (hf : ¬Free n x)
    (u : ℕ) : ∃ y ∈ ordered (n-x), y ∈ ordered n ∧ y ≠ u := by
  have hh := ordered_large (hp (n-x) hb (by have := pos_of_good hx; omega))
  by_contra! h
  apply hh.not_ge
  apply le_trans (card_le_card (t:={u,n-x-u}) _) card_le_two
  intro y hy
  have hz := pos_of_good (mem_ordered.mp hy).2
  have ht : n-x-y ∈ ordered (n-x) := by
    obtain ⟨ha,hb⟩ := mem_ordered.mp hy
    exact mem_ordered.mpr ⟨hb,by rwa [show n-x-(n-x-y)=y by omega]⟩
  rw [mem_insert,mem_singleton]
  by_contra! he
  exact hf (free_of_avoids hx (by omega) hy h₁
    (fun hm => he.1 (h _ hy hm)) (fun hm => he.2 (by have := h _ ht hm; omega)))

end A239428.Point
