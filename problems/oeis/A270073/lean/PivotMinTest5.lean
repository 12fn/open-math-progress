import PivotMin5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

lemma five (h : 4*D=5*a^2) : ∃ k : ℤ, D=5*k^2 := by
  have hx := powers a
  obtain ⟨k,rfl⟩ : 2 ∣ a := by omega
  exact ⟨k,by linarith⟩

theorem bound (hq : v.Q=0) (hx : 0<v.x*v.y) (hn : ¬IsSquare (v.x*v.y)) :
    ∃ f : Spin, f.Contains v ∧ pivot f≠0 ∧ 5*pivot f^2≤4*(v.x*v.y) ∧
      ((¬∃ k : ℤ, v.x*v.y=5*k^2) → 2*pivot f^2≤v.x*v.y) := by
  obtain ⟨f,hf,hm,h⟩ := dichotomy hq hx hn
  refine ⟨f,hf,hm,?_,?_⟩
  · rcases h with h|h <;> nlinarith [sq_nonneg (pivot f)]
  exact fun he => h.resolve_left (fun h => he (five h))

theorem small_fits {n : ℕ} (hn : n%8=7) :
    Good n ↔ ∃ f x y, Fits n f x y ∧ 5*pivot f^2≤4*(x*y) ∧
      5*pivot f^2≤2*(n:ℤ) ∧ ((¬∃ k : ℤ, x*y=5*k^2) → 4*pivot f^2≤n) := by
  refine ⟨?_,fun ⟨_,_,_,h,_⟩ => h.good⟩
  intro h
  obtain ⟨v,hq,hx,he⟩ := pointOfGood h
  have hs := not_square (by omega : v.N%8=7) hq
  have hp : 0<v.x*v.y := hx.lt_of_ne (fun h => hs ⟨0,by rw [← h,mul_zero]⟩)
  obtain ⟨f,hf,hm,h₁,h₂⟩ := bound hq hp hs
  have hh : 2*(v.x*v.y)≤(n:ℤ) := by
    rw [← he,Point.N]
    nlinarith [sq_nonneg (v.x-v.y),sq_nonneg v.z,sq_nonneg v.w]
  exact ⟨f,_,_,fits_of hf hm hx he,h₁,by linarith,fun ht => by linarith [h₂ ht]⟩

end FourSquareRefinement.PivotMin
