import TwoSign6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

lemma even_sum (hu : u%2=1) (hv : v%2=1) (hac : a%2=c%2) : 2 ∣ u*a+v*c := by
  have h₁ : (u*a)%2=a%2 := by rw [Int.mul_emod,hu];simp
  have h₂ : (v*c)%2=c%2 := by rw [Int.mul_emod,hv];simp
  omega

theorem Data.pell {X Y k : ℤ} (h : Data n (k*X) (k*Y) f z w)
    (hn : n%4=3) (hp : Pell (X*Y)) : unitTest n (k*X) (k*Y) := by
  by_contra hu
  obtain ⟨hx,hy,hb,hd,hac,_⟩ := h.odd_case hn hu
  have hX := (odd_of_pair hx).2
  have hY := (odd_of_pair hy).2
  obtain ⟨u,v,ho,hv,he,⟨D,hD⟩,⟨B,hB⟩⟩ := sign_choice hp hY hb hd
  obtain ⟨A,hA⟩ := even_sum ho (mul_odd hY hv) hac
  obtain ⟨C,hC⟩ := even_sum (mul_odd hX hv) ho hac
  let g : Spin := ⟨A,2*B,C,2*D⟩
  have hh : Doubles (PivotMin.prod (turn X Y u v) f) g := by
    simp only [Doubles,PivotMin.prod,turn,g]
    exact ⟨hA,by linarith only [hB],hC,by linarith only [hD]⟩
  exact hu ((h.transport he hh).halve ⟨_,rfl⟩ ⟨_,rfl⟩)

theorem alternative (hn : n%4=3) (hf : Fits n f x y) (hm : |pivot f|=2) :
    unitTest n x y ∨ (x*y%8=5 ∧
      ∀ k X Y : ℤ, x=k*X → y=k*Y → ¬Pell (X*Y)) := by
  obtain ⟨z,w,h⟩ := data_of hf hm
  by_cases hu : unitTest n x y
  · exact .inl hu
  refine .inr ⟨h.five hn hu,?_⟩
  rintro k X Y rfl rfl hp
  exact hu (h.pell hn hp)

end FourSquareRefinement.TwoPivot
