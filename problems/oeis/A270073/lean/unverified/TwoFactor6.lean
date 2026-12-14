import TwoChart6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}
open PivotMin
variable {s : State}


lemma Rows.factor (h : Rows x y f) :
    ∃ (s : State) (r g : Spin), seed x y s ∧ chart x y s r ∧ f=prod r g := by
  rcases h with ⟨⟨a,ha⟩,⟨d,hd⟩,⟨v,rfl⟩⟩|⟨⟨b,hb⟩,⟨c,hc⟩,⟨u,rfl⟩⟩|⟨⟨a,ha⟩,⟨d,hd⟩,⟨v,hv⟩⟩
  · refine ⟨_,_,⟨a,f.b,f.c,d⟩,.inl ⟨rfl,rfl,rfl⟩,rowA x v,?_⟩
    cases f
    simp [prod];exact ⟨ha,hd⟩
  · refine ⟨_,_,⟨f.a,b,c,f.d⟩,.inr (.inl ⟨by ring,rfl,rfl⟩),rowB u y,?_⟩
    cases f
    simp [prod];exact ⟨hb,hc⟩
  rw [show y=2*v+x by omega]
  refine ⟨_,_,⟨a,f.b,f.c,d⟩,.inr (.inr ⟨rfl,.inl rfl,by ring⟩),(rowC x v).1,?_⟩
  cases f
  simp [prod] at *
  omega

lemma chart.product {r : Spin} (h : chart x y s r) (g : Spin) :
    pivot (prod r g)=2*pivot g ∧ base x y (prod r g)=scaled 2 (change s g) := by
  rw [product_det,h.1,basis_change,h.2,scaled_change]
  exact ⟨rfl,rfl⟩

end FourSquareRefinement.TwoPivot
