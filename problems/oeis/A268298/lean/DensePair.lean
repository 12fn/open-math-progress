import NineRatio
open Finset OMA.S_oeis_a268298
namespace A268298

theorem narrow_opposition {M k f g D l : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : l<9*D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ l < 9*min (3^(k+1)*y) x := by
  obtain ⟨x,y,hx,hy,hxy,hs,hz⟩ :=
    opposing_exists h3 he hf hg hfg hD hp hd hl (nine_cut hd hl hu).1 (nine_cut hd hl hu).2
  exact ⟨x,y,hx,hy,hxy,hs,by omega⟩

def densePair (t M : ℕ) : Prop :=
  ∃ f g x y : ℕ, 1 < f ∧ 0 < g ∧ f*g=M ∧ 1 < x ∧ 0 < y ∧ x*y=M ∧
    G (t*y) x * G (t*g) f < 0 ∧ min (t*y) x < min (t*g) f ∧ max (t*g) f < 9*min (t*y) x

