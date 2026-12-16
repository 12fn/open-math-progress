import RectNorm4
namespace FourSquareRefinement.Sieve
open Finset BoxCount
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

def radius (p q : ℕ) := 7*p/(6*q)

noncomputable def gridChart (p : ℕ) [Fact p.Prime] (q : ℕ) : Finset (ZMod p) :=
  (univ ×ˢ support (radius p q).sqrt).image fun t : Bool × ℤ × ℤ =>
    let u := (generator q).1
    let w := chooseSign t.1 (generator q).2
    ((u*t.2.1-w*t.2.2:ℤ):ZMod p)/((w*t.2.1+u*t.2.2:ℤ):ZMod p)

lemma grid_size (p : ℕ) [Fact p.Prime] (hq : 0<q) :
    (#(gridChart p q):ℝ) ≤ 3*(p:ℝ)/q+12 := by
  have hh : #(gridChart p q) ≤ 2 * #(support (radius p q).sqrt) := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
  have ht : 7 * #(gridChart p q)≤18*(radius p q)+84 := by
    have hu := Nat.sqrt_le (radius p q)
    have hv := support_size (radius p q).sqrt
    rw [sq] at hv
    omega
  have hc : 6*q*radius p q≤7*p := Nat.mul_div_le _ _
  have hq' : 0<(q:ℝ) := by positivity
  rw [← sub_le_iff_le_add,le_div_iff₀ hq']
  have hs : #(gridChart p q)*q ≤ 3*p+12*q := by
    nlinarith [Nat.mul_le_mul_right q ht]
  rw [sub_mul,sub_le_iff_le_add]
  exact_mod_cast hs

lemma in_grid {x y c e : ℤ} (hy : (y:ZMod p)≠0) (b : Bool)
    (hx : x=(generator q).1*c-chooseSign b (generator q).2*e)
    (he : y=chooseSign b (generator q).2*c+(generator q).1*e)
    (hr : c^2+e^2≤(radius p q:ℤ)) :
    (x:ZMod p)/y ∈ gridChart p q := by
  obtain ⟨a,d,m,hs,hc,hd⟩ := normalize c e hr
  let u := (generator q).1
  let w := chooseSign b (generator q).2
  have h1 : x=m*(u*a-w*d) := by rw [hx,hc,hd]; unfold u w; ring
  have h2 : y=m*(w*a+u*d) := by rw [he,hc,hd]; unfold u w; ring
  rw [h2,Int.cast_mul] at hy
  refine mem_image.mpr ⟨(b,a,d),mem_product.mpr ⟨mem_univ _,hs⟩,?_⟩
  rw [h1,h2,Int.cast_mul m,Int.cast_mul m,mul_div_mul_left _ _ (left_ne_zero_of_mul hy)]


end FourSquareRefinement.Sieve
