import DiscSupport4
namespace FourSquareRefinement.Sieve
open Finset Disc
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

noncomputable def tileChart (p : ℕ) [Fact p.Prime] (q : ℕ) : Finset (ZMod p) :=
  (univ ×ˢ support (radius p q)).image fun t : Bool × ℤ × ℤ =>
    let u := (generator q).1
    let w := chooseSign t.1 (generator q).2
    ((u*t.2.1-w*t.2.2:ℤ):ZMod p)/((w*t.2.1+u*t.2.2:ℤ):ZMod p)

lemma in_tile {x y c e : ℤ} (hy : (y:ZMod p)≠0) (b : Bool)
    (hx : x=(generator q).1*c-chooseSign b (generator q).2*e)
    (he : y=chooseSign b (generator q).2*c+(generator q).1*e)
    (hr : c^2+e^2≤(radius p q:ℤ)) :
    (x:ZMod p)/y ∈ tileChart p q := by
  obtain ⟨a,d,m,hs,hc,hd⟩ := normalize c e hr
  let u := (generator q).1
  let w := chooseSign b (generator q).2
  have h1 : x=m*(u*a-w*d) := by rw [hx,hc,hd]; unfold u w; ring
  have h2 : y=m*(w*a+u*d) := by rw [he,hc,hd]; unfold u w; ring
  rw [h2,Int.cast_mul] at hy
  refine mem_image.mpr ⟨(b,a,d),mem_product.mpr ⟨mem_univ _,hs⟩,?_⟩
  rw [h1,h2,Int.cast_mul m,Int.cast_mul m,mul_div_mul_left _ _ (left_ne_zero_of_mul hy)]



lemma tile_size (p : ℕ) [Fact p.Prime] (hq : 0<q) (hl : 2^32*q≤p) :
    (#(tileChart p q):ℝ) ≤ 49*(p:ℝ)/(20*q) := by
  have hh : #(tileChart p q) ≤ 2 * #(support (radius p q)) := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
  have hR : 2^32≤radius p q := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<6*q)).mpr
    linarith
  have hs := tile_limit hR
  have hu := support_size (radius p q)
  have ht : 10* #(tileChart p q) ≤ 21*radius p q := by omega
  have hc : 6*q*radius p q≤7*p := Nat.mul_div_le _ _
  rw [le_div_iff₀ (by positivity)]
  have hb : #(tileChart p q)*(20*q)≤49*p := by
    nlinarith [Nat.mul_le_mul_right q ht]
  exact_mod_cast hb

noncomputable def joint (p : ℕ) [Fact p.Prime] (q : ℕ) := gridChart p q ∩ tileChart p q

lemma joint_cover : bad p ⊆ (factors p).biUnion (joint p) := by
  intro v hv
  obtain ⟨x,y,hl,hx,hy,hs⟩ := tightBad hv
  obtain ⟨q,hq,hd⟩ := normFactor x y hs
  have h₁ : 0 < x^2+y^2 := by
    by_contra! he
    have hz : x^2+y^2=0 := le_antisymm he (by positivity)
    exact hs ⟨0,by simp [hz]⟩
  have h₂ := Int.le_of_dvd h₁ hd
  have ht : q≤top p := by unfold top; omega
  obtain ⟨b,c,e,hX,hY,he⟩ := decompose hq.1 (generator_eq hq.2.1) hd
  have hq' : 0<(q:ℤ) := by exact_mod_cast hq.1.pos
  have hr : c^2+e^2≤(radius p q:ℤ) := by
    unfold radius
    rw [Int.natCast_ediv]
    apply (Int.le_ediv_iff_mul_le (by push_cast; positivity)).mpr
    push_cast
    linarith
  refine mem_biUnion.mpr ⟨q,factor_iff.mpr ⟨hq,ht⟩,mem_inter.mpr ?_⟩
  have hh := And.intro (in_grid hy b hX hY hr) (in_tile hy b hX hY hr)
  rwa [hx,mul_div_cancel_right₀ _ hy] at hh

end FourSquareRefinement.Sieve
