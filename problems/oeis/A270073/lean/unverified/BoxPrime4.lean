import BoxBad4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

noncomputable def captures (q K : ℕ) :=
  (box 0 K).filter fun z => (z.1:ZMod q)^2+(z.2:ZMod q)^2=0

lemma captures_card (hq : q.Prime) (hs : IsSquare (-1:ZMod q)) (K : ℕ) :
    q * #(captures q K) ≤ 2*(K+2*((3*q).sqrt+1))^2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv⟩ := hs
  have h : captures q K ⊆ fiber v 0 0 K ∪ fiber (-v) 0 0 K := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,he⟩ := mem_filter.mp hz
    change (x:ZMod q)^2+(y:ZMod q)^2=0 at he
    have hh : ((x:ZMod q)-v*y)*((x:ZMod q)- -v*y)=0 := by
      linear_combination he + (y:ZMod q)^2*hv
    rw [mem_union]
    rcases mul_eq_zero.mp hh with hh|hh
    · exact .inl (mem_filter.mpr ⟨hx,hh⟩)
    exact .inr (mem_filter.mpr ⟨hx,hh⟩)
  have hh := Nat.mul_le_mul_left q ((card_le_card h).trans (card_union_le _ _))
  have ha := upper (roots_cover (v:=v) hq.pos (by rw [sq,← hv])) K
  have hb := upper (roots_cover (v:=-v) hq.pos (by rw [neg_sq,sq,← hv])) K
  rw [mul_add] at hh
  unfold count at ha hb
  omega

open scoped Classical in
noncomputable def eligible (p K : ℕ) := (Icc 1 (2*K^2)).filter (Sieve.Eligible p)
lemma eligible_spec : q ∈ eligible p K ↔ Sieve.Eligible p q ∧ q≤2*K^2 := by
  classical
  rw [eligible,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.pos,h.2⟩,h.1⟩⟩

lemma cover [Fact p.Prime] (hK : K<p) :
    targets p K ⊆ (eligible p K).biUnion (fun q => captures q K) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hh,h⟩ := mem_filter.mp hz
  have hv : ¬IsSquare (1+((x:ZMod p)/y)^2) := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hy := within hK hh
  have ht : ¬IsSquare ((x^2+y^2:ℤ):ZMod p) := by
    rintro ⟨s,hs⟩
    apply hv
    refine ⟨s/y,?_⟩
    push_cast at hs
    rw [← sq,div_pow,div_pow]
    field_simp
    linear_combination hs
  obtain ⟨q,hq,hd⟩ := Sieve.normFactor x y ht
  have ha : 0<x ∧ x≤K := mem_Ioc.mp (mem_product.mp hh).1
  have hb : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hh).2
  have hl : q≤2*K^2 := by
    have he := Int.le_of_dvd (show 0<x^2+y^2 by nlinarith [ha.1]) hd
    exact_mod_cast (show (q:ℤ)≤2*(K:ℤ)^2 by nlinarith [ha.1,ha.2,hb.1,hb.2])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact mem_biUnion.mpr ⟨q,eligible_spec.mpr ⟨hq,hl⟩,mem_filter.mpr ⟨hh,hd⟩⟩


end FourSquareRefinement.Boxes
