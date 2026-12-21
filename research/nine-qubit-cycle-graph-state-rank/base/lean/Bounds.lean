import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
open Module LinearMap

namespace RingRank

section Slice
variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U] [Module K V] [Module K W] [Module K U]
    [FiniteDimensional K V] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem drop (f : V →ₗ[K] W) (g : W →ₗ[K] U) :
    finrank K (range (g.comp f)) + finrank K ↥(range f ⊓ ker g) =
      finrank K (range f) := by
  have h := (g.domRestrict (range f)).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, ← range_comp] at h
  exact h

/-- A failed containment costs at least one dimension. -/
theorem slack (P Q : Submodule K W) (d : ℕ) (hd : d ≤ 1)
    (fail : Q ≤ P → d = 0) :
    finrank K ↥(P ⊓ Q) + d ≤ finrank K Q := by
  have le : P ⊓ Q ≤ Q := inf_le_right
  by_cases h : Q ≤ P
  · rw [fail h, Nat.add_zero]
    exact Submodule.finrank_mono le
  · have strict : P ⊓ Q < Q :=
      lt_of_le_not_ge le (fun hh => h (hh.trans inf_le_left))
    have := Submodule.finrank_lt_finrank_of_lt strict
    omega

/-- A and B have full rank R, the slice has rank at most R/2.
    The two costs are 1 for a failed inclusion and 0 otherwise. -/
theorem slice_bound (A : V →ₗ[K] W) (D : W →ₗ[K] W) (B : W →ₗ[K] V)
    (R k r x y : ℕ) (hw : finrank K W = r) (ha : finrank K (range A) = R)
    (hb : finrank K (range B) = R) (hd : finrank K (ker D) = k)
    (hs : 2 * finrank K (range (B.comp (D.comp A))) ≤ R)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (fa : ker D ≤ range A → x = 0)
    (fb : ker B ≤ range D → y = 0) :
    3 * R + 2 * (x + y) ≤ 2 * (r + k) := by
  have h₁ := drop A D
  have h₂ := drop (D.comp A) B
  have t₁ := slack (range A) (ker D) x hx fa
  have t₂ := slack (range (D.comp A)) (ker B) y hy
    (fun h => fb (h.trans (LinearMap.range_comp_le_range A D)))
  have h₃ := B.finrank_range_add_finrank_ker
  omega
end Slice
#print axioms slice_bound

/-- Three available axes. The six entries count separate signed rays. -/
theorem three_axes (r R x₀ x₁ y₀ y₁ z₀ z₁ dx dy dz : ℕ)
    (budget : x₀+x₁+y₀+y₁+z₀+z₁ ≤ r)
    (x0 : 3*R+2*dx ≤ 2*(r+x₀)) (x1 : 3*R+2*dx ≤ 2*(r+x₁))
    (y0 : 3*R+2*dy ≤ 2*(r+y₀)) (y1 : 3*R+2*dy ≤ 2*(r+y₁))
    (z0 : 3*R+2*dz ≤ 2*(r+z₀)) (z1 : 3*R+2*dz ≤ 2*(r+z₁)) :
    9*R+2*(dx+dy+dz) ≤ 7*r := by omega

/-- Hitting one site in two incompatible checks. -/
theorem conflict (k q d e a b : ℕ)
    (sep : a+b ≤ k) (ha : q ≤ a+2*d) (hb : q ≤ b+2*e) :
    2*q ≤ k+2*(d+e) := by omega

abbrev Site := Fin 7

/-- Only the local consequences needed from each paired cut are retained.
    A relation X i t s says term t uses X ray s at site i. -/
structure Profile (r : ℕ) where
  X : Site → Fin r → Bool → Prop
  Y : Site → Fin r → Bool → Prop
  Z : Site → Fin r → Prop
  x : Site → Bool → ℕ
  y : Site → Bool → ℕ
  z : Site → Bool → ℕ
  budget : ∀ i, x i false + x i true + y i false + y i true + z i false + z i true ≤ r
  xmin : ∀ i s, 13 ≤ r + x i s
  ymin : ∀ i s, 12 ≤ r + y i s
  zmin : ∀ i s, 13 ≤ r + z i s
  separate : ∀ i t s, X i t s → ¬ Z i t
  disjoint : ∀ i t s s', X i t s → ¬ Y i t s'
  occurs : ∀ i s, 0 < y i s → ∃ t, Y i t s
  xpair : ∀ i t s, X i t s → r + x i s = 13 → Z (i+1) t
  ypair : ∀ i t s, Y i t s → r + y i s = 12 →
    (∃ b, Y (i+1) t b) ∧ (∃ b, X (i+2) t b) ∧ (∃ b, X (i+3) t b)

private theorem rotate : ∀ i : Site, (i+5)+2=i ∧ (i+5)+3=i+1 := by decide +kernel

theorem heptagon {r : ℕ} (p : Profile r) : 12 ≤ r := by
  by_contra hr
  have tight (i : Site) : r = 11 ∧ ∃ b, p.y i b = 1 := by
    have b := p.budget i
    have xf := p.xmin i false
    have xt := p.xmin i true
    have yf := p.ymin i false
    have yt := p.ymin i true
    have zf := p.zmin i false
    have zt := p.zmin i true
    constructor
    · omega
    · by_cases h : p.y i false = 1
      · exact ⟨false,h⟩
      · exact ⟨true, by omega⟩
  have eq := (tight 0).1
  have large (i : Site) : ∃ b, 3 ≤ p.x i b := by
    obtain ⟨s,hs⟩ := (tight (i+5)).2
    obtain ⟨t,ht⟩ := p.occurs (i+5) s (by omega)
    obtain ⟨_,⟨b,hb⟩,⟨c,hc⟩⟩ := p.ypair (i+5) t s ht (by omega)
    rw [(rotate i).1] at hb
    rw [(rotate i).2] at hc
    have h := p.xmin i b
    exact ⟨b, by
      by_contra hsmall
      exact p.separate _ _ _ hc (p.xpair i t b hb (by omega))⟩
  have both (i : Site) (s : Bool) : r + p.y i s = 12 := by
    obtain ⟨b,hb⟩ := large i
    have h := p.budget i
    have xf := p.xmin i false
    have xt := p.xmin i true
    have yf := p.ymin i false
    have yt := p.ymin i true
    have zf := p.zmin i false
    have zt := p.zmin i true
    cases b <;> cases s <;> omega
  obtain ⟨t,ht⟩ := p.occurs 0 false (by have := both 0 false; omega)
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,_⟩ := p.ypair 0 t false ht (both 0 false)
  obtain ⟨d,hd⟩ := (p.ypair _ t b hb (both _ b)).1
  exact p.disjoint _ t c d hc hd
#print axioms three_axes
#print axioms conflict
#print axioms heptagon
end RingRank
