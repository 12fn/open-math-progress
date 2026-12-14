import QBounds4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma Data.near (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : 5*J≤Q) :
    50*L≤51*Q ∧ 25*B≤51*Q ∧ 5*(L+B-2*J)≤15*Q-9*J := by
  have h₁ := s.budget hl hb
  have h₂ := mul_nonneg s.pos.le (sub_nonneg.mpr hl)
  have h₃ := mul_nonneg s.pos.le (sub_nonneg.mpr hb)
  have h₄ : 25*J^2≤Q^2 := by nlinarith [s.sign]
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ s.pos <;>
    linarith [mul_nonneg s.sign (sub_nonneg.mpr hj)]

lemma Data.parts (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : 5*J≤Q)
    (hf : Q^2≤L^2-2*f^2) (hg : 4*Q^2≤B^2-2*g^2) :
    25*(4*f^2+g^2)≤51*J^2 := by
  obtain ⟨ha,hb',_⟩ := s.near hl hb hj
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')
  linarith only [s.budget hl hb,hf,hg,h₁,h₂,mul_nonneg s.pos.le (sub_nonneg.mpr hl),mul_nonneg s.pos.le (sub_nonneg.mpr hb)]

lemma cross_est (hq : 0<Q) (hj : 0≤J) (hs : 5*J≤Q)
    (hg : 25*(4*f^2+g^2)≤51*J^2) (hh : h^2=Q^2+4*f*g) :
    10*(h-f-g)^2≥10*Q^2-41*Q*J := by
  have h₁ : 25*(f+g)^2 ≤ 64*J^2 := by
    linarith [sq_nonneg (4*f-g),sq_nonneg J]
  have h₂ : 25*(f-g)^2 ≤ 64*J^2 := by
    linarith [sq_nonneg (4*f+g),sq_nonneg J]
  have ha : 5*(f+g)≤8*J ∧ -(8*J)≤5*(f+g) := by constructor <;> nlinarith
  have hb : 10*h≤11*Q ∧ -(11*Q)≤10*h := by
    constructor <;> nlinarith [sq_nonneg (f-g)]
  have hc := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2)
  have hd := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.1)
  linarith only [hc,hd,hh,h₂,sq_nonneg (f+g),mul_nonneg hj (sub_nonneg.mpr hs),sq_nonneg J]


end FourSquareRefinement.QuarticEdge
