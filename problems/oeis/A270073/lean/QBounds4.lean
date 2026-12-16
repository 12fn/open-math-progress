import QBasis4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

structure Data (Q L B J : ℤ) : Prop where
  pos : 0<Q
  low : 0<L
  order : L≤B
  sign : 0≤J
  angle : 2*J≤L
  norm : L*B=2*Q^2+J^2

lemma Data.upper (s : Data Q L B J) : 3*L^2≤8*Q^2 := by
  nlinarith [s.norm,s.sign,s.angle,mul_le_mul_of_nonneg_left s.order s.low.le]

lemma Data.upperB (s : Data Q L B J) (hl : Q≤L) : 4*B≤9*Q := by
  apply le_of_mul_le_mul_left _ s.low
  have hu : L≤2*Q := by nlinarith [s.upper,s.pos]
  nlinarith [s.norm,s.sign,s.angle,mul_nonneg (sub_nonneg.mpr hl)
    (show 0≤8*Q-L by linarith [s.pos])]

lemma Data.budget (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) :
    2*Q*(L-Q)+Q*(B-2*Q)≤J^2 := by
  nlinarith [s.norm,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

lemma Data.delta (s : Data Q L B J) : 0≤L+B-2*J ∧ J≤Q := by
  have he : L≤2*Q := by nlinarith [s.upper,s.pos]
  have := s.angle
  have := s.order
  have := s.low
  omega

lemma Data.gap (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) :
    Q*(L+B-2*J)≤3*Q^2-2*Q*J+J^2 := by
  linarith [s.budget hl hb,mul_nonneg s.pos.le (sub_nonneg.mpr hl)]

lemma Data.wide (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : Q≤5*J) :
    (L+B-2*J)^2 < 7*Q^2 := by
  obtain ⟨ha,hu⟩ := s.delta
  have h : 25*(L+B-2*J)≤66*Q := by
    apply le_of_mul_le_mul_left _ s.pos
    nlinarith only [s.gap hl hb,mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hu),hj,
      mul_nonneg s.pos.le (sub_nonneg.mpr hj)]
  nlinarith [s.pos]


end FourSquareRefinement.QuarticEdge
