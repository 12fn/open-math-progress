import QNarrow4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma Data.strict (s : Data Q L B J) (hl : Q<L) (hb : 2*Q≤B) : 0<J := by
  have h := s.budget hl.le hb
  have he : 0<Q*(L-Q) := mul_pos s.pos (sub_pos.mpr hl)
  have ht := s.sign
  have hu := mul_nonneg s.pos.le (sub_nonneg.mpr hb)
  by_contra! hh
  have : J=0 := by omega
  rw [this] at h
  linarith

lemma Data.close (s : Data Q L B J) (hl : Q<L) (hb : 2*Q≤B)
    (hf : Q^2≤L^2-2*f^2) (hg : 4*Q^2≤B^2-2*g^2) (hh : h^2=Q^2+4*f*g) :
    (L+B-2*J)^2-2*(h-f-g)^2 < 7*Q^2 := by
  rcases le_total Q (5*J) with hj|hj
  · linarith [s.wide hl.le hb hj,sq_nonneg (h-f-g)]
  have ha := s.parts hl.le hb hj hf hg
  have ht := cross_est s.pos s.sign hj ha hh
  have hu := (s.near hl.le hb hj).2.2
  have hm := mul_self_le_mul_self (show 0≤5*(L+B-2*J) by linarith [s.delta.1]) hu
  have hp := mul_pos s.pos (s.strict hl hb)
  linarith only [hm,ht,hp,mul_nonneg s.sign (sub_nonneg.mpr hj)]

lemma mod_eight (x y : ℤ) : (len x y:ZMod 8)≠7 := by
  unfold len
  push_cast
  exact (by decide : ∀ i j : ZMod 8, i^2+2*j^2≠7) _ _

lemma difference (s : Data Q (len x y) (len a b) (dot x y a b))
    (hQ : (Q:ZMod 8)=7) (hd : (x*b-y*a)^2=Q^2)
    (hf : Q^2≤form x y) (hg : 4*Q^2≤form a b) :
    form (x-a) (y-b)<7*Q^2 := by
  rw [f_eq] at hf hg
  have hl : Q<len x y := by
    refine lt_of_le_of_ne (by nlinarith [s.low,s.pos,sq_nonneg (x*y)]) ?_
    intro h
    exact mod_eight x y (by rw [← h,hQ])
  have hb : 2*Q≤len a b := by nlinarith [s.order,s.pos,sq_nonneg (a*b)]
  have hh : (x*b+y*a)^2=Q^2+4*(x*y)*(a*b) := by linear_combination hd
  apply lt_of_eq_of_lt _ (s.close hl hb hf hg hh)
  unfold form len dot; ring


end FourSquareRefinement.QuarticEdge
