import BoundPlane
namespace FourSquareRefinement.Spin

variable {v p q : Point} {a b D : ℤ}

lemma Reduced.transverse (h : Reduced v p q a b D) :
    p.polar v=0 ∧ q.polar v=0 := by
  have hp := h.cp
  have hq := h.cq
  have ho := h.polar
  rw [← h.eqn]
  simp only [Point.polar,Point.comb,Point.Q] at *
  constructor
  · linear_combination 2*a*hp+b*ho
  · linear_combination a*ho+2*b*hq

lemma Reduced.nonzero (h : Reduced v p q a b D) {n : ℕ} (hsf : Squarefree n)
    (hn : v.N=(n:ℤ)) (hl : 16 < v.N) : b ≠ 0 := by
  intro hb
  have he : (n:ℤ)=a^2*p.N := by simpa [hb,hn] using h.norm
  have hd : a.natAbs*a.natAbs ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← sq,Int.natAbs_sq,he]
    exact dvd_mul_right _ _
  have ha := Nat.isUnit_iff.mp (hsf _ hd)
  have ha' : a^2=1 := by rw [← Int.natAbs_sq,ha]; norm_num
  rw [ha',one_mul] at he
  have hm := h.short
  rw [← he,← hn] at hm
  nlinarith

lemma Reduced.mid (h : Reduced v p q a b D) (hr : 2*|p.dot v| ≤ p.N) :
    2*|a| ≤ 1+|b| := by
  apply le_of_mul_le_mul_right _ h.left
  have h₁ : |a| *p.N ≤ |p.dot v|+|b| *|p.dot q| := by
    rw [← abs_of_pos h.left,← abs_mul,← abs_mul,
      show a*p.N=p.dot v-b*p.dot q from by linarith [h.linear.1]]
    exact abs_sub _ _
  linarith [mul_le_mul_of_nonneg_left h.center (abs_nonneg b)]

lemma Reduced.rightDescent (h : Reduced v p q a b D) (hr : 2*|p.dot v| ≤ p.N)
    (hb : 2 ≤ |b|) : q.N < v.N ∧ q.N < 2*|q.dot v| := by
  have hp := h.left
  have ho := h.ordered
  have hq : 0 < q.N := hp.trans_le ho
  constructor
  · have he : 4 ≤ b^2 := by nlinarith [sq_abs b]
    nlinarith [h.coef]
  have he : |b| *q.N ≤ |q.dot v|+|a| *|p.dot q| := by
    rw [← abs_of_pos hq,← abs_mul,← abs_mul,
      show b*q.N=q.dot v-a*p.dot q from by linarith [h.linear.2]]
    exact abs_sub _ _
  nlinarith only [he,hq,mul_le_mul_of_nonneg_left (h.center.trans ho) (abs_nonneg a),
    mul_le_mul_of_nonneg_right (h.mid hr) hq.le,mul_le_mul_of_nonneg_right hb hq.le]

lemma Reduced.tiny (h : Reduced v p q a b D) (hr : 2*|p.dot v| ≤ p.N)
    (hb : |b|=1) (hl : 64 < v.N) : p.N ≤ 12 := by
  have hs : (2*|p.dot v|)^2 ≤ p.N^2 := by gcongr
  rw [mul_pow,sq_abs] at hs
  have ha : b^2=1 := by rw [← sq_abs,hb]; norm_num
  have hd := h.disc
  rw [ha,one_mul] at hd
  have hb' : p.N ≤ 16 := by
    by_contra! he
    nlinarith [h.short,h.small]
  by_contra! he
  nlinarith [h.small,h.left]

end FourSquareRefinement.Spin
