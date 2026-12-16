import PrimitiveDual
namespace FourSquareRefinement.Spin
open Point

lemma prodAbs {a b x y : ℤ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a*b| ≤ x*y :=
  (abs_mul _ _).le.trans (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

lemma addAbs {a b x y : ℤ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a+b| ≤ x+y :=
  (abs_add_le _ _).trans (add_le_add ha hb)

lemma subAbs {a b x y : ℤ} (ha : |a| ≤ x) (hb : |b| ≤ y) : |a-b| ≤ x+y :=
  (abs_sub _ _).trans (add_le_add ha hb)

lemma cofBound {p q r e : Point}
    (ha : |p.polar q| ≤ 4) (hb : |p.polar r| ≤ 4) (hc : |q.polar r| ≤ 4)
    (hp : |p.polar e| ≤ 960) (hq : |q.polar e| ≤ 960) (hr : |r.polar e| ≤ 960) :
    |coefficient p q r e| ≤ 46080 := by
  have hc' : |-(q.polar r)| ≤ 4 := by rwa [abs_neg]
  exact prodAbs hc (addAbs (addAbs (prodAbs hc' hp) (prodAbs hb hq)) (prodAbs ha hr))

variable {v p q r : Point}

lemma Triple.bound (h : Triple v p q r) {e : Point} (he : Box e 2) :
    |restrict p q r e e| ≤ 140000000 := by
  have hp := pairBound (bounded h.nullP h.normP) he
  have hq := pairBound (bounded h.nullQ h.normQ) he
  have hr := pairBound (bounded h.nullR h.normR) he
  have hqp : |q.polar p| ≤ 4 := by rw [polarSwap]; exact h.pq.2
  have hrp : |r.polar p| ≤ 4 := by rw [polarSwap]; exact h.pr.2
  have hrq : |r.polar q| ≤ 4 := by rw [polarSwap]; exact h.qr.2
  have h₁ := cofBound h.pq.2 h.pr.2 h.qr.2 hp hq hr
  have h₂ := cofBound hqp h.qr.2 h.pr.2 hq hp hr
  have h₃ := cofBound hrp hrq h.pq.2 hr hp hq
  have hd : |volume p q r| ≤ 128 :=
    prodAbs (prodAbs (prodAbs (le_refl |(2:ℤ)|) h.pq.2) h.pr.2) h.qr.2
  rw [expansion,polarSwap e p,polarSwap e q,polarSwap e r]
  exact (subAbs (subAbs (subAbs (prodAbs hd (pairBound he he)) (prodAbs h₁ hp))
    (prodAbs h₂ hq)) (prodAbs h₃ hr)).trans (by decide)

lemma Triple.limit (h : Triple v p q r) (hv : v.Q=0) {w : Point} (hw : v.polar w=2)
    {e : Point} (he : Box e 2) (hm : e.polar (partner v p q r w)≠0) :
    |v.polar e| ≤ 560000000 := by
  have hp := prodAbs (le_refl |(4:ℤ)|) (h.bound he)
  rw [h.factor hv hw,abs_mul] at hp
  have ht := abs_pos.mpr hm
  norm_num at hp
  nlinarith [abs_nonneg (v.polar e)]

end FourSquareRefinement.Spin
