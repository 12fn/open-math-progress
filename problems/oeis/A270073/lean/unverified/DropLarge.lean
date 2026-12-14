import ShrinkPlane
namespace FourSquareRefinement.Path
open Point

def Drop (p : Point) :=
  ∃ q, Walk p.N 4 p q ∧ 0 ≤ q.x*q.y ∧ 6*q.N ≤ 5*p.N

lemma squares (p : Point) :
    p.x^2 ≤ p.N ∧ p.y^2 ≤ p.N ∧ p.z^2 ≤ p.N ∧ p.w^2 ≤ p.N ∧ 0 ≤ p.N := by
  simp only [N]
  have := sq_nonneg p.x
  have := sq_nonneg p.y
  have := sq_nonneg p.z
  have := sq_nonneg p.w
  exact ⟨by linarith,by linarith,by linarith,by linarith,by positivity⟩

lemma dropLarge {p : Point} (hq : p.Q=0) (hx : 0 < p.x) (hy : p.x ≤ p.y)
    (hw : |p.w| ≤ p.y) (hz : |p.w| ≤ p.z) : Drop p := by
  obtain ⟨j,h,ht,hn⟩ := projected (z:=p.z) (w:=p.w) (t:=p.t) (sub_eq_zero.mp hq) hx hy hw hz
  let q := shear (shear p j .a) h .c
  change 4*q.t^2 ≤ p.x^2 at ht
  change 6*q.N ≤ 5*p.N at hn
  have hN : q.N ≤ p.N := by have := (squares p).2.2.2.2; omega
  have h₁ := (squares p).1
  have hj : j^2 ≤ 4*p.N :=
    param hx.ne' (tBound hq) (show (p.t-j*p.x)^2 ≤ p.N by
      change 4*(p.t-j*p.x)^2 ≤ p.x^2 at ht; nlinarith)
  have hh : h^2 ≤ 4*p.N := param (j:=h) hx.ne' (squares p).2.2.1 ((squares q).2.2.1.trans hN)
  have hq' : q.Q=0 := by unfold q; rw [shearQ,shearQ,hq]
  obtain ⟨u,hu,hs,hl⟩ := repair hq' hx ht
  have hw₁ : Walk p.N 2 p q := (glide p j .a hj).trans (glide _ h .c hh)
  exact ⟨u,hw₁.trans (hu.mono hN le_rfl),hs,by omega⟩

end FourSquareRefinement.Path
