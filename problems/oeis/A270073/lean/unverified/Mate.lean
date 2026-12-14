import PrimitiveV
namespace FourSquareRefinement.Point

def disc (u v : Point) := u.N*v.N-(u.dot v)^2

lemma symmDot (u v : Point) : u.dot v=v.dot u := by unfold dot; ring

lemma bilinear (u v : Point) (a b c d : ℤ) :
    (u.comb v a b).dot (u.comb v c d) =
    a*c*u.N+(a*d+b*c)*(u.dot v)+b*d*v.N := by
  simp only [dot,N,comb]; ring

lemma detRule (u v : Point) (a b c d : ℤ) :
    (u.comb v a b).disc (u.comb v c d) = (a*d-b*c)^2*u.disc v := by
  rw [disc,Point.norm_comb,Point.norm_comb,bilinear,disc]; ring

lemma centerRule (u v : Point) (k : ℤ) :
    u.disc (v.comb u 1 (-k))=u.disc v ∧
    u.dot (v.comb u 1 (-k))=u.dot v-u.N*k := by
  have h : u.dot (v.comb u 1 (-k))=u.dot v-u.N*k := by
    simp only [dot,comb,N]; ring
  refine ⟨?_,h⟩
  rw [disc,norm_comb,h,disc,symmDot v u]; ring

end FourSquareRefinement.Point
namespace FourSquareRefinement.Spin

lemma Primitive.plane {p q v : Point} {a b : ℤ} (h : Primitive v) (he : p.comb q a b=v) :
    IsCoprime a b := by
  rw [← he] at h
  have hd := Int.gcd_dvd_left a b
  have hc := Int.gcd_dvd_right a b
  have h₁ : (Int.gcd a b:ℤ)^2=1 := by
    apply h <;> exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hc _)
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h₂ : (Int.gcd a b:ℤ)=1 := by nlinarith [Int.natCast_nonneg (Int.gcd a b)]
  exact_mod_cast h₂

lemma mate {v : Point} {f : Spin} (hv : f.Contains v) (hs : Primitive v) (hp : 0<v.N) :
    ∃ u : Point, f.Contains u ∧ 0<v.disc u ∧ v.disc u ≤ f.K ∧ 2*|v.dot u| ≤ v.N := by
  obtain ⟨p,q,a,b,hm,hq,he,hd⟩ := basis hv
  have hc := hs.plane he
  obtain ⟨d,c,hcd⟩ := hc
  let w := p.comb q (-c) d
  have hh : v.disc w = p.disc q := by
    unfold w
    rw [← he,Point.detRule,show a*d-b*(-c)=1 by linarith]; ring
  have hw : f.Contains w := combine hm hq _ _
  obtain ⟨k,h₁,h₂⟩ := center v.N (v.dot w) hp
  obtain ⟨h₃,h₄⟩ := v.centerRule w k
  have hK := Kpos (Hpos hv.choose_spec hp)
  change 4*p.disc q=f.K ∨ p.disc q=f.K at hd
  refine ⟨_,combine hw hv 1 (-k),by omega,by omega,?_⟩
  rw [h₄]
  rcases le_total 0 (v.dot w-v.N*k) with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]; linarith

end FourSquareRefinement.Spin
