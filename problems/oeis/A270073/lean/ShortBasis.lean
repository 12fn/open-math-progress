import Span
namespace FourSquareRefinement.Spin

def Basis (f : Spin) (v : Point) (D : ℤ) (p q : Point) :=
  f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=D ∧
  ∃ a b : ℤ, p.comb q a b=v

lemma basisPos {f : Spin} {v p q : Point} {D : ℤ}
    (hp : Basis f v D p q) (hd : 0 < D) : 0 < p.N := by
  have h₁ := hp.2.2.1
  have h₂ : 0 < p.N*q.N := by nlinarith [sq_nonneg (p.dot q)]
  exact pos_of_mul_pos_left h₂ (by unfold Point.N; positivity)

lemma switched {f : Spin} {v p q : Point} {D : ℤ}
    (hp : Basis f v D p q) (k : ℤ) : Basis f v D (q.comb p 1 (-k)) p := by
  obtain ⟨hp,hq,hd,a,b,he⟩ := hp
  refine ⟨combine hq hp _ _,hp,?_,b,a+b*k,?_⟩
  · rw [Point.norm_comb]
    rw [show (q.comb p 1 (-k)).dot p = q.dot p - k*p.N by
          simp only [Point.comb,Point.dot,Point.N]; ring,
        show q.dot p = p.dot q by unfold Point.dot; ring]
    linear_combination hd
  · rw [← he]
    simp only [Point.comb]
    congr 1 <;> ring

lemma gauss {f : Spin} {v : Point} {D : ℤ} (hd : 0 < D)
    (p q : Point) (hp : Basis f v D p q) :
    ∃ x y : Point, Basis f v D x y ∧ 0 < x.N ∧ x.N ≤ y.N ∧
      2*|x.dot y| ≤ x.N ∧ 3*x.N^2 ≤ 4*D := by
  have ha := basisPos hp hd
  obtain ⟨k,hk,hk'⟩ := center p.N (p.dot q) ha
  let r := q.comb p 1 (-k)
  have hs : Basis f v D r p := switched hp k
  rcases lt_or_ge r.N p.N with hlt|hle
  · exact gauss hd r p hs
  have hb : p.dot r = p.dot q - p.N*k := by
    simp only [r,Point.dot,Point.comb,Point.N]
    ring
  rw [← hb] at hk hk'
  have hpr : Basis f v D p r := by
    obtain ⟨hr,hp,hD,a,b,he⟩ := hs
    refine ⟨hp,hr,?_,b,a,?_⟩
    · rw [mul_comm,show p.dot r = r.dot p by unfold Point.dot; ring]; exact hD
    · rw [← he]; simp only [Point.comb]; congr 1 <;> ring
  refine ⟨p,r,hpr,ha,hle,?_,?_⟩
  · rcases le_total 0 (p.dot r) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  · nlinarith [hpr.2.2.1,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
termination_by p.N.toNat
decreasing_by
  change r.N.toNat < p.N.toNat
  omega

end FourSquareRefinement.Spin
