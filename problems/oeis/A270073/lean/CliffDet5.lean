import CliffPlane5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

lemma exchange_det (v u : Point) :
    (exchangePoint v).delta (exchangePoint u)=v.delta u := by
  rw [delta,exchangeNorm,exchangeNorm,delta]
  simp only [exchangePoint,Point.dot]
  ring

structure NormPlane (v u : Point) (f : Spin) (e : ℤ) : Prop where
  holds : Holds f v u
  normalized : ¬paired f
  primitive : ∃ g : Spin, pair g f=1
  det : v.delta u=f.K*e^2
  positive : 0<f.K
  nonzero : e≠0

theorem plane (hv : v.Q=0) (hu : u.Q=0) (hp : v.polar u=0) (hd : 0<v.delta u) :
    ∃ f e, NormPlane v u f e := by
  obtain ⟨a,b,i,j,h,hi,hj⟩ := common hv hu hp hd
  obtain ⟨f,g,hg,ho,hh⟩ := normalize hi hj h
  have he : ∃ e, v.delta u=f.K*e^2 := by
    rcases hh with ⟨a,b⟩|⟨a,b⟩
    · exact extract ho a b
    rw [← exchange_det]
    exact extract ho a b
  obtain ⟨e,he⟩ := he
  rw [he] at hd
  exact ⟨f,e,hh,ho,⟨g,hg⟩,he,pos_of_mul_pos_left hd (sq_nonneg e),
    by intro h; simp [h] at hd⟩

theorem possible (f : Spin) (e : ℤ) :
    ∃ v u : Point, v.Q=0 ∧ u.Q=0 ∧ v.polar u=0 ∧ v.delta u=f.K*e^2 := by
  obtain ⟨v,w,hv,hw,h⟩ := initialBasis f
  have hu := combine hw hw e 0
  refine ⟨v,_,cone hv.choose_spec,cone hu.choose_spec,copolar hv hu,?_⟩
  rw [delta,norm_comb,← h]
  simp only [Point.dot,comb]; ring

end FourSquareRefinement.Clifford
