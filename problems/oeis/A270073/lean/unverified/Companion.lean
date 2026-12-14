import Mate
namespace FourSquareRefinement.Spin

lemma nonsplitBounds {u v : Point} (hq : v.Q=0) (hu : u.Q=0) (ho : u.polar v=0)
    (h : ¬Split v) (hn : 10000<v.N) (hd : 0<v.disc u) (he : v.disc u ≤ 2000*v.N)
    (hb : 2*|v.dot u| ≤ v.N) :
    3*v.N ≤ 4*v.disc u ∧ u.N ≤ 3000 := by
  have hm : 0<u.N := by
    apply pos_of_mul_pos_right _ (show 0 ≤ v.N by omega)
    unfold Point.disc at hd
    nlinarith [sq_nonneg (v.dot u)]
  have hl : u.N < v.N := by
    have ht : (2*|v.dot u|)^2 ≤ v.N^2 := by gcongr
    rw [mul_pow,sq_abs] at ht
    unfold Point.disc at he
    nlinarith
  have hx : 2*|v.dot u| ≤ u.N := by
    by_contra! hh
    rw [Point.symmDot] at hh
    exact h (splitStep hq hu ho hm hl hh)
  have hs : (2*|v.dot u|)^2 ≤ u.N^2 := by gcongr
  rw [mul_pow,sq_abs] at hs
  have hy : 3*v.N*u.N ≤ 4*v.disc u := by
    unfold Point.disc; nlinarith
  constructor <;> nlinarith [show 1 ≤ u.N by omega]

structure Mate (v p : Point) (f g h : Spin) : Prop where
  produces : f.Produces h p
  polar : p.polar v=0
  small : p.N ≤ 3000
  trans : g.omegaPair h ≠ 0
  pairing : |g.omegaPair h| ≤ 2

lemma smallMate {v : Point} {f g : Spin} (h : f.Produces g v)
    (hn : 10000<v.N) (hf : f.K ≤ 2000*v.N)
    (hns : ¬Split v) :
    3*v.N ≤ 4*f.K ∧ ∃ p h', Mate v p f g h' := by
  obtain ⟨p,hp,hd,hk,hb⟩ := mate (f:=f) ⟨g,h⟩ (noSplitPrim (cone h) (by omega) hns) (by omega)
  have ho := copolar hp (show f.Contains v from ⟨g,h⟩)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨ht,hl⟩ := nonsplitBounds (cone h) (cone hj) ho hns hn hd (hk.trans hf) hb
  have hr : 4*v.disc p=f.K*(g.omegaPair j)^2 := producingDet h hj
  have hpos := Kpos (Hpos h (by omega))
  refine ⟨by omega,p,j,hj,ho,hl,?_,?_⟩
  · intro hz; rw [hz] at hr; nlinarith
  · have hm : (g.omegaPair j)^2 ≤ 4 := le_of_mul_le_mul_left (by linarith) hpos
    nlinarith [sq_abs (g.omegaPair j)]

end FourSquareRefinement.Spin
