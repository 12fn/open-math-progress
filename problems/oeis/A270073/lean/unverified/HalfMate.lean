import Halved
namespace FourSquareRefinement.Spin

lemma halfMate {v : Point} {f g : Spin} (h : f.Produces g v)
    (hn : 1000000<v.N) (hf : f.K ≤ 1000*v.N)
    (hns : ¬Balanced v) :
    v.N ≤ 3*f.K ∧ ∃ p h', Mate v p f g h' := by
  obtain ⟨p,hp,hd,hk,hb⟩ := mate (f:=f) ⟨g,h⟩ (noHalfPrim (cone h) (by omega) hns) (by omega)
  have ho := copolar hp (show f.Contains v from ⟨g,h⟩)
  obtain ⟨j,hj⟩ := hp
  have hn' : 0 < v.N := by omega
  have hposp : 0 < p.N := by
    apply pos_of_mul_pos_right _ hn'.le
    unfold Point.disc at hd
    nlinarith [sq_nonneg (v.dot p)]
  have hsmall : v.N*p.N < 3*v.disc p :=
    lt_of_not_ge (fun h' => hns (halfLine (cone h) (cone hj)
      (by rw [Point.polarSwap]; exact ho) hn hd hb (hk.trans hf) h'))
  have ht : v.N ≤ 3*f.K := by nlinarith [show 1 ≤ p.N by omega]
  have hl : p.N ≤ 3000 := by nlinarith
  have hr : 4*v.disc p=f.K*(g.omegaPair j)^2 := producingDet h hj
  have hpos := Kpos (Hpos h (by omega))
  refine ⟨by omega,p,j,hj,ho,hl,?_,?_⟩
  · intro hz; rw [hz] at hr; nlinarith
  · have hm : (g.omegaPair j)^2 ≤ 4 := le_of_mul_le_mul_left (by linarith) hpos
    nlinarith [sq_abs (g.omegaPair j)]

end FourSquareRefinement.Spin
