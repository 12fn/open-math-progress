import Ray5
namespace FourSquareRefinement.SplitConic
open ModLift
variable {p : ℕ} [Fact p.Prime] {x y z w t : ℤ} {r s a h : ZMod p}

theorem ray_iff (hl : 8<p) (h₃ : p%4=3) :
    Good p ↔ ∃ (q : Ray p) (u : ZMod p), u≠0 ∧ q.reaches u := by
  constructor
  · intro hg
    obtain ⟨r,s,a,x,y,z,w,t,ha,d,hs⟩ := (oriented_iff h₃).mp hg
    obtain ⟨h,hy,ht⟩ := (root_iff h₃ d.circle ha _ _ _).mp d.root
    let q : Ray p := ⟨r,s,a,h,d.circle,ha⟩
    refine ⟨q,x,center_nonzero hl h₃ d hs ha,?_⟩
    change (y:ZMod p)=q.Y*x at hy
    change (t:ZMod p)^2=(q.T*x)^2 at ht
    have hz : (z:ZMod p)=q.Z*x := by rw [d.first,hy,Ray.Z]; dsimp [q]; ring
    have hw : (w:ZMod p)=q.W*x := by rw [d.second,hy,Ray.W]; dsimp [q]; ring
    have hn := hs.1
    have h₁ := sq_nonneg x
    have h₂ := sq_nonneg y
    have h₃' := sq_nonneg z
    have h₄ := sq_nonneg w
    unfold Ray.reaches Ray.test short
    rw [small_center hl (by omega : x^2<2*p) rfl,small_center hl (by omega) hy,
      small_center hl (by omega) hz,small_center hl (by omega) hw,square_center hl hs.2 ht]
    exact ⟨hs,d.sign,d.parity⟩
  rintro ⟨q,u,hu,he⟩
  exact q.witness h₃ hu he

end FourSquareRefinement.SplitConic
