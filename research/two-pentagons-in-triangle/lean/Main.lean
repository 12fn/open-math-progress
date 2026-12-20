import Sectors
namespace Pent
open Idx
noncomputable section
variable {q : ℝ}

theorem represent (h : Root q) {v : Five} (hv : regular v) :
    ∃ p, fits q p ∧ edgeLength v v0 = length q p ∧
      ∀ k, ∃ i, v i = vertex q p k := by
  obtain ⟨s,j,l,r⟩ := exists_sector q (ex v v0) (ey v v0)
  obtain ⟨x,z,hx,hz,ux,uy⟩ := cone (det_pos h s j) l r hv.2.1
  let u := full q s z j
  let p : Piece := ⟨s,z,x,((v v0).1-x*u.1,(v v0).2.1-x*u.2.1,(v v0).2.2-x*u.2.2)⟩
  have base : v v0 = vertex q p j := by simp [vertex,p,u]
  have ex0 : ex v v0 = ex (vertex q p) j := by rw [vx]; exact ux
  have ey0 : ey v v0 = ey (vertex q p) j := by rw [vy]; exact uy
  have sums (i : Idx) : total (vertex q p i) = 1 := by
    rw [vertex_sum,← vertex_sum q p j,← base]
    exact (hv.1 v0).1
  have hm := march hv.2.2 (h.turns p) (fun i => (hv.1 i).1) sums j base ex0 ey0
  have covers (k : Idx) : ∃ i, v i = vertex q p k := by
    obtain ⟨i,rfl⟩ := walk_onto j k
    exact ⟨i,hm i⟩
  refine ⟨p,⟨hz,hx,?_⟩,?_,covers⟩
  · intro k
    obtain ⟨i,hi⟩ := covers k
    rw [← hi]; exact hv.1 i
  · rw [← h.size p j hx]
    unfold edgeLength
    rw [ex0,ey0]

theorem equiv (h : Root q) (t : ℝ) : Possible t ↔ Packing q t := by
  constructor
  · rintro ⟨v,w,a,b,c,hv,hw,hne,hs,rfl⟩
    obtain ⟨p,hp,ep,cp⟩ := represent h hv
    obtain ⟨r,hr,er,cr⟩ := represent h hw
    refine ⟨p,r,a,b,c,hp,hr,hne,?_,by rw [ep,er]⟩
    intro i j
    obtain ⟨k,hk⟩ := cp i
    obtain ⟨l,hl⟩ := cr j
    rw [← hk,← hl]
    exact hs k l
  · rintro ⟨p,r,a,b,c,hp,hr,hne,hs,rfl⟩
    exact ⟨vertex q p,vertex q r,a,b,c,h.regular hp,h.regular hr,hne,hs,
      by rw [h.size _ _ hp.2.1,h.size _ _ hr.2.1]⟩

theorem sharp (q : ℝ) (h : Root q) : IsGreatest {v | Possible v} (target q) := by
  obtain ⟨ha,hb⟩ := packing_optimum q h
  exact ⟨(equiv h _).2 ha,fun v hv => hb ((equiv h _).1 hv)⟩

theorem solved : ∃ q : ℝ, Root q ∧ IsGreatest {v | Possible v} (target q) ∧
    50395116314516816939 / 10^20 < target q ∧ target q < 50395116314516816940 / 10^20 := by
  obtain ⟨q,h⟩ := exists_root
  exact ⟨q,h,sharp q h,decimal q h⟩

#print axioms sharp
#print axioms solved
end
end Pent
