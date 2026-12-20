import Edges
namespace Pent
open Sector Idx
noncomputable section
variable {q x y : ℝ}

def det (x y u v : ℝ) := x*v-y*u
def D (q : ℝ) (p : Idx → V) (i : Idx) (x y : ℝ) :=
  det (ev q (dx p i)) (ev q (dy p i)) x y

theorem det_pos (h : Root q) (s : Sector) (i : Idx) :
    D q (start s) i (ev q (dx (finish s) i)) (ev q (dy (finish s) i)) > 0 := by
  have ht := h.sound (times 100 (dx (start s) i * dy (finish s) i -
      dy (start s) i * dx (finish s) i) - num 1) (by cases s <;> cases i <;> decide +kernel)
  norm_num [h.ev_mul] at ht
  unfold D det; linarith

theorem sum_D (q x y : ℝ) :
    let f := fun i => D q row0 i x y
    f v0 + f v1 + f v2 + f v3 + f v4 = 0 := by
  simp only [D,dx,dy,det,ev_sub,nxt]; ring

theorem exists_sector (q x y : ℝ) :
    ∃ (s : Sector) (i : Idx), 0 ≤ D q (start s) i x y ∧ D q (finish s) i x y ≤ 0 := by
  by_contra! no
  let f := fun i => D q row0 i x y
  have h : ∀ i, 0 ≤ f i → 0 < f (nxt i) := by
    intro i hi
    have g1 := no s0 i hi
    have g2 := no s1 i g1.le
    have g3 := no s2 i g2.le
    cases i <;> exact g3
  have sum : f v0+f v1+f v2+f v3+f v4 = 0 := sum_D q x y
  have has : ∃ i, 0 ≤ f i := by
    by_contra! hn
    linarith [hn v0,hn v1,hn v2,hn v3,hn v4]
  obtain ⟨i,hi⟩ := has
  have p1 := h _ hi
  have p2 := h _ p1.le
  have p3 := h _ p2.le
  have p4 := h _ p3.le
  have p5 := h _ p4.le
  cases i <;> simp only [nxt] at p1 p2 p3 p4 p5 <;> linarith

theorem cone {a b c d : ℝ} (hpos : 0 < det a b c d)
    (l : 0 ≤ det a b x y) (r : det c d x y ≤ 0)
    (nz : 0 < Real.sqrt (normSq x y)) :
    ∃ w z : ℝ, 0 < w ∧ unit z ∧ x = w*mix z a c ∧ y = w*mix z b d := by
  let A := -(det c d x y)/det a b c d
  let B := det a b x y/det a b c d
  have ha : 0 ≤ A := div_nonneg (neg_nonneg.mpr r) hpos.le
  have hb : 0 ≤ B := div_nonneg l hpos.le
  have eqx : x = A*a+B*c := by unfold A B; field_simp; unfold det; ring
  have eqy : y = A*b+B*d := by unfold A B; field_simp; unfold det; ring
  have hp : 0 < A+B := by
    by_contra! hn
    have a0 : A = 0 := by linarith
    have b0 : B = 0 := by linarith
    simp [a0,b0] at eqx eqy
    simp [eqx,eqy,normSq] at nz
  refine ⟨A+B,B/(A+B),hp,⟨div_nonneg hb hp.le,(div_le_one hp).mpr (by linarith)⟩,?_,?_⟩
  · refine eqx.trans ?_
    unfold mix
    field_simp; ring
  · refine eqy.trans ?_
    unfold mix
    field_simp; ring

def walk (j : Idx) : Idx → Idx
  | v0 => j
  | v1 => nxt j
  | v2 => nxt (nxt j)
  | v3 => nxt (nxt (nxt j))
  | v4 => nxt (nxt (nxt (nxt j)))

theorem walk_onto (j : Idx) : Function.Surjective (walk j) := by
  intro i
  cases j <;> cases i <;> first | exact ⟨v0,rfl⟩ | exact ⟨v1,rfl⟩ | exact ⟨v2,rfl⟩ | exact ⟨v3,rfl⟩ | exact ⟨v4,rfl⟩

theorem march {p r : Five} (hp : turns p) (hr : turns r)
    (sp : ∀ i, total (p i) = 1) (sr : ∀ i, total (r i) = 1) (j : Idx)
    (base : p v0 = r j) (hx : ex p v0 = ex r j) (hy : ey p v0 = ey r j) :
    ∀ i, p i = r (walk j i) := by
  let C := fun i k => p i = r k ∧ ex p i = ex r k ∧ ey p i = ey r k
  have next (i k : Idx) (h : C i k) : C (nxt i) (nxt k) := by
    obtain ⟨b,u,v⟩ := h
    obtain ⟨p1,p2⟩ := hp i
    obtain ⟨r1,r2⟩ := hr k
    rw [u,v] at p1 p2
    refine ⟨?_,by linarith only [p1,r1],by linarith only [p2,r2]⟩
    unfold ex at u
    unfold ey at v
    rw [b] at u v
    have t1 := sp (nxt i)
    have t2 := sr (nxt k)
    unfold total at t1 t2
    exact Prod.ext (by linarith only [u]) (Prod.ext (by linarith only [v])
      (by linarith only [u,v,t1,t2]))
  have e1 := next v0 j ⟨base,hx,hy⟩
  have e2 := next _ _ e1
  have e3 := next _ _ e2
  have e4 := next _ _ e3
  intro i
  cases i
  · exact base
  · exact e1.1
  · exact e2.1
  · exact e3.1
  · exact e4.1

end
end Pent
