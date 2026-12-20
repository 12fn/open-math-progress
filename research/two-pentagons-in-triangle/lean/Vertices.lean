import Optimum

namespace Pent
open Sector Role Idx
noncomputable section
abbrev Pt := ℝ × ℝ × ℝ
def total (u : Pt) := u.1 + u.2.1 + u.2.2
def inside (u : Pt) := total u = 1 ∧ 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2

structure Piece where
  s : Sector
  z : ℝ
  x : ℝ
  offset : Pt

def full (q : ℝ) (s : Sector) (z : ℝ) (i : Idx) : Pt :=
  (mix z (ev q (start s i).1) (ev q (finish s i).1),
   mix z (ev q (start s i).2.1) (ev q (finish s i).2.1),
   mix z (ev q (start s i).2.2) (ev q (finish s i).2.2))

def vertex (q : ℝ) (p : Piece) (i : Idx) : Pt :=
  let v := full q p.s p.z i
  (p.offset.1+p.x*v.1,p.offset.2.1+p.x*v.2.1,p.offset.2.2+p.x*v.2.2)

def fits (q : ℝ) (p : Piece) := unit p.z ∧ 0 < p.x ∧ ∀ i, inside (vertex q p i)
def length (q : ℝ) (p : Piece) := ev q side * (p.x*d q p.z)
def level (a b c : ℝ) (u : Pt) := a*u.1+b*u.2.1+c*u.2.2
def sep (q : ℝ) (p r : Piece) (a b c : ℝ) :=
  ∀ i j, level a b c (vertex q p i) ≤ level a b c (vertex q r j)

/-- Arbitrary translations, independent orientations and scales, any nonconstant
affine separator. No order imposed on the pieces or the three walls. -/
def Packing (q v : ℝ) : Prop :=
  ∃ (p r : Piece) (a b c : ℝ), fits q p ∧ fits q r ∧ (a ≠ b ∨ b ≠ c) ∧
    sep q p r a b c ∧ v = length q p + length q r

variable {q : ℝ} {p r : Piece}

theorem full_sum (q : ℝ) (s : Sector) (z : ℝ) (i : Idx) :
    total (full q s z i) = 1 := by
  cases s <;> cases i <;>
    norm_num [total,full,mix,start,finish,row0,row1,row2,row3] <;> ring

theorem vertex_sum (q : ℝ) (p : Piece) (i : Idx) :
    total (vertex q p i) = total p.offset + p.x := by
  have h := full_sum q p.s p.z i
  unfold total at h
  simp only [total,vertex]
  linear_combination p.x*h

theorem touches (q : ℝ) (s : Sector) (z : ℝ) :
    (∃ i, (full q s z i).1 = 0) ∧ (∃ i, (full q s z i).2.1 = 0) ∧
    (∃ i, (full q s z i).2.2 = 0) := by
  cases s
  · exact ⟨⟨v2, by simp [full,mix,start,finish,row0,row1]⟩,
      ⟨v3, by simp [full,mix,start,finish,row0,row1]⟩,
      ⟨v0, by simp [full,mix,start,finish,row0,row1]⟩⟩
  · exact ⟨⟨v1, by simp [full,mix,start,finish,row1,row2]⟩,
      ⟨v3, by simp [full,mix,start,finish,row1,row2]⟩,
      ⟨v0, by simp [full,mix,start,finish,row1,row2]⟩⟩
  · exact ⟨⟨v1, by simp [full,mix,start,finish,row2,row3,row0]⟩,
      ⟨v3, by simp [full,mix,start,finish,row2,row3,row0]⟩,
      ⟨v4, by simp [full,mix,start,finish,row2,row3,row0]⟩⟩

theorem margins (hp : fits q p) :
    0 ≤ p.offset.1 ∧ 0 ≤ p.offset.2.1 ∧ 0 ≤ p.offset.2.2 ∧ p.x ≤ 1 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := touches q p.s p.z
  have hx := (hp.2.2 i).2.1
  have hy := (hp.2.2 j).2.2.1
  have hz := (hp.2.2 k).2.2.2
  simp [vertex,hi,hj,hk] at hx hy hz
  have ht := (hp.2.2 i).1
  rw [vertex_sum] at ht
  unfold total at ht
  exact ⟨hx,hy,hz,by linarith⟩

theorem endpoint_ok (h : Root q) (s : Sector) (i : Idx) :
    0 ≤ ev q (start s i).1 ∧ 0 ≤ ev q (start s i).2.1 ∧ 0 ≤ ev q (start s i).2.2 ∧
    0 ≤ ev q (finish s i).1 ∧ 0 ≤ ev q (finish s i).2.1 ∧ 0 ≤ ev q (finish s i).2.2 := by
  refine ⟨h.sound _ ?_,h.sound _ ?_,h.sound _ ?_,h.sound _ ?_,h.sound _ ?_,h.sound _ ?_⟩
  all_goals cases s <;> cases i <;> decide +kernel

theorem make_fits (h : Root q) (hz : unit p.z) (hx : 0 < p.x)
    (h0 : 0 ≤ p.offset.1) (h1 : 0 ≤ p.offset.2.1) (h2 : 0 ≤ p.offset.2.2)
    (ht : total p.offset + p.x = 1) : fits q p := by
  refine ⟨hz,hx,fun i => ⟨by rw [vertex_sum,ht],?_,?_,?_⟩⟩
  all_goals
    obtain ⟨a0,a1,a2,b0,b1,b2⟩ := endpoint_ok h p.s i
    have hu := sub_nonneg.mpr hz.2
    have hl := hz.1
    simp only [vertex,full,mix]
    positivity

def rotate : Sector → Sector | s0 => s1 | s1 => s2 | s2 => s0
def reindex (s : Sector) : Idx → Idx :=
  match s with
  | s2 => fun | v0 => v1 | v1 => v2 | v2 => v3 | v3 => v4 | v4 => v0
  | _ => fun | v0 => v2 | v1 => v3 | v2 => v4 | v3 => v0 | v4 => v1
def cycle (u : Pt) : Pt := (u.2.1,u.2.2,u.1)
def turn (p : Piece) : Piece := ⟨rotate p.s,p.z,p.x,cycle p.offset⟩

theorem turn_v (q : ℝ) (p : Piece) (i : Idx) :
    vertex q (turn p) i = cycle (vertex q p (reindex p.s i)) := by
  rcases p with ⟨s,z,x,o⟩
  cases s <;> cases i <;> rfl

theorem turn_fits (h : fits q p) : fits q (turn p) := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  rw [turn_v]
  obtain ⟨ht,hx,hy,hz⟩ := h.2.2 (reindex p.s i)
  exact ⟨by simp only [total,cycle] at *; linarith,hy,hz,hx⟩

theorem turn_sep {a b c : ℝ} (h : sep q p r a b c) : sep q (turn p) (turn r) b c a := by
  intro i j
  rw [turn_v,turn_v]
  have ht := h (reindex p.s i) (reindex r.s j)
  simp only [level,cycle] at *
  linarith

def mirror : Sector → Sector | s0 => s2 | s1 => s1 | s2 => s0
def rev : Idx → Idx | v0 => v1 | v1 => v0 | v2 => v4 | v3 => v3 | v4 => v2

theorem mirror_full (q : ℝ) (s : Sector) (z : ℝ) (i : Idx) :
    full q (mirror s) (1-z) i =
      let p := full q s z (rev i)
      (p.2.2,p.2.1,p.1) := by
  have m (u v : ℝ) : mix (1-z) u v = mix z v u := by unfold mix; ring
  simp only [full,m]
  cases s <;> cases i <;> rfl

theorem score_A (q : ℝ) (s : Sector) (z t : ℝ) (i : Idx) :
    score q A s z t i = (full q s z i).2.2 + t*(full q s z i).2.1 := by
  simp only [score,mix,proj,full]; ring
theorem score_B (q : ℝ) (s : Sector) (z t : ℝ) (i : Idx) :
    score q B s z t i = (full q s z i).1 + (1-t)*(full q s z i).2.1 := by
  simp only [score,mix,proj,full]; ring

end
end Pent
