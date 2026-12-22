import Code
namespace DCW

def plus (g x r : ℕ) := if x+r < g then x+r else x+r-g
def diff (g x y : ℕ) := if x ≤ y then y-x else g+y-x

def rot (g n r x : ℕ) :=
  if x < g*n then plus g (x%g) r + g*(x/g) else x

variable {g n r u x y z : ℕ}
theorem layer (hg : 0 < g) (hr : r < g) (hx : x < g*n) :
    rot g n r x < g*n ∧ rot g n r x / g = x/g ∧
    rot g n r x % g = plus g (x%g) r := by
  have hl : plus g (x%g) r < g := by
    have := Nat.mod_lt x hg
    unfold plus
    split <;> omega
  rw [rot, if_pos hx]
  have hq : (plus g (x%g) r + g*(x/g))/g = x/g := by
    rw [Nat.add_mul_div_left _ _ hg,Nat.div_eq_of_lt hl,zero_add]
  refine ⟨?_,hq,?_⟩
  · rw [Nat.mul_comm g n, ← Nat.div_lt_iff_lt_mul hg, hq, Nat.div_lt_iff_lt_mul hg, Nat.mul_comm]
    exact hx
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

theorem moves (hg : 0 < g) (hr : r < g) :
    rot g n r x < g*n ↔ x < g*n := by
  by_cases h : x < g*n
  · exact iff_of_true (layer hg hr h).1 h
  · rw [rot,if_neg h]

theorem bounded (hg : 0 < g) (hr : r < g) (h : x < g*n+z) :
    rot g n r x < g*n+z := by
  by_cases hx : x < g*n
  · have := (layer hg hr hx).1
    omega
  · rwa [rot,if_neg hx]

theorem rot_inj (hg : 0 < g) (hr : r < g) (h : rot g n r x = rot g n r y) :
    x = y := by
  have iff : x < g*n ↔ y < g*n := by rw [← moves hg hr,h,moves hg hr]
  by_cases hx : x < g*n
  · obtain ⟨_,a,b⟩ := layer hg hr hx
    obtain ⟨_,c,d⟩ := layer hg hr (iff.mp hx)
    rw [h,c] at a
    rw [h,d] at b
    have hy := Nat.mod_lt y hg
    have hx' := Nat.mod_lt x hg
    have he := Nat.mod_add_div y g
    rw [a] at he
    have := Nat.mod_add_div x g
    unfold plus at b
    split_ifs at b <;> omega
  · rwa [rot,if_neg hx,rot,if_neg (mt iff.mpr hx)] at h

theorem free (hg : 0 < g) (hr : r < g) (hu : u < g) (hx : x < g*n)
    (h : rot g n r x = rot g n u x) : r = u := by
  have a := (layer hg hr hx).2.2
  rw [h,(layer hg hu hx).2.2] at a
  have := Nat.mod_lt x hg
  unfold plus at a
  split_ifs at a <;> omega

theorem diff_plus (hx : x < g) (hy : y < g) (hr : r < g) :
    diff g (plus g x r) (plus g y r) = diff g x y := by
  unfold plus diff
  split_ifs <;> omega

structure P where
  g : ℕ
  p : ℕ
  q : ℕ
  w : ℕ
  t : ℕ

namespace P
variable (c : P)
def v := c.g*c.p+c.w
def s := c.g*c.q+c.t
def nx (k : ℕ) := if k = 1 then c.q else c.p
def ny (k : ℕ) := if k = 0 then c.p else c.q
def fx (k : ℕ) := if k = 1 then c.t else c.w
def fy (k : ℕ) := if k = 0 then c.w else c.t

def shift (r : ℕ) (e : E) : E :=
  ⟨e.tag,rot c.g (c.nx e.tag) r e.x,rot c.g (c.ny e.tag) r e.y⟩

def rwrd (r : ℕ) (a : W) : W :=
  ⟨rot c.g c.p r a.a,rot c.g c.p r a.b,rot c.g c.q r a.i,rot c.g c.q r a.j⟩

theorem shifted (r : ℕ) (a : W) : edges (c.rwrd r a) = (edges a).map (c.shift r) := by rfl

def moving (e : E) : Prop := e.x < c.g*c.nx e.tag ∨ e.y < c.g*c.ny e.tag

def width (k : ℕ) := c.nx k * (c.g*c.ny k + c.fy k) + c.ny k*c.fx k

def key (e : E) :=
  let k := e.tag
  let off := if k = 0 then 0 else if k = 1 then c.width 0 else c.width 0+c.width 1
  let X := c.g*c.nx k
  let Y := c.g*c.ny k
  let D := Y+c.fy k
  off + (if e.x < X then
    e.x/c.g*D + (if e.y < Y then e.y/c.g*c.g + diff c.g (e.x%c.g) (e.y%c.g) else e.y)
    else c.nx k*D + e.y/c.g*c.fx k + (e.x-X))

theorem invariant (hg : 0 < c.g) (hr : r < c.g) (e : E) :
    c.key (c.shift r e) = c.key e := by
  simp only [key,shift,moves hg hr]
  by_cases hx : e.x < c.g*c.nx e.tag
  · rw [if_pos hx, if_pos hx,(layer hg hr hx).2.1]
    by_cases hy : e.y < c.g*c.ny e.tag
    · rw [if_pos hy, if_pos hy,(layer hg hr hy).2.1,(layer hg hr hx).2.2,
        (layer hg hr hy).2.2,diff_plus (Nat.mod_lt _ hg) (Nat.mod_lt _ hg) hr]; rfl
    · rw [if_neg hy,if_neg hy,rot,if_neg hy]; rfl
  · rw [if_neg hx,if_neg hx]
    have he : rot c.g (c.nx e.tag) r e.x = e.x := by rw [rot,if_neg hx]
    rw [he]
    by_cases hy : e.y < c.g*c.ny e.tag
    · rw [(layer hg hr hy).2.1]; rfl
    · rw [rot,if_neg hy]; rfl
end P
end DCW
