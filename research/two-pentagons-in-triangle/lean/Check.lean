import Model
namespace Pent
open Role
structure Row where
  l : ℤ
  u : ℤ
  i : Idx
  j : Idx
  m : ℤ

def cap (n : ℤ) : P :=
  if n = 4 then times 5000 X else if n = 5 then num 9796 else
  if n = 2 ∨ n = 6 then num 9837 else if n = 7 then num 9905 else num 10000

def high (n : ℤ) : P := times 64 (cap n * cap n - num 100000000)
    + times (100000000*n*(8-n)) (num 4-X*X)
def slope (r : Row) : P :=
  times (100000000*(r.u-r.l)*(r.u-r.l)) (num 4-X*X)
    - times 64 ((cap r.u-cap r.l)*(cap r.u-cap r.l))

def lev (p : Role) (t : P) (v : V) :=
  match p with
  | A => v.2.2 + t*v.2.1
  | B => v.1 + (num 1-t)*v.2.1

def pt (p : Role) (s : Sector) (n : ℤ) (t : P) (i : Idx) :=
  times (8-n) (lev p t (start s i)) + times n (lev p t (finish s i))

def corner (p : Role) (s : Sector) (r : Row) (n : ℤ) (t R : P) :=
  times 1250 (times r.m (pt p s n t r.i) + times (100-r.m) (pt p s n t r.j)) -
    match p with
    | A => num 1000000 + (cap n-times 1000 tenK)*R
    | B => cap n*R

def test (p : Role) (s : Sector) (e : Zone) (r : Row) : Bool :=
  decide (0 ≤ r.m ∧ r.m ≤ 100) && ok (cap r.l) && ok (cap r.u) &&
  ok (high r.l) && ok (high r.u) && ok (slope r) &&
  ok (corner p s r r.l (left e) (floorL e)) && ok (corner p s r r.l (right e) (floorR e)) &&
  ok (corner p s r r.u (left e) (floorL e)) && ok (corner p s r r.u (right e) (floorR e))

noncomputable section
def Z (n : ℤ) : ℝ := n/8
def H (q : ℝ) (n : ℤ) := ev q (cap n)/10000
def avg (q : ℝ) (p : Role) (s : Sector) (r : Row) (z t : ℝ) :=
  mix (r.m / 100) (score q p s z t r.j) (score q p s z t r.i)

variable {q : ℝ}
@[simp] theorem ev_X : ev q X = q := by simp [ev,X]
theorem Root.high_ok (h : Root q) (n : ℤ) (hn : ok (high n) = true) :
    sq q (Z n) ≤ H q n ^ 2 := by
  have t := h.sound _ hn
  norm_num [high,h.ev_mul] at t
  unfold sq Z H
  linarith only [t]

theorem Root.slope_ok (h : Root q) (r : Row) (hr : ok (slope r) = true) :
    (H q r.u-H q r.l)^2 ≤ (4-q^2)*(Z r.u-Z r.l)^2 := by
  have t := h.sound _ hr
  norm_num [slope,h.ev_mul] at t
  unfold Z H
  linarith only [t]

theorem Root.lev_ok (h : Root q) (p : Role) (t : P) (v : V) :
    ev q (lev p t v) = proj q p (ev q t) v := by
  cases p <;> simp [lev,h.ev_mul,proj]
theorem Root.pt_ok (h : Root q) (p : Role) (s : Sector) (n : ℤ) (t : P) (i : Idx) :
    ev q (pt p s n t i) = 8 * score q p s (Z n) (ev q t) i := by
  simp [pt,score,h.lev_ok,mix,Z]
  ring

theorem Root.corner_ok (h : Root q) (p : Role) (s : Sector) (r : Row)
    (n : ℤ) (t R : P) (hc : ok (corner p s r n t R) = true) :
    bound p (K q) (H q n) (ev q R / 100) ≤ avg q p s r (Z n) (ev q t) := by
  have aux := h.sound _ hc
  cases p <;> norm_num [corner,h.pt_ok,h.ev_mul] at aux <;>
    simp only [bound,K,H,avg,mix] <;> linarith only [aux]

end
end Pent
