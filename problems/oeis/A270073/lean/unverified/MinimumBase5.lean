import StrictIff5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def form (a b c x y : ℤ) := a*x^2+2*b*x*y+c*y^2

def step (a b : ℤ) := (2*b+a)/(2*a)
def mid (a b : ℤ) := b-a*step a b
def last (a b c : ℤ) := c-2*b*step a b+a*(step a b)^2

def first (a b c : ℤ) : ℤ :=
  let s := last a b c
  if _h : 0<s ∧ s<a then first s (mid a b) a else a
termination_by a.toNat
decreasing_by omega

lemma middle (ha : 0<a) : -a≤2*mid a b ∧ 2*mid a b≤a := by
  have hp : 0<2*a := by omega
  have hh : (2*b+a)%(2*a)+2*a*step a b=2*b+a := Int.emod_add_mul_ediv _ _
  unfold mid
  constructor <;> linarith [Int.emod_nonneg (2*b+a) hp.ne',Int.emod_lt_of_pos (2*b+a) hp]

lemma stable (a b c : ℤ) : last a b c*a-mid a b^2=a*c-b^2 := by
  unfold last mid
  ring

lemma rotate (a b c x y : ℤ) :
    form (last a b c) (mid a b) a y (x+step a b*y)=form a b c x y := by
  unfold form last mid
  ring

end FourSquareRefinement.Minimum
