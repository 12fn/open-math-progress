import Mathlib

/-! Image plane and the fixed Rogers–Er binary. -/
noncomputable section
namespace Plasma
open Set
abbrev Pt := ℝ × ℝ

def d (a : ℝ) (p : Pt) := (p.1 - a)^2 + p.2^2 + 1
def F (p : Pt) : Pt :=
  (p.1 + 39*(p.1-3)/d 3 p + 39*(p.1+3)/d (-3) p,
   p.2 + 39*p.2/d 3 p + 39*p.2/d (-3) p)

def J (p : Pt) : ℝ :=
  deriv (fun t => (F (t,p.2)).1) p.1 * deriv (fun t => (F (p.1,t)).2) p.2 -
  deriv (fun t => (F (p.1,t)).1) p.2 * deriv (fun t => (F (t,p.2)).2) p.1

def target : Pt := (2,323/20)
def imgs : Set Pt := {p | F p = target}
def crit : Set Pt := {p | J p = 0}
def loops := connectedComponentIn crit '' crit

def U (p : Pt) := p.1^2 + p.2^2 + 10
def D (p : Pt) := U p ^ 2 - 36*p.1^2
def L (u : ℝ) := u^2 - 36*u + 360
def K (u z : ℝ) :=
  z^3 + 5928*z^2 + (-11856*u^2+206856*u-2190240)*z + 24336*u^3

lemma umin (p : Pt) : 10 ≤ U p := by unfold U; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
lemma upos (p : Pt) : 0 < U p := by linarith [umin p]
lemma dp (a : ℝ) (p : Pt) : 0 < d a p := by unfold d; positivity
lemma dprod (p : Pt) : D p = d 3 p * d (-3) p := by unfold D U d; ring
lemma dpos (p : Pt) : 0 < D p := by rw [dprod]; exact mul_pos (dp _ _) (dp _ _)
lemma dlow (p : Pt) : D p - L (U p) = 36*p.2^2 := by unfold L D U; ring
lemma dhigh (p : Pt) : U p ^ 2 - D p = 36*p.1^2 := by unfold D; ring
lemma lpos (u : ℝ) : 0 < L u := by unfold L; nlinarith [sq_nonneg (u-18)]

lemma F_eq (p : Pt) : F p =
    (p.1*(D p+78*U p-1404)/D p, p.2*(D p+78*U p)/D p) := by
  have hp := (dp 3 p).ne'
  have hm := (dp (-3) p).ne'
  rw [dprod]
  apply Prod.ext <;> simp only [F] <;> field_simp <;> unfold d U <;> ring

def xx (a : ℝ) (p : Pt) := 39*(d a p - 2*(p.1-a)^2)/(d a p)^2
def yy (a : ℝ) (p : Pt) := 39*(d a p - 2*p.2^2)/(d a p)^2
def xy (a : ℝ) (p : Pt) := -78*(p.1-a)*p.2/(d a p)^2

lemma derivs (a x y : ℝ) :
    HasDerivAt (fun t => 39*(t-a)/d a (t,y)) (xx a (x,y)) x ∧
    HasDerivAt (fun t => 39*y/d a (t,y)) (xy a (x,y)) x ∧
    HasDerivAt (fun t => 39*(x-a)/d a (x,t)) (xy a (x,y)) y ∧
    HasDerivAt (fun t => 39*t/d a (x,t)) (yy a (x,y)) y := by
  have hx : HasDerivAt (fun t => d a (t,y)) (2*(x-a)) x := by
    unfold d
    simpa using ((((hasDerivAt_id' x).sub_const a).pow 2).add_const (y^2)).add_const 1
  have hy : HasDerivAt (fun t => d a (x,t)) (2*y) y := by
    unfold d
    simpa using ((((hasDerivAt_id' y).pow 2).const_add ((x-a)^2)).add_const 1)
  have hn := (dp a (x,y)).ne'
  refine ⟨?_,?_,?_,?_⟩
  · convert ((((hasDerivAt_id' x).sub_const a).const_mul (39:ℝ)).div hx hn) using 1 <;> try rfl
    unfold xx; ring
  · convert ((hasDerivAt_const x (39*y)).div hx hn) using 1 <;> try rfl
    unfold xy; ring
  · convert ((hasDerivAt_const y (39*(x-a))).div hy hn) using 1 <;> try rfl
    unfold xy; ring
  · convert (((hasDerivAt_id' y).const_mul (39:ℝ)).div hy hn) using 1 <;> try rfl
    unfold yy; ring

lemma J_part (x y : ℝ) :
    J (x,y) = (1+xx 3 (x,y)+xx (-3) (x,y))*(1+yy 3 (x,y)+yy (-3) (x,y))
                - (xy 3 (x,y)+xy (-3) (x,y))^2 := by
  obtain ⟨a,b,c,e⟩ := derivs 3 x y
  obtain ⟨f,g,h,i⟩ := derivs (-3) x y
  have h1 := (((hasDerivAt_id' x).add a).add f).deriv
  have h2 := (((hasDerivAt_id' y).add e).add i).deriv
  have h3 := ((c.const_add x).add h).deriv
  have h4 := ((b.const_add y).add g).deriv
  simp only [J,F,sub_neg_eq_add] at *
  rw [pow_two]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) h1 h2) (congrArg₂ (· * ·) h3 h4)

set_option maxHeartbeats 4000000 in
lemma J_eq (p : Pt) : J p * D p ^ 3 = K (U p) (D p) := by
  obtain ⟨x,y⟩ := p
  rw [J_part, dprod]
  have hp := (dp 3 (x,y)).ne'
  have hm := (dp (-3) (x,y)).ne'
  unfold xx yy xy
  field_simp
  unfold K U d
  ring

lemma critical (p : Pt) : p ∈ crit ↔ K (U p) (D p) = 0 := by
  change J p = 0 ↔ _
  rw [← J_eq, mul_eq_zero, or_iff_left (pow_ne_zero 3 (dpos p).ne')]

end Plasma
