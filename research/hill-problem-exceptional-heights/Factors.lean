import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HillHeight

-- The conjugate slots at the same slope give the same test.
theorem slope (a d m j r : ℝ) :
    let P := fun x => x^2 - (a+d)*x + (a*d-m*j)
    P (a+r*m) = m*(m*r^2+(a-d)*r-j) ∧ P (d-r*m) = P (a+r*m) := by
  dsimp
  constructor <;> ring

-- R and W are the even and odd coefficients in the quadratic algebra.
def realPart (c L T U V : ℝ) := (L^2+c*T^2)*U+2*L*T*V*c
def oddPart (c L T U V : ℝ) := (L^2+c*T^2)*V+2*L*T*U

theorem conjugate (z L T U V : ℝ) :
    (L+T*z)^2*(U+V*z) = realPart (z^2) L T U V + z*oddPart (z^2) L T U V ∧
    (L-T*z)^2*(U-V*z) = realPart (z^2) L T U V - z*oddPart (z^2) L T U V := by
  unfold realPart oddPart
  constructor <;> ring

def br (c dc x y dx dy : ℝ) := 2*c*(x*dy-dx*y)+dc*x*y
def realD (c dc L T U V l t u v : ℝ) :=
  (2*L*l+dc*T^2+c*2*T*t)*U+(L^2+c*T^2)*u+
    2*((l*T+L*t)*V*c+L*T*(v*c+V*dc))
def oddD (c dc L T U V l t u v : ℝ) :=
  (2*L*l+dc*T^2+c*2*T*t)*V+(L^2+c*T^2)*v+
    2*((l*T+L*t)*U+L*T*u)

-- This product identity does not require dividing by the discriminant.
theorem splitBracket (c dc L T U V l t u v : ℝ) :
    br c dc (realPart c L T U V) (oddPart c L T U V)
      (realD c dc L T U V l t u v) (oddD c dc L T U V l t u v) =
    (L^2-c*T^2)*(2*br c dc L T l t*(U^2-c*V^2)+(L^2-c*T^2)*br c dc U V u v) := by
  unfold br realPart oddPart realD oddD
  ring

-- C_s = R^2 - c W^2 when f=1, and B_s = 2 R.
theorem numerator (c dc R W r w : ℝ) :
    (8*R*r)*(R^2-c*W^2)-(2*R)^2*(2*R*r-dc*W^2-c*2*W*w)
      = 4*R*W*br c dc R W r w := by
  unfold br
  ring

-- Scaling both A terms by g cancels all derivatives of g.
theorem change (a b da db g dg : ℝ) :
    ((dg*a+g*da)*(g*b)-(g*a)*(dg*b+g*db))*(g*a+g*b)*(g*a-g*b)
       = g^4*((da*b-a*db)*(a+b)*(a-b)) := by ring

-- The cancellation in the reciprocal chart can be done before evaluation.
theorem tail (c b dc db η f : ℝ) :
    let L := dc-2*η*c
    let T := 2*(db-η*b)
    oddPart c L T (f^2-b^2-c) (2*b) =
      2*((L-b*T)*(b*dc-2*c*db)+L*T*f^2) := by
  dsimp [oddPart]
  ring

-- Derivatives of the two rotations are u and w. The common scale is g.
theorem speeds (u w du dw g dg : ℝ) :
    (dg*w^2+2*g*w*dw)*(g*u^2) - (g*w^2)*(dg*u^2+2*g*u*du)
       = 2*g^2*u*w*(u*dw-w*du) := by ring

#print axioms slope
#print axioms conjugate
#print axioms splitBracket
#print axioms numerator
#print axioms change
#print axioms tail
#print axioms speeds
end HillHeight
