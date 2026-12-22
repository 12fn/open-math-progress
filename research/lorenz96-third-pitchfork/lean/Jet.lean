import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer arithmetic for e^2=17 and z^2 = 85 - 20 e, z=5x. -/
namespace L96
structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def k (n : ℤ) : C := ⟨n,0,0,0⟩
def opAdd (u v : C) : C := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def opNeg (u : C) : C := ⟨-u.a,-u.b,-u.c,-u.d⟩
instance : Add C := ⟨opAdd⟩
instance : Neg C := ⟨opNeg⟩
instance : Sub C := ⟨fun u v => u + -v⟩
def opMul (u v : C) : C :=
  let p := u.c*v.c + 17*u.d*v.d
  let q := u.c*v.d + u.d*v.c
  ⟨u.a*v.a + 17*u.b*v.b + 85*p - 340*q,
   u.a*v.b + u.b*v.a + 85*q - 20*p,
   u.a*v.c + u.c*v.a + 17*(u.b*v.d + u.d*v.b),
   u.a*v.d + u.b*v.c + u.c*v.b + u.d*v.a⟩

instance : Mul C := ⟨opMul⟩
def ev (e z : ℝ) (u : C) : ℝ := u.a + u.b*e + (u.c+u.d*e)*z

variable {e z : ℝ}
theorem evK (n : ℤ) : ev e z (k n) = n := by simp [ev,k]
theorem evAdd (u v : C) : ev e z (u+v) = ev e z u + ev e z v := by
  change ev e z (opAdd u v) = _
  simp [ev,opAdd]
  ring
theorem evNeg (u : C) : ev e z (-u) = -ev e z u := by
  change ev e z (opNeg u) = _
  simp [ev,opNeg]
  ring
theorem evSub (u v : C) : ev e z (u-v) = ev e z u - ev e z v := by
  change ev e z (u + -v) = _
  rw [evAdd,evNeg,sub_eq_add_neg]
theorem evMul (he : e^2=17) (hz : z^2=85-20*e) (u v : C) :
    ev e z (u*v) = ev e z u * ev e z v := by
  change ev e z (opMul u v) = _
  simp [ev,opMul]
  ring_nf
  rw [hz, he]
  ring_nf
  rw [he]
  ring

structure V (A : Type) where
  a : A
  b : A
  c : A
  d : A
deriving DecidableEq

section
variable {A : Type}
def uniform (s : A) : V A := ⟨s,s,s,s⟩
def scale [Mul A] (s : A) (u : V A) : V A := ⟨s*u.a,s*u.b,s*u.c,s*u.d⟩
def diff [Sub A] (u v : V A) : V A := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩
variable [Add A] [Sub A] [Mul A]

def dot (u v : V A) : A := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d
-- Both arguments have the same parity s under the half turn.
def quad (s : A) (v : V A) : V A :=
  ⟨s*v.d*(v.b-s*v.c), v.a*(v.c-s*v.d), v.b*(v.d-v.a), v.c*(s*v.a-v.b)⟩
-- First argument even, second with parity s.
def cross (s : A) (u v : V A) : V A :=
  ⟨u.d*(v.b-s*v.c)+s*v.d*(u.b-u.c),
   u.a*(v.c-s*v.d)+v.a*(u.c-u.d),
   u.b*(v.d-v.a)+v.b*(u.d-u.a),
   u.c*(s*v.a-v.b)+v.c*(u.a-u.b)⟩
def jac (ten s : A) (u v : V A) := diff (cross s u v) (scale ten v)
-- Transpose of the odd block, scaled by 10.
def leftJ (ten : A) (u p : V A) : V A :=
  ⟨(u.c-u.d)*p.b-u.b*p.c-u.c*p.d-ten*p.a,
    u.d*p.a+(u.d-u.a)*p.c-u.c*p.d-ten*p.b,
    u.d*p.a+u.a*p.b+(u.a-u.b)*p.d-ten*p.c,
    (u.c-u.b)*p.a+u.a*p.b+u.b*p.c-ten*p.d⟩

def checks (f : ℤ → A) (U V₀ P R W : V A) : Prop :=
    diff (quad (f 1) U) (scale (f 10) U) = uniform (f 660) ∧
    jac (f 10) (f (-1)) U V₀ = uniform (f 0) ∧
    leftJ (f 10) U P = uniform (f 0) ∧
    V₀.a = f 167458 ∧ dot P V₀ = f (7420*167458) ∧
    jac (f 10) (f 1) U R = uniform (f (-31960)) ∧
    scale (dot V₀ V₀) (jac (f 10) (f 1) U W) =
      scale (f (-8245680)) (quad (f (-1)) V₀) ∧
    f 34874 * dot P (cross (f (-1)) R V₀) = f (13945*3196) * dot P V₀ ∧
    f 1285356 * dot P (cross (f (-1)) W V₀) = f (380903*824568) * dot P V₀
end

def U : V C := ⟨⟨-15,5,2,0⟩,⟨-15,-5,8,2⟩,⟨-15,5,-2,0⟩,⟨-15,-5,-8,-2⟩⟩
def V₀ : V C := ⟨k 167458, ⟨56325,49161,-36209,-5283⟩,
  ⟨-226404,24980,-79566,-12372⟩,⟨-214845,-22023,-124065,-29261⟩⟩
-- P actually stores 5 * 1484 times the normalized covector.
def P : V C := ⟨⟨1855,-825,-55,93⟩,⟨395,485,-781,-239⟩,
  ⟨-1335,205,465,121⟩,⟨475,-535,-347,-53⟩⟩
def R : V C := ⟨⟨850,-200,-91,10⟩,⟨850,200,-534,-131⟩,
  ⟨850,-200,91,-10⟩,⟨850,200,534,131⟩⟩
def W : V C := ⟨⟨57545,-4986,-375,2322⟩,⟨57545,4986,-40974,-9663⟩,
  ⟨57545,-4986,375,-2322⟩,⟨57545,4986,40974,9663⟩⟩

set_option maxHeartbeats 2000000 in
theorem certificate : checks k U V₀ P R W := by
  unfold checks
  decide +kernel

#print axioms certificate
def interpret (e z : ℝ) (v : V C) : V ℝ :=
  ⟨ev e z v.a, ev e z v.b, ev e z v.c, ev e z v.d⟩

set_option maxHeartbeats 1500000 in
theorem realJet (he : e^2 = 17) (hz : z^2 = 85 - 20*e) :
    checks (fun n => (n : ℝ)) (interpret e z U) (interpret e z V₀)
      (interpret e z P) (interpret e z R) (interpret e z W) := by
  have h := certificate
  unfold checks at h
  obtain ⟨a,b,c,d,g,i,j,l,m⟩ := h
  have a' := congrArg (interpret e z) a
  have b' := congrArg (interpret e z) b
  have c' := congrArg (interpret e z) c
  have d' := congrArg (ev e z) d
  have g' := congrArg (ev e z) g
  have i' := congrArg (interpret e z) i
  have j' := congrArg (interpret e z) j
  have l' := congrArg (ev e z) l
  have m' := congrArg (ev e z) m
  simp only [checks,interpret,jac,cross,quad,scale,diff,leftJ,dot,uniform,
    evAdd,evSub,evMul he hz,evK] at a' b' c' d' g' i' j' l' m' ⊢
  exact ⟨a',b',c',d',g',i',j',l',m'⟩
#print axioms realJet
end L96
