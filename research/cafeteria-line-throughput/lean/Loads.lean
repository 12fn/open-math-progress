import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

noncomputable section
namespace Loads
structure Load where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  total : p + q + r = 1

structure Law where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Stationary (x : Load) (v : Law) : Prop :=
  0 ≤ v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c ∧ 0 ≤ v.d ∧
  v.a + v.b + v.c + v.d = 1 ∧
  (v.a + v.b + v.c) * x.p = v.a ∧
  (v.a + v.b + v.c) * x.q + v.d * (x.p + x.q) = v.b ∧
  (v.a + v.b) * x.r = v.c ∧ (v.c + v.d) * x.r = v.d

def delay (x : Load) (v : Law) :=
  v.a + v.b * (x.q + x.r) + (v.c + v.d) * x.r

def rate (x : Load) :=
  (1 - (x.p*x.q + x.p*x.r + x.q*x.r + x.p^2*x.r^2))⁻¹

theorem formula (x : Load) (v : Law) (h : Stationary x v) :
    (delay x v)⁻¹ = rate x := by
  obtain ⟨_, _, _, _, ht, ha, _, hc, hd⟩ := h
  have hcd : v.c + v.d = x.r := by
    calc
      _ = (v.a + v.b + v.c + v.d) * x.r := by linarith
      _ = _ := by rw [ht, one_mul]
  rw [hcd] at hd
  have hA : v.a = (1 - x.r^2) * x.p := by
    rw [← ha]
    congr 1
    linarith
  have hB : v.b = 1 - x.r - v.a := by linarith
  unfold delay rate
  rw [hcd, hB, hA, show x.q = 1 - x.p - x.r by linarith [x.total]]
  ring_nf

def L : Load := ⟨1/15,1/15,13/15,by norm_num,by norm_num,by norm_num,by norm_num⟩
def B : Load := ⟨2/15,1/15,12/15,by norm_num,by norm_num,by norm_num,by norm_num⟩
def R : Load := ⟨3/15,1/15,11/15,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem witnesses :
    Stationary L ⟨56/3375,394/3375,390/3375,2535/3375⟩ ∧
    Stationary B ⟨6/125,19/125,20/125,80/125⟩ ∧
    Stationary R ⟨104/1125,196/1125,220/1125,605/1125⟩ := by
  norm_num [Stationary,L,B,R]

def Mid (x y z : Load) : Prop :=
  x.p + z.p = 2*y.p ∧ x.q + z.q = 2*y.q ∧ x.r + z.r = 2*y.r

theorem gap : Mid L B R ∧ rate L + rate R - 2 * rate B = 8180000/32810740157 := by
  norm_num [Mid,rate,L,B,R]

theorem failure : ¬ (∀ x y z : Load, Mid x y z → rate x + rate z ≤ 2 * rate y) := by
  intro h
  linarith [gap.2, h L B R gap.1]
#print axioms formula
#print axioms witnesses
#print axioms gap
#print axioms failure
-- Auxiliary exact algebra for the one-dimensional curvature calculation.
def denom (a z : ℝ) := 1 - a + a^2 - z - z^2
def signPoly (a z : ℝ) :=
  (1+2*z)^2*(a^2-4*z) + denom a z*(a^2-1-6*z)

theorem curvature_id (p r : ℝ) :
    (1+2*(p*r))^2*(r-p)^2 + denom (p+r) (p*r)*((r-p)^2-1-2*(p*r))
      = signPoly (p+r) (p*r) := by
  unfold signPoly
  ring

theorem derivative_id (a z : ℝ) :
    4*(1+2*z)*(a^2-4*z) - 4*(1+2*z)^2
      - (1+2*z)*(a^2-1-6*z) - 6*denom a z
      = (1+2*z)*(3*a^2-3-18*z)-6*denom a z := by ring

#print axioms curvature_id
#print axioms derivative_id
-- A normalized row of departure times is (0,u,u+v).
-- Requests k use the paper's one-based convention here.
def step (u v k : ℕ) : ℕ × ℕ × ℕ :=
  let d₁ := max u (if k = 1 then 1 else 0)
  let d₂ := max (u+v) (d₁ + if k = 2 then 1 else 0)
  let d₃ := d₂ + if k = 3 then 1 else 0
  (d₂-d₁, d₃-d₂, d₃-(u+v))

def outcomes (u v : ℕ) := (step u v 1, step u v 2, step u v 3)

theorem table :
    outcomes 0 0 = ((0,0,1),(1,0,1),(0,1,1)) ∧
    outcomes 1 0 = ((0,0,0),(1,0,1),(0,1,1)) ∧
    outcomes 0 1 = ((0,0,0),(1,0,0),(1,1,1)) ∧
    outcomes 1 1 = ((1,0,0),(1,0,0),(1,1,1)) := by
  decide +kernel

def equilibrium (x : Load) : Law :=
  ⟨(1-x.r^2)*x.p, 1-x.r-(1-x.r^2)*x.p, (1-x.r)*x.r, x.r^2⟩

theorem existsUnique (x : Load) : ∃! v, Stationary x v := by
  refine ⟨equilibrium x, ?_, ?_⟩
  · have hp := x.hp
    have hq := x.hq
    have hr := x.hr
    have ht := x.total
    have h : 0 ≤ 1-x.r := by linarith
    have b : 0 ≤ 1-x.p*(1+x.r) := by
      nlinarith [mul_nonneg (show 0 ≤ 1-x.r-x.p by linarith) (show 0 ≤ 1+x.r by linarith),
        sq_nonneg x.r]
    have a : 0 ≤ 1-x.r^2 := by nlinarith
    simp only [Stationary, equilibrium]
    refine ⟨mul_nonneg a hp.le, ?_, mul_nonneg h hr.le, sq_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg h b]
    all_goals try rw [show x.q = 1-x.r-x.p by linarith]
    all_goals ring
  · rintro ⟨a,b,c,d⟩ hv
    simp only [Stationary] at hv
    obtain ⟨_,_,_,_,ht,ha,_,hc,hd⟩ := hv
    have h : c+d=x.r := by
      calc
        _ = (a+b+c+d)*x.r := by linarith
        _ = _ := by rw [ht,one_mul]
    rw [h] at hd
    have he : a = (1-x.r^2)*x.p := by
      rw [← ha]
      congr 1
      linarith
    unfold equilibrium
    congr 1 <;> linarith
#print axioms table
#print axioms existsUnique
end Loads
