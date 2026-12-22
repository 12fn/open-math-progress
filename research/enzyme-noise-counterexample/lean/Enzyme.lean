import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Enzyme
noncomputable section

structure Vec where
  A : ℝ
  B : ℝ
  U : ℝ
  V : ℝ
  W : ℝ

def M (x : ℝ) (f : Vec) : Vec :=
  ⟨(1+x)*f.A - f.B - x*f.U, (1+x)*f.B - f.A - x*f.V,
   f.U, 2*f.V - 2*f.W, 2*f.W⟩

def Moments (x : ℝ) (m s : Vec) : Prop :=
  M x m = ⟨1,1,1,1,1⟩ ∧ M x s = ⟨2*m.A,2*m.B,2*m.U,2*m.V,2*m.W⟩

def first (x : ℝ) : Vec := ⟨1+1/x,1+1/x,1,1,1/2⟩
def second (x : ℝ) : Vec :=
  ⟨2+2/x+2/x^2-1/(2*(x+2)), 3/2+2/x+2/x^2+1/(2*(x+2)),2,3/2,1/2⟩

theorem solution {x : ℝ} (hx : 0 < x) : Moments x (first x) (second x) := by
  have hp : 0 < x + 2 := by linarith
  unfold Moments M first second
  constructor <;> congr 1 <;> norm_num <;> field_simp <;> ring

theorem injective {x : ℝ} (hx : 0 < x) {f g : Vec} (h : M x f = M x g) : f = g := by
  rcases f with ⟨a,b,u,v,w⟩
  rcases g with ⟨a',b',u',v',w'⟩
  simp only [M, Vec.mk.injEq] at h
  obtain ⟨hA,hB,hu,hV,hW⟩ := h
  have hw : w = w' := by linarith
  have hv : v = v' := by linarith
  subst u'
  subst v'
  have h0 : x*(x+2) ≠ 0 := by positivity
  have ha : a = a' := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show x*(x+2)*(a-a') = 0 by
      linear_combination (1+x)*hA + hB)).resolve_left h0
  subst a'
  have hb : b = b' := by linarith
  rw [hb,hw]

theorem unique {x : ℝ} (hx : 0 < x) {m s : Vec} (h : Moments x m s) :
    m = first x ∧ s = second x := by
  have hm := injective hx (h.1.trans (solution hx).1.symm)
  subst m
  exact ⟨rfl, injective hx (h.2.trans (solution hx).2.symm)⟩

def randomness (m s : Vec) : ℝ := (s.A - m.A^2) / m.A^2

def Quadratic (f : ℝ → ℝ) : Prop :=
  ∃ c d e : ℝ, ∀ x : ℝ, 0 < x → f x = c + d*x + e*x^2

def curve (a b v w x : ℝ) : ℝ := 1 + x^2 * (v + a*(w-v)/(x+a+b))
-- Elimination with arbitrary positive switching and capture rates.
theorem eliminate {x a b u z c d : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (h₁ : (x+a)*u - a*z = c) (h₂ : (x+b)*z - b*u = d) :
    u = ((x+b)*c + a*d)/(x*(x+a+b)) := by
  apply (eq_div_iff (by positivity : x*(x+a+b) ≠ 0)).2
  linear_combination (x+b)*h₁ + a*h₂

-- The downstream networks enter only through their first two moments.
theorem family {x a b v w mA mB sA sB : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hA : (x+a)*mA - a*mB = 1+x) (hB : (x+b)*mB - b*mA = 1+x)
    (kA : (x+a)*sA - a*sB = 2*mA+x*(1+v))
    (kB : (x+b)*sB - b*sA = 2*mB+x*(1+w)) :
    mA = 1+1/x ∧ (1+x)^2 * ((sA - mA^2)/mA^2) = curve a b v w x := by
  have h₁ : mA = 1 + 1/x := by
    rw [eliminate hx ha hb hA hB]
    field_simp
    ring
  have h₂ : mB = 1 + 1/x := by
    rw [eliminate hx hb ha hB hA]
    field_simp
    ring
  refine ⟨h₁, ?_⟩
  rw [eliminate hx ha hb kA kB, h₁, h₂]
  unfold curve
  field_simp
  ring

#print axioms family

theorem scaled {x : ℝ} (hx : 0 < x) {m s : Vec} (h : Moments x m s) :
    (1+x)^2 * randomness m s = curve 1 1 1 (1/2) x := by
  obtain ⟨rfl,rfl⟩ := unique hx h
  unfold randomness first second curve
  dsimp
  have hp : 0 < x + 2 := by linarith
  have hq : 0 < x + 1 + 1 := by linarith
  field_simp
  ring

-- Multiply by the linear denominator and interpolate the cubic at 1,2,3,4.
theorem criterion (a b v w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Quadratic (curve a b v w) ↔ v = w := by
  constructor
  · rintro ⟨c,d,e,h⟩
    let P := fun x : ℝ => (1+x^2*v-(c+d*x+e*x^2))*(x+(a+b)) + x^2*a*(w-v)
    have hz (x : ℝ) (hx : 0 < x) : P x = 0 := by
      have h' := h x hx
      unfold curve at h'
      dsimp [P]
      rw [← h', ← add_assoc x a b]
      field_simp
      ring
    have hpoly (x : ℝ) :
        P x = 0 := by
      have h1 := hz 1 (by norm_num)
      have h2 := hz 2 (by norm_num)
      have h3 := hz 3 (by norm_num)
      have h4 := hz 4 (by norm_num)
      dsimp [P] at *
      linear_combination
        (-(x-2)*(x-3)*(x-4)/6)*h1 + ((x-1)*(x-3)*(x-4)/2)*h2
        + (-(x-1)*(x-2)*(x-4)/2)*h3 + ((x-1)*(x-2)*(x-3)/6)*h4
    have hroot := hpoly (-(a+b))
    dsimp [P] at hroot
    rw [neg_add_cancel, mul_zero, zero_add] at hroot
    have hp : (-(a+b))^2*a ≠ 0 := by
      rw [neg_sq]
      positivity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left hp)).symm
  · rintro rfl
    refine ⟨1,0,v,?_⟩
    intro x _
    simp [curve,mul_comm]

theorem counterexample :
    (∀ x : ℝ, 0 < x → ∃ m s, Moments x m s) ∧
    (∀ x : ℝ, 0 < x → ∀ m s, Moments x m s → m.A = 1 + 1/x) ∧
    ¬ ∃ c d e : ℝ, ∀ x : ℝ, 0 < x → ∀ m s, Moments x m s →
      (1+x)^2 * randomness m s = c + d*x + e*x^2 := by
  refine ⟨fun x hx => ⟨_,_,solution hx⟩, ?_, ?_⟩
  · intro x hx m s h
    rw [(unique hx h).1]
    rfl
  · rintro ⟨c,d,e,h⟩
    have hq : Quadratic (curve 1 1 1 (1/2)) := by
      refine ⟨c,d,e,fun x hx => ?_⟩
      rw [← scaled hx (solution hx)]
      exact h x hx _ _ (solution hx)
    have := (criterion 1 1 1 (1/2) (by norm_num) (by norm_num)).mp hq
    norm_num at this

#print axioms unique
#print axioms criterion
#print axioms counterexample
end
end Enzyme

namespace Enzyme.Parallel
noncomputable section

-- Only the two free rows remain after the exponential bound moments are inserted.
def Rows (x m n u t : ℝ) : Prop :=
  (1+3*x)*m - n = 2+3*x ∧ (1+x)*n - m = 2+2*x ∧
  (1+3*x)*u - t = 4*m+6*x ∧ (1+x)*t - u = 4*n+8*x

def mA (x : ℝ) := 1+1/x
def mB (x : ℝ) := 2+1/x
def uA (x : ℝ) := 2+2/x+2/x^2+(4*x+2)/(x*(3*x+4))
def uB (x : ℝ) := 8+5/x+2/x^2-(9*x+2)/(x*(3*x+4))

theorem rows {x : ℝ} (hx : 0 < x) : Rows x (mA x) (mB x) (uA x) (uB x) := by
  unfold Rows mA mB uA uB
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem unique {x m n u t : ℝ} (hx : 0 < x) (hs : Rows x m n u t) :
    m = mA x ∧ n = mB x ∧ u = uA x ∧ t = uB x := by
  have det : x*(3*x+4) ≠ 0 := by positivity
  have inj (i j k l : ℝ) (h : (1+3*x)*i - j = (1+3*x)*k - l)
      (g : (1+x)*j - i = (1+x)*l - k) : i = k ∧ j = l := by
    have hi : i = k := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show x*(3*x+4)*(i-k) = 0 by
        linear_combination (1+x)*h + g)).resolve_left det
    subst i
    exact ⟨rfl, by linarith⟩
  obtain ⟨a,b,c,d⟩ := hs
  obtain ⟨e,f,g,h⟩ := rows hx
  obtain ⟨hm,hn⟩ := inj _ _ _ _ (a.trans e.symm) (b.trans f.symm)
  subst m
  subst n
  exact ⟨rfl,rfl,inj _ _ _ _ (c.trans g.symm) (d.trans h.symm)⟩

theorem obstruction :
    ¬ Quadratic (fun x => (1+x)^2 * ((uA x - (mA x)^2)/(mA x)^2)) := by
  rintro ⟨c,d,e,h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  norm_num [uA,mA] at h1 h2 h3 h4
  linarith
#print axioms rows
#print axioms unique
#print axioms obstruction
end
end Enzyme.Parallel
