import Equiv

namespace Pent
open Idx Sector

def nxt : Idx → Idx | v0 => v1 | v1 => v2 | v2 => v3 | v3 => v4 | v4 => v0
def dx (v : Idx → V) (i : Idx) := (v (nxt i)).1 - (v i).1
def dy (v : Idx → V) (i : Idx) := (v (nxt i)).2.1 - (v i).2.1
def cp : P := ⟨-3,-9,0,3⟩
def sp : P := ⟨1,5,0,-1⟩

noncomputable section
abbrev Five := Idx → Pt
def ex (v : Five) (i : Idx) := (v (nxt i)).1 - (v i).1
def ey (v : Five) (i : Idx) := (v (nxt i)).2.1 - (v i).2.1
def normSq (x y : ℝ) := x*x+x*y+y*y
def edgeLength (v : Five) (i : Idx) := Real.sqrt (normSq (ex v i) (ey v i))
def C6 : ℝ := 3*(Real.sqrt 5-1)/2
def S6 : ℝ := Real.sqrt ((36-C6^2)/3)
def step (x y u v : ℝ) :=
  6*u = C6*x-S6*(x+2*y) ∧ 6*v = C6*y+S6*(2*x+y)
def turns (v : Five) :=
  ∀ i, step (ex v i) (ey v i) (ex v (nxt i)) (ey v (nxt i))
def regular (v : Five) :=
  (∀ i, inside (v i)) ∧ 0 < edgeLength v v0 ∧ turns v

/-- Both pentagons specified by their five barycentric vertices in cyclic order. -/
def Possible (value : ℝ) :=
  ∃ (p r : Five) (a b c : ℝ), regular p ∧ regular r ∧ (a ≠ b ∨ b ≠ c) ∧
    (∀ i j, level a b c (p i) ≤ level a b c (r j)) ∧
    value = edgeLength p v0 + edgeLength r v0

variable {q : ℝ}
theorem Root.coefs (h : Root q) : ev q cp = C6 ∧ ev q sp = S6 := by
  have c0 := h.sound cp (by decide +kernel)
  have s0 := h.sound sp (by decide +kernel)
  have hc : (times 2 cp + num 3)*(times 2 cp + num 3) = num 45 := rfl
  have hs : cp*cp+times 3 (sp*sp) = num 36 := rfl
  have hc' := congrArg (ev q) hc
  have hs' := congrArg (ev q) hs
  norm_num [h.ev_mul] at hc' hs'
  have e : ev q cp = C6 := by
    unfold C6
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg (5:ℝ)]
  refine ⟨e,?_⟩
  unfold S6
  rw [← e,show (36-ev q cp^2)/3 = (ev q sp)^2 by linarith,Real.sqrt_sq s0]

theorem Root.raw_step (h : Root q) (s : Sector) (i : Idx) (v : Idx → V)
    (hv : v = start s ∨ v = finish s) :
    step (ev q (dx v i)) (ev q (dy v i)) (ev q (dx v (nxt i))) (ev q (dy v (nxt i))) := by
  have hu : times 6 (dx v (nxt i)) = cp*dx v i - sp*(dx v i + times 2 (dy v i)) := by
    rcases hv with rfl|rfl <;> cases s <;> cases i <;> rfl
  have hw : times 6 (dy v (nxt i)) = cp*dy v i + sp*(times 2 (dx v i) + dy v i) := by
    rcases hv with rfl|rfl <;> cases s <;> cases i <;> rfl
  have u := congrArg (ev q) hu
  have w := congrArg (ev q) hw
  norm_num [h.ev_mul,h.coefs.1,h.coefs.2] at u w
  exact ⟨u,w⟩

theorem vx (q : ℝ) (p : Piece) (i : Idx) :
    ex (vertex q p) i = p.x * mix p.z (ev q (dx (start p.s) i)) (ev q (dx (finish p.s) i)) := by
  simp only [ex,vertex,full,mix,dx,ev_sub]; ring
theorem vy (q : ℝ) (p : Piece) (i : Idx) :
    ey (vertex q p) i = p.x * mix p.z (ev q (dy (start p.s) i)) (ev q (dy (finish p.s) i)) := by
  simp only [ey,vertex,full,mix,dy,ev_sub]; ring

theorem Root.turns (h : Root q) (p : Piece) : Pent.turns (vertex q p) := by
  intro i
  obtain ⟨h1,h2⟩ := h.raw_step p.s i _ (Or.inl rfl)
  obtain ⟨h3,h4⟩ := h.raw_step p.s i _ (Or.inr rfl)
  simp only [step,vx,vy,mix]
  constructor
  · linear_combination p.x*(1-p.z)*h1 + p.x*p.z*h3
  · linear_combination p.x*(1-p.z)*h2 + p.x*p.z*h4

def N (v : Idx → V) (i : Idx) :=
  dx v i * dx v i + dx v i * dy v i + dy v i * dy v i

theorem Root.raw_size (h : Root q) (s : Sector) (i : Idx) (v : Idx → V)
    (hv : v = start s ∨ v = finish s) :
    normSq (ev q (dx v i)) (ev q (dy v i)) = ev q side ^ 2 := by
  have e : N v i = side*side := by
    rcases hv with rfl|rfl <;> cases s <;> cases i <;> rfl
  simpa only [N,h.ev_mul,ev_add,normSq,pow_two] using congrArg (ev q) e

theorem Root.crossTerm (h : Root q) (s : Sector) (i : Idx) :
    let x := ev q (dx (start s) i)
    let y := ev q (dy (start s) i)
    let u := ev q (dx (finish s) i)
    let v := ev q (dy (finish s) i)
    2*(x*u+y*v)+x*v+y*u = (ev q side)^2*(q^2-2) := by
  have he :
      times 2 (dx (start s) i * dx (finish s) i + dy (start s) i * dy (finish s) i)
      + dx (start s) i * dy (finish s) i + dy (start s) i * dx (finish s) i =
        side*side*(X*X-num 2) := by cases s <;> cases i <;> rfl
  have hh := congrArg (ev q) he
  norm_num [h.ev_mul] at hh
  simpa only [pow_two] using hh

theorem Root.size (h : Root q) (p : Piece) (i : Idx) (hp : 0 < p.x) :
    edgeLength (vertex q p) i = length q p := by
  have a := h.raw_size p.s i _ (Or.inl rfl)
  have b := h.raw_size p.s i _ (Or.inr rfl)
  have c := h.crossTerm p.s i
  dsimp only at c
  have hd : d q p.z ^ 2 = sq q p.z := Real.sq_sqrt (h.sqpos _).le
  have hlen : 0 < length q p := mul_pos h.params.2.2.2.1 (mul_pos hp (h.dpos _))
  have eq : normSq (ex (vertex q p) i) (ey (vertex q p) i) = length q p ^ 2 := by
    rw [vx,vy,length,mul_pow,mul_pow,hd]
    unfold normSq at a b ⊢
    unfold mix sq
    linear_combination p.x^2*(1-p.z)^2*a + p.x^2*p.z^2*b + p.x^2*p.z*(1-p.z)*c
  unfold edgeLength
  rw [eq, Real.sqrt_sq hlen.le]

theorem Root.regular (h : Root q) {p : Piece} (hp : fits q p) : Pent.regular (vertex q p) := by
  refine ⟨hp.2.2,?_,h.turns _⟩
  rw [h.size _ _ hp.2.1]
  exact mul_pos h.params.2.2.2.1 (mul_pos hp.2.1 (h.dpos _))

end
end Pent
