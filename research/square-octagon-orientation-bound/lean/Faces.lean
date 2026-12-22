import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Oct
inductive Port | N | W | S | E
open Port
abbrev V := ℕ × ℕ × Port
abbrev Field := V → V → ℤ

def inside (m n : ℕ) (v : V) := v.1 < m ∧ v.2.1 < n

-- Each undirected edge occurs once, in its reference direction.
inductive Edge (m n : ℕ) : V → V → Prop
| a {x y} : x < m → y < n → Edge m n (x,y,N) (x,y,W)
| b {x y} : x < m → y < n → Edge m n (x,y,W) (x,y,S)
| c {x y} : x < m → y < n → Edge m n (x,y,S) (x,y,E)
| d {x y} : x < m → y < n → Edge m n (x,y,E) (x,y,N)
| h {x y} : x+1 < m → y < n → Edge m n (x,y,E) (x+1,y,W)
| v {x y} : x < m → y+1 < n → Edge m n (x,y,N) (x,y+1,S)

def Arrow (m n : ℕ) (f : Field) (u v : V) :=
  (Edge m n u v ∧ f u v = 1) ∨ (Edge m n v u ∧ f v u = 0)

structure Valid (m n : ℕ) (r : V) (f : Field) : Prop where
  zero : ∀ u v, ¬Edge m n u v → f u v = 0
  bits : ∀ u v, Edge m n u v → 0 ≤ f u v ∧ f u v ≤ 1
  order : ∃ (M : ℤ) (t : V → ℤ), 0 < M ∧ ∀ u v, Edge m n u v →
    0 < M * f u v + t u - t v ∧ M * f u v + t u - t v < M
  reach : ∀ v, inside m n v → Relation.ReflTransGen (Arrow m n f) r v

abbrev Orient (m n : ℕ) (r : V) := {f : Field // Valid m n r f}

def A (f : Field) (x y : ℕ) := f (x,y,N) (x,y,W)
def B (f : Field) (x y : ℕ) := f (x,y,W) (x,y,S)
def C (f : Field) (x y : ℕ) := f (x,y,S) (x,y,E)
def D (f : Field) (x y : ℕ) := f (x,y,E) (x,y,N)
def X (f : Field) (x y : ℕ) := f (x,y,E) (x+1,y,W)
def Y (f : Field) (x y : ℕ) := f (x,y,N) (x,y+1,S)

def sq (f : Field) (x y : ℕ) := A f x y + B f x y + C f x y + D f x y
def oc (f : Field) (x y : ℕ) :=
  X f x y - A f (x+1) y + Y f (x+1) y - B f (x+1) (y+1)
  - X f x (y+1) - C f x (y+1) - Y f x y - D f x y + 6

variable {m n x y : ℕ} {f g : Field} {r : V}

def adj (M : ℤ) (t : V → ℤ) (f : Field) : Field :=
  fun u v => M * f u v + t u - t v

theorem sq_adj (M : ℤ) (t : V → ℤ) (f : Field) (x y : ℕ) :
    sq (adj M t f) x y = M * sq f x y := by
  unfold sq A B C D adj
  ring

theorem oc_adj (M : ℤ) (t : V → ℤ) (f : Field) (x y : ℕ) :
    oc (adj M t f) x y - 6 + 6*M = M * oc f x y := by
  unfold oc A B C D X Y adj
  ring

def Tight (m n : ℕ) (M : ℤ) (p : Field) :=
  ∀ u v, Edge m n u v → 0 < p u v ∧ p u v < M

theorem sq_bound {M : ℤ} {p : Field} (e : Tight m n M p)
    (i : x < m) (j : y < n) : 0 < sq p x y ∧ sq p x y < 4*M := by
  unfold sq A B C D
  have := e _ _ (.a i j)
  have := e _ _ (.b i j)
  have := e _ _ (.c i j)
  have := e _ _ (.d i j)
  omega

theorem oc_bound {M : ℤ} {p : Field} (e : Tight m n M p)
    (i : x+1 < m) (j : y+1 < n) :
    0 < oc p x y - 6 + 6*M ∧ oc p x y - 6 + 6*M < 8*M := by
  have i' : x < m := by omega
  have j' : y < n := by omega
  unfold oc X Y A B C D
  have := e _ _ (.h i j')
  have := e _ _ (.a i j')
  have := e _ _ (.v i j)
  have := e _ _ (.b i j)
  have := e _ _ (.h i j)
  have := e _ _ (.c i' j)
  have := e _ _ (.v i' j)
  have := e _ _ (.d i' j')
  omega

theorem tri_bound {M : ℤ} {p : Field} (e : Tight m n M p)
    (i : x+1+1 < m) (j : y+1 < n) :
    let s := sq p (x+1) y + (oc p x y - 6 + 6*M) + (oc p (x+1) y - 6 + 6*M)
    3*M < s ∧ s < 17*M := by
  have i' : x+1 < m := by omega
  have i'' : x < m := by omega
  have j' : y < n := by omega
  dsimp [sq, oc, X, Y, A, B, C, D]
  have := e _ _ (.b i' j')
  have := e _ _ (.c i' j')
  have := e _ _ (.h i' j')
  have := e _ _ (.b i' j)
  have := e _ _ (.h i' j)
  have := e _ _ (.c i'' j)
  have := e _ _ (.v i'' j)
  have := e _ _ (.d i'' j')
  have := e _ _ (.h i j')
  have := e _ _ (.a i j')
  have := e _ _ (.v i j)
  have := e _ _ (.b i j)
  have := e _ _ (.h i j)
  have := e _ _ (.c i' j)
  omega

theorem scale {s M a b : ℤ} (h : 0 < M) (hs : a*M < M*s ∧ M*s < b*M) :
    a < s ∧ s < b := by
  rw [mul_comm M s] at hs
  exact ⟨lt_of_mul_lt_mul_right hs.1 h.le, lt_of_mul_lt_mul_right hs.2 h.le⟩

theorem square_range (hf : Valid m n r f) (i : x < m) (j : y < n) :
    0 < sq f x y ∧ sq f x y < 4 := by
  obtain ⟨M,t,hm,e⟩ := hf.order
  have h := sq_bound (p := adj M t f) e i j
  rw [sq_adj] at h
  exact scale hm (by simpa using h : 0*M < M*sq f x y ∧ M*sq f x y < 4*M)

def pad (m n : ℕ) (f : Field) (x y : ℕ) :=
  if x+1 < m ∧ y+1 < n then oc f x y else 4

theorem oct_range (hf : Valid m n r f) (x y : ℕ) :
    0 < pad m n f x y ∧ pad m n f x y < 8 := by
  unfold pad
  split
  · next h =>
      obtain ⟨M,t,hm,e⟩ := hf.order
      have b := oc_bound (p := adj M t f) e h.1 h.2
      rw [oc_adj] at b
      apply scale hm
      simpa using b
  · decide

theorem triple_range (hf : Valid m n r f) (i : x+1 < m) (j : y < n) :
    let s := sq f (x+1) y + pad m n f x y + pad m n f (x+1) y
    3 < s ∧ s < 17 := by
  by_cases h : x+1+1 < m ∧ y+1 < n
  · obtain ⟨M,t,hm,e⟩ := hf.order
    have b := tri_bound (p := adj M t f) e h.1 h.2
    dsimp only at b ⊢
    rw [sq_adj, oc_adj, oc_adj] at b
    simp only [pad, if_pos (And.intro i h.2), if_pos h]
    apply scale hm
    rw [mul_add, mul_add]
    exact b
  · have := square_range hf i j
    have := oct_range hf x y
    have u : pad m n f (x+1) y = 4 := if_neg h
    omega

end Oct
