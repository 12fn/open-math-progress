import MinimumCode5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

structure State where
  A : ℤ
  B : ℤ
  C : ℤ
deriving DecidableEq, Repr

def start (x y : ℤ) : State := ⟨-x,0,y⟩
def disc (s : State) := s.B^2-s.A*s.C
def nextVal (s : State) := s.A+2*s.B+s.C
def step (s : State) (i : Bool) : State :=
  if i then ⟨nextVal s,s.B+s.C,s.C⟩ else ⟨s.A,s.A+s.B,nextVal s⟩

def score (n : ℕ) (x y : ℤ) (s : State) : Prop :=
  4*((n:ℤ)-x^2-y^2)=4*s.A^2+s.C^2 ∨ 4*((n:ℤ)-x^2-y^2)=4*s.C^2+s.A^2

def run (s : State) (l : List Bool) := l.foldl step s

lemma invariant (s : State) (i : Bool) : disc (step s i)=disc s := by
  cases i <;> simp [disc,step,nextVal] <;> ring

lemma invariant_run (s : State) (l : List Bool) : disc (run s l)=disc s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact (ih (step s i)).trans (invariant s i)

lemma invariant_start (x y : ℤ) (l : List Bool) : disc (run (start x y) l)=x*y := by
  rw [invariant_run];simp [disc,start]

lemma append (s : State) (l : List Bool) (i : Bool) :
    run s (l++[i])=step (run s l) i := by simp [run,List.foldl_append]

end FourSquareRefinement.River
