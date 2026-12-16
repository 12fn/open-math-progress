import RiverLength5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}
def mixed (s : State) := s.A<0 ∧ 0<s.C
def success (n : ℕ) (x y : ℤ) (s : State) := ∃ l, score n x y (run s l)
def neg (s : State) : State := ⟨-s.A,-s.B,-s.C⟩

lemma track (s : State) (l : List Bool) : run (neg s) l=neg (run s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have he : step (neg s) i=neg (step s i) := by
      cases i <;> simp [step,neg,nextVal] <;> and_intros <;> ring
    change run (step (neg s) i) l=neg (run (step s i) l)
    rw [he,ih]

lemma success.negate (h : success n x y s) : success n x y (neg s) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,by rw [track];simpa [score,neg] using hl⟩

def prior (s : State) (i : Bool) : State :=
  if i then ⟨s.A-2*s.B+s.C,s.B-s.C,s.C⟩ else ⟨s.A,s.B-s.A,s.C-2*s.B+s.A⟩

lemma restore (s : State) (i : Bool) : step (prior s i) i=s := by
  cases i <;> cases s <;> simp [step,prior,nextVal] <;> ring

lemma prior_disc (s : State) (i : Bool) : disc (prior s i)=disc s := by
  rw [← invariant (prior s i) i,restore]

lemma success.prior_ok (h : success n x y s) (i : Bool) :
    success n x y (prior s i) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨i::l,by change score n x y (run (step (prior s i) i) l);rw [restore];exact hl⟩

lemma nonzero (h : ¬IsSquare (disc s)) : s.A≠0 ∧ s.C≠0 := by
  constructor <;> intro he <;> exact h ⟨s.B,by rw [disc,he];ring⟩

end FourSquareRefinement.River
