import Std

namespace Upper
inductive Dir | A | B | C deriving DecidableEq
open Dir
abbrev Row := Dir → Nat

def cycle : Dir → Dir
  | A => B
  | B => C
  | C => A

def distinct (i j k : Dir) := i ≠ j ∧ i ≠ k ∧ j ≠ k

def Enough (p q : Nat) := 2 ≤ p ∧ 2 ≤ q ∧ 5 ≤ p+q

def Match (u v w : Row) :=
  ∃ i j k, distinct i j k ∧ 2 ≤ u i ∧ 2 ≤ v j ∧ 2 ≤ w k

def Easy (u v w : Row) :=
  ∃ i, u i ≤ 1 ∧ Enough (v i) (w i)

def Hard (u v w : Row) :=
  ∃ i, u i = 1 ∧ Enough (v (cycle i)) (w (cycle i)) ∧
                   Enough (v (cycle (cycle i))) (w (cycle (cycle i)))

def Win (u v w : Row) := Easy u v w ∨ Hard u v w

def Bounded (x : Nat) := 1 ≤ x ∧ x ≤ 9

def Full (u : Row) := 2 ≤ u A ∨ 2 ≤ u B ∨ 2 ≤ u C
def Spread (u v : Row) := ∀ i, 2 ≤ u i ∨ 2 ≤ v i ∨ 2 ≤ u (cycle i) ∨ 2 ≤ v (cycle i)

set_option maxHeartbeats 2000000 in
theorem hall (u v w : Row) (hu : Full u) (hv : Full v) (hw : Full w)
    (a : Spread u v) (b : Spread v w) (c : Spread w u) :
    Match u v w ∨ ∃ i, u i ≤ 1 ∧ v i ≤ 1 ∧ w i ≤ 1 := by
  have ex (p : Dir → Prop) : (∃ a, p a) ↔ p A ∨ p B ∨ p C := by
    constructor
    · rintro ⟨a,ha⟩
      cases a <;> simp_all
    · rintro (ha|hb|hc)
      · exact ⟨_,ha⟩
      · exact ⟨_,hb⟩
      · exact ⟨_,hc⟩
  have aa := a A; have ab := a B; have ac := a C
  have ba := b A; have bb := b B; have bc := b C
  have ca := c A; have cb := c B; have cc := c C
  simp [Match,distinct,ex]
  clear a b c ex
  simp only [cycle] at *
  unfold Full at *
  grind (splits := 50)

theorem cyclic (u : Row) (i : Dir) :
    u i + u (cycle i) + u (cycle (cycle i)) = u A + u B + u C := by
  cases i <;> simp [cycle] <;> omega

theorem spreadOf {u v w : Row} (hu : 6 ≤ u A+u B+u C) (hv : 6 ≤ v A+v B+v C)
    (cap : ∀ i, u i+v i+w i ≤ 9) (no : ¬ Easy w u v) : Spread u v := by
  intro i
  let j := cycle (cycle i)
  have cu := cyclic u i
  have cv := cyclic v i
  have cj := cap j
  have : ¬ (w j ≤ 1 ∧ Enough (u j) (v j)) := fun h => no ⟨j,h⟩
  unfold Enough at this
  unfold j at *
  omega

theorem big {u v w : Row} {i : Dir} (a : Spread u v) (b : Spread w u)
    (lo : 7 ≤ u i + v i + w i) (no : ¬ Easy u v w)
    (s : Dir) (us : u s ≤ 1) (vs : v s ≤ 1) (ws : w s ≤ 1) (ne : i ≠ s) :
    2 ≤ u i := by
  have ab : 2 ≤ u i ∨ 2 ≤ v i := by
    have h := a i
    have g := a s
    cases i <;> cases s <;> simp_all only [cycle, ne_eq, not_true_eq_false] <;> omega
  have bc : 2 ≤ w i ∨ 2 ≤ u i := by
    have h := b i
    have g := b s
    cases i <;> cases s <;> simp_all only [cycle, ne_eq, not_true_eq_false] <;> omega
  have : ¬ (u i ≤ 1 ∧ Enough (v i) (w i)) := fun t => no ⟨i,t⟩
  unfold Enough at this
  omega

set_option maxHeartbeats 5000000 in
theorem matrix (u v w : Row)
    (hu : u A + u B + u C = 6) (hv : v A + v B + v C = 6)
    (hw : w A + w B + w C = 7)
    (h : ∀ i, Bounded (u i + v i + w i)) :
    Match u v w ∨ Win u v w ∨ Win v w u ∨ Win w u v := by
  by_cases a : Easy u v w
  · exact .inr (.inl (.inl a))
  by_cases b : Easy v w u
  · exact .inr (.inr (.inl (.inl b)))
  by_cases c : Easy w u v
  · exact .inr (.inr (.inr (.inl c)))
  unfold Bounded at h
  have x := spreadOf (u:=u) (v:=v) (by omega) (by omega) (fun i => (h i).2) c
  have y := spreadOf (u:=v) (v:=w) (by omega) (by omega) (fun i => by have := h i; omega) a
  have z := spreadOf (u:=w) (v:=u) (by omega) (by omega) (fun i => by have := h i; omega) b
  rcases hall u v w (by unfold Full; omega) (by unfold Full; omega)
    (by unfold Full; omega) x y z with g | ⟨i,hi,hj,hk⟩
  · exact .inl g
  have cu := cyclic u i
  have cv := cyclic v i
  have cw := cyclic w i
  have ca := h i
  have cb := h (cycle i)
  have cc := h (cycle (cycle i))
  have large (j : Dir) (lo : 7 ≤ u j + v j + w j) (ne : j ≠ i) :
      2 ≤ u j ∧ 2 ≤ v j ∧ 2 ≤ w j :=
    ⟨big x z lo a i hi hj hk ne,
     big y x (by omega) b i hj hk hi ne, big z y (by omega) c i hk hi hj ne⟩
  have lb := large (cycle i) (by omega) (by cases i <;> decide)
  have lc := large (cycle (cycle i)) (by omega) (by cases i <;> decide)
  have last : (u i = 1 ∧ Enough (v (cycle i)) (w (cycle i)) ∧ Enough (v (cycle (cycle i))) (w (cycle (cycle i)))) ∨
      (v i = 1 ∧ Enough (w (cycle i)) (u (cycle i)) ∧ Enough (w (cycle (cycle i))) (u (cycle (cycle i)))) ∨
      (w i = 1 ∧ Enough (u (cycle i)) (v (cycle i)) ∧ Enough (u (cycle (cycle i))) (v (cycle (cycle i)))) := by
    unfold Enough
    omega
  rcases last with e|e|e
  · exact .inr (.inl (.inr ⟨i,e⟩))
  · exact .inr (.inr (.inl (.inr ⟨i,e⟩)))
  · exact .inr (.inr (.inr (.inr ⟨i,e⟩)))
end Upper
