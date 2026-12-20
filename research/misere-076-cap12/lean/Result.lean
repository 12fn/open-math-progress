import Mathlib.Tactic.Convert
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases

namespace Octal76

abbrev Pos := Fin 12 → ℕ

/-- H 0 is the empty position. Coordinates start at 0 for H 1. -/
def H (n : ℕ) : Pos := fun t => if t.val + 1 = n then 1 else 0

def Legal (n u v : ℕ) : Prop :=
  n ≤ 12 ∧ u ≤ v ∧ (n = u+v+1 ∨ (n = u+v+2 ∧ 0 < u+v))

def Move (x y : Pos) : Prop :=
  ∃ (r : Pos) (n u v : ℕ), Legal n u v ∧ x = r + H n ∧ y = r + (H u + H v)

def mass (x : Pos) : ℕ :=
  x 0 + 2*x 1 + 3*x 2 + 4*x 3 + 5*x 4 + 6*x 5 +
  7*x 6 + 8*x 7 + 9*x 8 + 10*x 9 + 11*x 10 + 12*x 11

theorem mass_add (x y : Pos) : mass (x+y) = mass x + mass y := by
  simp only [mass, Pi.add_apply]
  omega

theorem mass_H (n : ℕ) (h : n ≤ 12) : mass (H n) = n := by
  interval_cases n <;> decide +kernel

theorem decreases {x y : Pos} (m : Move x y) : mass y < mass x := by
  obtain ⟨r,n,u,v,h,rfl,rfl⟩ := m
  unfold Legal at h
  rw [mass_add, mass_add, mass_add, mass_H u (by omega), mass_H v (by omega),
    mass_H n (by omega)]
  omega

/-- Misère P. Having no move wins. -/
def P (x : Pos) : Prop :=
  (∃ y, Move x y) ∧ ∀ y, (m : Move x y) → ¬ P y
termination_by mass x
decreasing_by exact decreases m

theorem split_heap {x : Pos} (k : Fin 12) (h : x k > 0) :
    ∃ r, x = r + H (k.val+1) := by
  refine ⟨fun t => x t - H (k.val+1) t, ?_⟩
  funext t
  by_cases ht : t = k
  · subst t
    simp [H]
    omega
  · simp [H, show t.val ≠ k.val from fun e => ht (Fin.ext e)]

set_option maxHeartbeats 1000000

/-- Candidate P predicate on seven additive counts. -/
def loses (a b c e h i j : Nat) : Prop :=
  if b = 0 ∧ h = 0 ∧ c = 0 then
    if i = 0 then
      if j ≤ e ∨ (e = 0 ∧ j = 1) then a % 2 = 1
      else (e+j)%2 = 0 ∧ a % 2 = 0
    else
      ((j ≥ e + 2 ∨ (e = 0 ∧ j = 0 ∧ i ≥ 2)) ∧ (e+j)%2 = 0 ∧ (a+i)%2 = 0) ∨
      (j < e ∧ e ≥ 2 ∧ (e+j)%2 = 1 ∧ (a+i)%2 = 1)
  else if b = 0 ∧ h = 0 ∧ i = 1 ∧ e = 0 ∧ j = 0 then
    a%2 = 1 ∧ c%2 = 1
  else (a+i)%2 = 0 ∧ (b+c+h)%2 = 0 ∧ (b+e+j)%2 = 0

def A (x : Pos) := x 0 + x 3 + x 5 + x 8
def B (x : Pos) := x 2 + x 3 + x 7 + x 8
def mark (x : Pos) := loses (A x) (B x) (x 4) (x 6) (x 9) (x 10) (x 11)

set_option maxHeartbeats 4000000 in
theorem safe {x y : Pos} (m : Move x y) (px : mark x) (py : mark y) : False := by
  obtain ⟨r,n,u,v,⟨hn,hu,h⟩,rfl,rfl⟩ := m
  have lo : 1 ≤ n := by omega
  rcases h with hv | ⟨hv, hpos⟩
  · have h : u ≤ (n-1)/2 := by omega
    have e : v = n-1-u := by omega
    subst v
    clear hu hv
    interval_cases n <;> interval_cases u
    all_goals
      simp [mark, A, B, H] at px py
      unfold loses at *
      grind
  · have h : u ≤ (n-2)/2 := by omega
    have e : v = n-2-u := by omega
    have lo' : 3 ≤ n := by omega
    subst v
    clear hu hv lo hpos
    interval_cases n <;> interval_cases u
    all_goals
      simp [mark, A, B, H] at px py
      unfold loses at *
      grind

/- Each cover lemma excludes the simultaneous failure of the indicated
   replies. Subscripts after no are the source heap and its two outputs. -/
theorem cover000 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=0) (y : (b+c+h)%2=0) (z : (b+e+j)%2=0)
    (no12_0_11 : j > 0 → ¬ loses a b c e h (i+1) (j-1))
    (no11_2_7 : i > 0 → ¬ loses a b c (e+1) h (i-1) j)
    (no7_0_6 : e > 0 → ¬ loses (a+1) b c (e-1) h i j)
    (no1_0_0 : a > 0 → ¬ loses (a-1) b c e h i j)
    (no5_2_2 : c > 0 → ¬ loses a b (c-1) e h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover001 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=0) (y : (b+c+h)%2=0) (z : (b+e+j)%2=1)
    (no7_3_3 : e > 0 → ¬ loses a (b+2) c (e-1) h i j)
    (no12_3_8 : j > 0 → ¬ loses a (b+2) c e h i (j-1))
    (no5_0_3 : c > 0 → ¬ loses a (b+1) (c-1) e h i j)
    (no10_0_8 : h > 0 → ¬ loses a (b+1) c e (h-1) i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover010 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=0) (y : (b+c+h)%2=1) (z : (b+e+j)%2=0)
    (no7_1_4 : e > 0 → ¬ loses (a+2) (b+1) c (e-1) h i j)
    (no12_1_9 : j > 0 → ¬ loses (a+2) (b+1) c e h i (j-1))
    (no10_4_4 : h > 0 → ¬ loses (a+2) (b+2) c e (h-1) i j)
    (no5_2_2 : c > 0 → ¬ loses a b (c-1) e h i j)
    (no5_1_2 : c > 0 → ¬ loses (a+1) b (c-1) e h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover011 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=0) (y : (b+c+h)%2=1) (z : (b+e+j)%2=1)
    (no12_0_10 : j > 0 → ¬ loses a b c e (h+1) i (j-1))
    (no7_0_5 : e > 0 → ¬ loses a b (c+1) (e-1) h i j)
    (no3_0_2 : b > 0 → ¬ loses a (b-1) c e h i j)
    (no11_0_9 : i > 0 → ¬ loses (a+1) (b+1) c e h (i-1) j)
    (no3_0_1 : b > 0 → ¬ loses (a+1) (b-1) c e h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover100 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=1) (y : (b+c+h)%2=0) (z : (b+e+j)%2=0)
    (no11_5_5 : i > 0 → ¬ loses a b (c+2) e h (i-1) j)
    (no1_0_0 : a > 0 → ¬ loses (a-1) b c e h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover101 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=1) (y : (b+c+h)%2=0) (z : (b+e+j)%2=1)
    (no7_0_6 : e > 0 → ¬ loses (a+1) b c (e-1) h i j)
    (no12_0_11 : j > 0 → ¬ loses a b c e h (i+1) (j-1))
    (no11_2_7 : i > 0 → ¬ loses a b c (e+1) h (i-1) j)
    (no5_0_4 : c > 0 → ¬ loses (a+1) (b+1) (c-1) e h i j)
    (no10_0_9 : h > 0 → ¬ loses (a+1) (b+1) c e (h-1) i j)
    (no7_1_5 : e > 0 → ¬ loses (a+1) b (c+1) (e-1) h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover110 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=1) (y : (b+c+h)%2=1) (z : (b+e+j)%2=0)
    (no7_2_4 : e > 0 → ¬ loses (a+1) (b+1) c (e-1) h i j)
    (no12_2_9 : j > 0 → ¬ loses (a+1) (b+1) c e h i (j-1))
    (no11_0_10 : i > 0 → ¬ loses a b c e (h+1) (i-1) j)
    (no5_1_2 : c > 0 → ¬ loses (a+1) b (c-1) e h i j)
    (no10_2_6 : h > 0 → ¬ loses (a+1) b c e (h-1) i j)
    (no5_2_2 : c > 0 → ¬ loses a b (c-1) e h i j)
    (no10_2_7 : h > 0 → ¬ loses a b c (e+1) (h-1) i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

theorem cover111 (a b c e h i j : Nat) (_nx : a+b+c+e+h+i+j > 0) (_np : ¬ loses a b c e h i j)
    (x : (a+i)%2=1) (y : (b+c+h)%2=1) (z : (b+e+j)%2=1)
    (no12_1_10 : j > 0 → ¬ loses (a+1) b c e (h+1) i (j-1))
    (no7_1_5 : e > 0 → ¬ loses (a+1) b (c+1) (e-1) h i j)
    (no3_0_1 : b > 0 → ¬ loses (a+1) (b-1) c e h i j)
    (no11_1_9 : i > 0 → ¬ loses (a+2) (b+1) c e h (i-1) j)
    (no3_0_2 : b > 0 → ¬ loses a (b-1) c e h i j)
    : False := by
  unfold loses at *
  grind (splits := 500)

set_option maxHeartbeats 2000000

def Blocked (x : Pos) := ∀ y, Move x y → ¬ mark y

/-- Extract an actual heap and use a legal split. -/
macro "play" bl:ident hyp:ident loss:ident k:num n:num u:num v:num : tactic =>
  `(tactic| (
    obtain ⟨r,eq⟩ := split_heap $k $hyp
    subst eq
    apply ($bl) _ ⟨r,$n,$u,$v, by unfold Legal; decide, rfl, rfl⟩
    simp [mark,A,B,H] at $loss ⊢
    first | exact $loss | (convert ($loss) using 1 <;> omega)
          | (unfold loses at $loss ⊢; grind)
  ))


theorem covered (x : Pos) (bl : Blocked x) (np : ¬ mark x)
    (nx : A x + B x + x 4 + x 6 + x 9 + x 10 + x 11 > 0) : False := by
  have no1_0_0 : (A x) > 0 → ¬ loses ((A x)-1) (B x) (x 4) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    have hh : x 0 > 0 ∨ x 3 > 0 ∨ x 5 > 0 ∨ x 8 > 0 := by unfold A at hp; omega
    rcases hh with hh | hh | hh | hh
    · play bl hh loss 0 1 0 0
    · play bl hh loss 3 4 0 3
    · play bl hh loss 5 6 2 2
    · play bl hh loss 8 9 0 8
  have no3_0_1 : (B x) > 0 → ¬ loses ((A x)+1) ((B x)-1) (x 4) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    have hh : x 2 > 0 ∨ x 3 > 0 ∨ x 7 > 0 ∨ x 8 > 0 := by unfold B at hp; omega
    rcases hh with hh | hh | hh | hh
    · play bl hh loss 2 3 0 1
    · play bl hh loss 3 4 1 1
    · play bl hh loss 7 8 0 6
    · play bl hh loss 8 9 1 6
  have no3_0_2 : (B x) > 0 → ¬ loses (A x) ((B x)-1) (x 4) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    have hh : x 2 > 0 ∨ x 3 > 0 ∨ x 7 > 0 ∨ x 8 > 0 := by unfold B at hp; omega
    rcases hh with hh | hh | hh | hh
    · play bl hh loss 2 3 0 2
    · play bl hh loss 3 4 1 2
    · play bl hh loss 7 8 1 6
    · play bl hh loss 8 9 2 6
  have no5_0_3 : (x 4) > 0 → ¬ loses (A x) ((B x)+1) ((x 4)-1) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 4 5 0 3
  have no5_0_4 : (x 4) > 0 → ¬ loses ((A x)+1) ((B x)+1) ((x 4)-1) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 4 5 0 4
  have no5_1_2 : (x 4) > 0 → ¬ loses ((A x)+1) (B x) ((x 4)-1) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 4 5 1 2
  have no5_2_2 : (x 4) > 0 → ¬ loses (A x) (B x) ((x 4)-1) (x 6) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 4 5 2 2
  have no7_0_5 : (x 6) > 0 → ¬ loses (A x) (B x) ((x 4)+1) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 0 5
  have no7_0_6 : (x 6) > 0 → ¬ loses ((A x)+1) (B x) (x 4) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 0 6
  have no7_1_4 : (x 6) > 0 → ¬ loses ((A x)+2) ((B x)+1) (x 4) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 1 4
  have no7_1_5 : (x 6) > 0 → ¬ loses ((A x)+1) (B x) ((x 4)+1) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 1 5
  have no7_2_4 : (x 6) > 0 → ¬ loses ((A x)+1) ((B x)+1) (x 4) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 2 4
  have no7_3_3 : (x 6) > 0 → ¬ loses (A x) ((B x)+2) (x 4) ((x 6)-1) (x 9) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 6 7 3 3
  have no10_0_8 : (x 9) > 0 → ¬ loses (A x) ((B x)+1) (x 4) (x 6) ((x 9)-1) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 9 10 0 8
  have no10_0_9 : (x 9) > 0 → ¬ loses ((A x)+1) ((B x)+1) (x 4) (x 6) ((x 9)-1) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 9 10 0 9
  have no10_2_6 : (x 9) > 0 → ¬ loses ((A x)+1) (B x) (x 4) (x 6) ((x 9)-1) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 9 10 2 6
  have no10_2_7 : (x 9) > 0 → ¬ loses (A x) (B x) (x 4) ((x 6)+1) ((x 9)-1) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 9 10 2 7
  have no10_4_4 : (x 9) > 0 → ¬ loses ((A x)+2) ((B x)+2) (x 4) (x 6) ((x 9)-1) (x 10) (x 11) := by
    intro hp loss
    play bl hp loss 9 10 4 4
  have no11_0_9 : (x 10) > 0 → ¬ loses ((A x)+1) ((B x)+1) (x 4) (x 6) (x 9) ((x 10)-1) (x 11) := by
    intro hp loss
    play bl hp loss 10 11 0 9
  have no11_0_10 : (x 10) > 0 → ¬ loses (A x) (B x) (x 4) (x 6) ((x 9)+1) ((x 10)-1) (x 11) := by
    intro hp loss
    play bl hp loss 10 11 0 10
  have no11_1_9 : (x 10) > 0 → ¬ loses ((A x)+2) ((B x)+1) (x 4) (x 6) (x 9) ((x 10)-1) (x 11) := by
    intro hp loss
    play bl hp loss 10 11 1 9
  have no11_2_7 : (x 10) > 0 → ¬ loses (A x) (B x) (x 4) ((x 6)+1) (x 9) ((x 10)-1) (x 11) := by
    intro hp loss
    play bl hp loss 10 11 2 7
  have no11_5_5 : (x 10) > 0 → ¬ loses (A x) (B x) ((x 4)+2) (x 6) (x 9) ((x 10)-1) (x 11) := by
    intro hp loss
    play bl hp loss 10 11 5 5
  have no12_0_10 : (x 11) > 0 → ¬ loses (A x) (B x) (x 4) (x 6) ((x 9)+1) (x 10) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 0 10
  have no12_0_11 : (x 11) > 0 → ¬ loses (A x) (B x) (x 4) (x 6) (x 9) ((x 10)+1) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 0 11
  have no12_1_9 : (x 11) > 0 → ¬ loses ((A x)+2) ((B x)+1) (x 4) (x 6) (x 9) (x 10) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 1 9
  have no12_1_10 : (x 11) > 0 → ¬ loses ((A x)+1) (B x) (x 4) (x 6) ((x 9)+1) (x 10) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 1 10
  have no12_2_9 : (x 11) > 0 → ¬ loses ((A x)+1) ((B x)+1) (x 4) (x 6) (x 9) (x 10) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 2 9
  have no12_3_8 : (x 11) > 0 → ¬ loses (A x) ((B x)+2) (x 4) (x 6) (x 9) (x 10) ((x 11)-1) := by
    intro hp loss
    play bl hp loss 11 12 3 8
  have X : (A x + x 10)%2 = 0 ∨ (A x + x 10)%2 = 1 := by omega
  have Y : (B x + x 4 + x 9)%2 = 0 ∨ (B x + x 4 + x 9)%2 = 1 := by omega
  have Z : (B x + x 6 + x 11)%2 = 0 ∨ (B x + x 6 + x 11)%2 = 1 := by omega
  rcases X with X | X <;> rcases Y with Y | Y <;> rcases Z with Z | Z
  · exact cover000 _ _ _ _ _ _ _ nx np X Y Z
      no12_0_11 no11_2_7 no7_0_6 no1_0_0 no5_2_2
  · exact cover001 _ _ _ _ _ _ _ nx np X Y Z
      no7_3_3 no12_3_8 no5_0_3 no10_0_8
  · exact cover010 _ _ _ _ _ _ _ nx np X Y Z
      no7_1_4 no12_1_9 no10_4_4 no5_2_2 no5_1_2
  · exact cover011 _ _ _ _ _ _ _ nx np X Y Z
      no12_0_10 no7_0_5 no3_0_2 no11_0_9 no3_0_1
  · exact cover100 _ _ _ _ _ _ _ nx np X Y Z
      no11_5_5 no1_0_0
  · exact cover101 _ _ _ _ _ _ _ nx np X Y Z
      no7_0_6 no12_0_11 no11_2_7 no5_0_4 no10_0_9 no7_1_5
  · exact cover110 _ _ _ _ _ _ _ nx np X Y Z
      no7_2_4 no12_2_9 no11_0_10 no5_1_2 no10_2_6 no5_2_2 no10_2_7
  · exact cover111 _ _ _ _ _ _ _ nx np X Y Z
      no12_1_10 no7_1_5 no3_0_1 no11_1_9 no3_0_2

theorem has_move {x : Pos} (h : x ≠ 0) : ∃ y, Move x y := by
  by_contra no
  apply h
  funext k
  change x k = 0
  by_contra hk
  obtain ⟨r,rfl⟩ := split_heap k (show x k > 0 by omega)
  exact no ⟨_,r,k.val+1,0,k.val,by unfold Legal; omega,rfl,rfl⟩

theorem complete {x : Pos} (hm : ∃ y, Move x y) (bl : Blocked x) : mark x := by
  by_contra np
  by_cases nx : A x + B x + x 4 + x 6 + x 9 + x 10 + x 11 > 0
  · exact covered x bl np nx
  have pos : x 1 > 0 := by
    obtain ⟨y,m⟩ := hm
    have := decreases m
    unfold A B at nx
    unfold mass at this
    omega
  obtain ⟨r,rfl⟩ := split_heap 1 pos
  apply bl _ ⟨r,2,0,1,by unfold Legal; decide,rfl,rfl⟩
  simp [mark,A,B,H] at nx ⊢
  unfold loses
  grind

theorem outcome (x : Pos) : P x ↔ mark x := by
  induction x using (measure mass).wf.induction with
  | h x ih =>
    rw [P]
    constructor
    · rintro ⟨hm,hn⟩
      exact complete hm fun y m hy => hn y m ((ih y (decreases m)).mpr hy)
    · intro hx
      refine ⟨has_move ?_, fun y m py => safe m hx ((ih y (decreases m)).mp py)⟩
      rintro rfl
      simp [mark, A, B, loses] at hx

/-- Outcome agreement in every added context with the same heap cap. -/
def indist : Setoid Pos where
  r x y := ∀ z, P (x + z) ↔ P (y + z)
  iseqv := ⟨fun _ _ => Iff.rfl,
    fun h z => (h z).symm, fun h g z => (h z).trans (g z)⟩

abbrev Q12 := Quotient indist

def row (n : ℕ) : Pos := H 1 + fun t => (n+1) * H 7 t
def test (k : ℕ) : Pos := fun t => (k+1) * H 12 t

theorem staircase (n k : ℕ) : P (row n + test k) ↔ k ≤ n := by
  rw [outcome]
  simp [row, test, mark, A, B, H, loses]

def cls (n : ℕ) : Q12 := Quotient.mk indist (row n)

theorem distinct : Function.Injective cls := by
  intro m n h
  have e : ∀ z, P (row m + z) ↔ P (row n + z) := Quotient.exact h
  have r := e (test m)
  have s := e (test n)
  simp only [staircase] at r s
  omega

theorem at_least_56 : ∃ f : Fin 56 → Q12, Function.Injective f :=
  ⟨fun t => cls t.val, fun _ _ h => Fin.ext (distinct h)⟩

theorem exact_order : Countable Q12 ∧ Infinite Q12 :=
  ⟨inferInstance, Infinite.of_injective cls distinct⟩

#print axioms outcome
#print axioms staircase
#print axioms at_least_56
#print axioms exact_order

/- An equality test for the quotient. Use all seven aggregate coordinates
   as independent variables. They can all be realized. -/
structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  h : ℕ
  i : ℕ
  j : ℕ

instance instAddV : Add V := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.e+y.e,
                                        x.h+y.h, x.i+y.i, x.j+y.j⟩⟩

theorem V.sum (x y : V) : x+y = ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.e+y.e,
    x.h+y.h, x.i+y.i, x.j+y.j⟩ := rfl

def stats (x : Pos) : V := ⟨A x, B x, x 4, x 6, x 9, x 10, x 11⟩
def V.p (x : V) := loses x.a x.b x.c x.e x.h x.i x.j
def Agree (x y : V) := ∀ z : V, (x+z).p ↔ (y+z).p

def Par (x y : V) :=
  (x.a+x.i)%2 = (y.a+y.i)%2 ∧
  (x.b+x.c+x.h)%2 = (y.b+y.c+y.h)%2 ∧
  (x.b+x.e+x.j)%2 = (y.b+y.e+y.j)%2

def Thin (x : V) := x.b = 0 ∧ x.c = 0 ∧ x.h = 0
def Rare (x : V) (k : ℕ) :=
  x.b = 0 ∧ x.h = 0 ∧ x.e = 0 ∧ x.j = 0 ∧ x.i = k

def Same (x y : V) :=
  Par x y ∧ (Rare x 0 ↔ Rare y 0) ∧ (Rare x 1 ↔ Rare y 1) ∧
  (Thin x ↔ Thin y) ∧ (Thin x →
    x.e + y.j = y.e + x.j ∧
    (x.i = 0 ↔ y.i = 0) ∧
    (x.e = 0 ∧ x.j = 0 ↔ y.e = 0 ∧ y.j = 0) ∧
    (x.e = 1 ∧ x.j = 0 ↔ y.e = 1 ∧ y.j = 0) ∧
    (x.i = 0 ∧ x.e = 0 ∧ x.j = 1 ↔ y.i = 0 ∧ y.e = 0 ∧ y.j = 1))

theorem same_add (x y z : V) (s : Same x y) : Same (x+z) (y+z) := by
  unfold Same Par Thin Rare at *
  simp only [V.sum]
  grind (splits := 500)

theorem same_p (x y : V) (s : Same x y) : x.p ↔ y.p := by
  unfold Same Par Thin Rare at s
  unfold V.p loses
  grind (splits := 500)

/- Contexts recovering the invariants from the outcome function. -/
theorem par_test (x y : V) (a : Agree x y) : Par x y := by
  specialize a ⟨x.a+x.i, 0, 0, 0, 2+x.b+x.c+x.h, 0, x.b+x.e+x.j⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Par
  grind

theorem rare_test (x y : V) (a : Agree x y) (p : Par x y)
    (k : ℕ) (hk : k ≤ 1) (r : Rare x k) : Rare y k := by
  specialize a ⟨x.a+x.i+(1-k), 0, x.c+2, 0, 0, 1-k, 0⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Rare at *
  unfold Par at p
  grind

theorem thin_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) : Thin y := by
  specialize a ⟨x.a+x.i, 0, 0, x.j+2, 0, 2, x.e+2⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at *
  unfold Par at p
  grind

theorem diff_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) (u : Thin y) : x.e + y.j ≤ y.e + x.j := by
  specialize a ⟨x.a+x.i, 0, 0, x.j+2, 0, 2, x.e+2⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at t u
  unfold Par at p
  grind

theorem zero_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) (u : Thin y) (d : x.e + y.j = y.e + x.j) :
    x.i = 0 ↔ y.i = 0 := by
  specialize a ⟨x.a+x.i+1, 0, 0, x.j+2, 0, 0, x.e+2⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at t u
  unfold Par at p
  grind

theorem origin_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) (u : Thin y) (d : x.e + y.j = y.e + x.j) :
    x.e = 0 ∧ x.j = 0 ↔ y.e = 0 ∧ y.j = 0 := by
  specialize a ⟨x.a+x.i, 0, 0, 0, 0, 2, 0⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at t u
  unfold Par at p
  grind

theorem one_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) (u : Thin y) (d : x.e + y.j = y.e + x.j) :
    x.e = 1 ∧ x.j = 0 ↔ y.e = 1 ∧ y.j = 0 := by
  specialize a ⟨x.a+x.i+1, 0, 0, 0, 0, 2, 0⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at t u
  unfold Par at p
  grind

theorem minus_test (x y : V) (a : Agree x y) (p : Par x y)
    (t : Thin x) (u : Thin y) (d : x.e + y.j = y.e + x.j)
    (iz : x.i = 0 ↔ y.i = 0) :
    x.i = 0 ∧ x.e = 0 ∧ x.j = 1 ↔ y.i = 0 ∧ y.e = 0 ∧ y.j = 1 := by
  specialize a ⟨x.a+x.i+1, 0, 0, 0, 0, 0, 0⟩
  unfold V.p loses at a
  simp only [V.sum] at a
  unfold Thin at t u
  unfold Par at p
  grind

theorem same_iff (x y : V) : Same x y ↔ Agree x y := by
  constructor
  · exact fun s z => same_p _ _ (same_add x y z s)
  intro a
  have b : Agree y x := fun z => (a z).symm
  have p := par_test x y a
  have q := par_test y x b
  have r (k : ℕ) (hk : k ≤ 1) : Rare x k ↔ Rare y k :=
    ⟨rare_test x y a p k hk, rare_test y x b q k hk⟩
  have t : Thin x ↔ Thin y := ⟨thin_test x y a p, thin_test y x b q⟩
  refine ⟨p, r 0 (by decide), r 1 (by decide), t, ?_⟩
  intro tx
  have ty := t.mp tx
  have d := Nat.le_antisymm (diff_test x y a p tx ty) (diff_test y x b q ty tx)
  have iz := zero_test x y a p tx ty d
  exact ⟨d, iz, origin_test x y a p tx ty d, one_test x y a p tx ty d,
         minus_test x y a p tx ty d iz⟩

theorem stats_add (x y : Pos) : stats (x+y) = stats x + stats y := by
  simp only [stats, A, B, Pi.add_apply, V.sum, V.mk.injEq]
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem onto (v : V) : ∃ x, stats x = v := by
  let x : Pos := fun k => match k.val with
    | 0 => v.a
    | 2 => v.b
    | 4 => v.c
    | 6 => v.e
    | 9 => v.h
    | 10 => v.i
    | 11 => v.j
    | _ => 0
  exact ⟨x, rfl⟩

theorem classification (x y : Pos) :
    Quotient.mk indist x = Quotient.mk indist y ↔ Same (stats x) (stats y) := by
  have stat (w z : Pos) : P (w+z) ↔ (stats w + stats z).p := by
    rw [outcome, ← stats_add]
    rfl
  rw [same_iff]
  constructor
  · intro h v
    obtain ⟨z, rfl⟩ := onto v
    have e : ∀ t, P (x+t) ↔ P (y+t) := Quotient.exact h
    rw [← stat, ← stat]
    exact e z
  · intro h
    apply Quotient.sound
    change ∀ t, P (x+t) ↔ P (y+t)
    intro t
    rw [stat, stat]
    exact h (stats t)

#print axioms classification
end Octal76
