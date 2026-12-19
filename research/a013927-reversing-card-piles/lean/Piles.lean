import Std

/-!
Destination labels as in §2. No wave or forward condition is imposed on Step.
Pile order is left to right. Indices in the potential start at 1.
-/
namespace Piles

abbrev Pile := Nat × Nat
abbrev Board := List Pile

def pair (x y : Nat) : Pile := if x ≤ y then (x,y) else (y,x)

def finish (n : Nat) : Board :=
  (List.range n).map fun i => (i+1, i+1)

def start (n : Nat) : Board := (finish n).reverse

inductive Step : Board → Board → Prop where
  | here (x z y w : Nat) (r : Board) (hne : x ≠ y) :
      Step (pair x z :: pair y w :: r) (pair y z :: pair x w :: r)
  | skip {s t : Board} (p : Pile) : Step s t → Step (p :: s) (p :: t)

inductive Walk : Nat → Board → Board → Prop where
  | nil (s) : Walk 0 s s
  | cons {s t u k} : Step s t → Walk k t u → Walk (k+1) s u

def Optimal (n k : Nat) : Prop :=
  Walk k (start n) (finish n) ∧ ∀ m, Walk m (start n) (finish n) → k ≤ m

/-! The potential counts each ordered pair of piles once. -/
def sgn (x y : Nat) : Int := if x > y then 1 else if x = y then 0 else -1

def bonus (i : Nat) (p : Pile) : Int :=
  if p.1 = p.2 then (if p.1 = i then -1 else 1) else 0

def cross (p q : Pile) : Int :=
  sgn p.1 q.1 + sgn p.1 q.2 + sgn p.2 q.1 + sgn p.2 q.2

def against (p : Pile) : Board → Int
  | [] => 0
  | q :: t => cross p q + against p t

def pot (i : Nat) : Board → Int
  | [] => 0
  | p :: t => bonus i p + against p t + pot (i+1) t

theorem sgn_neg (x y : Nat) : sgn x y = -sgn y x := by
  unfold sgn
  repeat' first | omega | split

theorem sgn_le (x y : Nat) : sgn x y ≤ 1 := by
  unfold sgn
  repeat' first | omega | split

theorem bonus_pair (i x z : Nat) :
    bonus i (pair x z) = if x = z then (if x = i then -1 else 1) else 0 := by
  unfold bonus pair
  split <;> simp only
  repeat' first | omega | split

theorem unit_bound (i x z : Nat) :
    -1 ≤ sgn z x - bonus i (pair x z) ∧ sgn z x - bonus i (pair x z) ≤ 1 ∧
    -1 ≤ sgn z x + bonus i (pair x z) ∧ sgn z x + bonus i (pair x z) ≤ 1 := by
  rw [bonus_pair]
  unfold sgn
  repeat' first | omega | split

theorem cross_left (x z : Nat) (p : Pile) :
    cross (pair x z) p = sgn x p.1 + sgn x p.2 + sgn z p.1 + sgn z p.2 := by
  unfold cross pair
  split <;> simp only <;> omega

theorem cross_right (x z : Nat) (p : Pile) :
    cross p (pair x z) = sgn p.1 x + sgn p.1 z + sgn p.2 x + sgn p.2 z := by
  unfold cross pair
  split <;> simp only <;> omega

theorem cross_pair (x z y w : Nat) :
    cross (pair x z) (pair y w) =
    sgn x y + sgn x w + sgn z y + sgn z w := by
  rw [cross_left]
  unfold pair
  split <;> simp only <;> omega

theorem local_drop (i x z y w : Nat) :
    bonus i (pair x z) + bonus (i+1) (pair y w) + cross (pair x z) (pair y w) ≤
    bonus i (pair y z) + bonus (i+1) (pair x w) + cross (pair y z) (pair x w) + 6 := by
  rw [cross_pair, cross_pair, sgn_neg x w, sgn_neg y w, sgn_neg y x]
  have hx := unit_bound i x z
  have hy := unit_bound i y z
  have hw := unit_bound (i+1) x w
  have hv := unit_bound (i+1) y w
  have := sgn_le x y
  omega

theorem conserved (x z y w : Nat) (r : Board) :
    against (pair x z) r + against (pair y w) r =
    against (pair y z) r + against (pair x w) r := by
  induction r with
  | nil => rfl
  | cons q t ih =>
    simp only [against, cross_left]
    omega

theorem preserves {s t : Board} (h : Step s t) (p : Pile) :
    against p s = against p t := by
  induction h with
  | here x z y w r _ =>
    simp only [against, cross_right]
    omega
  | skip q _ ih => simp only [against, ih]

theorem step_bound {s t : Board} (h : Step s t) (i : Nat) : pot i s ≤ pot i t + 6 := by
  induction h generalizing i with
  | here x z y w r _ =>
    simp only [pot, against]
    have := local_drop i x z y w
    have := conserved x z y w r
    omega
  | skip p h ih =>
    simp only [pot, preserves h]
    have := ih (i+1)
    omega

theorem lower {s t : Board} {k : Nat} (h : Walk k s t) :
    pot 1 s ≤ pot 1 t + 6 * (k : Int) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    have := step_bound h 1
    omega

/-! The evaluator takes zero-based indices. The certificate supplies one-based ones. -/
def act : Nat → Board → Option Board
  | 0, (a,b) :: (c,d) :: r =>
    if a ≤ b ∧ c ≤ d ∧ c < b then some (pair c a :: pair b d :: r) else none
  | i+1, p :: r => (act i r).map (List.cons p)
  | _, _ => none

theorem act_sound (i : Nat) (s t : Board) (h : act i s = some t) : Step s t := by
  induction i generalizing s t with
  | zero =>
    match s with
    | [] => simp [act] at h
    | [_] => simp [act] at h
    | (a,b) :: (c,d) :: r =>
      simp only [act] at h
      split at h
      · rename_i ok
        obtain ⟨h₁,h₂,h₃⟩ := ok
        have hba : pair b a = (a,b) := by
          unfold pair
          split
          · congr 1 <;> omega
          · rfl
        have hcd : pair c d = (c,d) := if_pos h₂
        have hs := Step.here b a c d r (by omega)
        rw [hba, hcd] at hs
        obtain rfl := Option.some.inj h
        exact hs
      · contradiction
  | succ i ih =>
    cases s with
    | nil => simp [act] at h
    | cons p r =>
      simp only [act] at h
      cases e : act i r with
      | none => simp [e] at h
      | some u =>
        simp only [e, Option.map_some, Option.some.injEq] at h
        subst t
        exact .skip p (ih r u e)

def run : List Nat → Board → Option Board
  | [], s => some s
  | 0 :: _, _ => none
  | (i+1) :: js, s =>
    match act i s with
    | none => none
    | some u => run js u

theorem run_sound (js : List Nat) (s t : Board) (h : run js s = some t) :
    Walk js.length s t := by
  induction js generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst t
    exact .nil s
  | cons j js ih =>
    cases j with
    | zero => simp [run] at h
    | succ i =>
      cases e : act i s with
      | none => simp [run, e] at h
      | some u =>
        simp only [run, e] at h
        exact .cons (act_sound i s u e) (ih u h)

theorem sufficient (n k : Nat) (js : List Nat)
    (len : js.length = k)
    (path : run js (start n) = some (finish n))
    (gap : pot 1 (start n) - pot 1 (finish n) = 6 * (k : Int)) :
    Optimal n k := by
  constructor
  · rw [← len]
    exact run_sound js _ _ path
  · intro m h
    have := lower h
    omega
end Piles
