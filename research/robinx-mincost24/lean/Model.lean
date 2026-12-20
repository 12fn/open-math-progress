import Init

structure Game where
  home : Nat
  away : Nat
  slot : Nat

abbrev Prices := List (List (List Nat))
abbrev Schedule := List Game

def cost (p : Prices) (g : Game) : Nat :=
  (((p.getD g.slot []).getD g.home []).getD g.away 0)

def total (p : Prices) (s : Schedule) := (s.map (cost p)).sum

def matchId (g : Game) := (min g.home g.away, max g.home g.away)
def teams := List.range 24
def allPairs := teams.flatMap fun i =>
  (teams.filter (fun j => decide (i < j))).map (fun j => (i,j))

def playing (s : Schedule) (r : Nat) :=
  (s.filter fun g => g.slot == r).flatMap fun g => [g.home, g.away]

def inBounds (g : Game) : Prop :=
  g.home < 24 ∧ g.away < 24 ∧ g.home ≠ g.away ∧ g.slot < 23

instance (g : Game) : Decidable (inBounds g) := by
  unfold inBounds
  infer_instance

def Legal (s : Schedule) : Prop :=
  (∀ g ∈ s, inBounds g) ∧
  (s.map matchId).Perm allPairs ∧
  (∀ r : Nat, r < 23 → (playing s r).Perm teams)

def beforePair (a b : Nat × Nat) : Bool :=
  Nat.ble (a.1 * 24 + a.2) (b.1 * 24 + b.2)

def put {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: put le x ys

def arrange {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | y :: ys => put le y (arrange le ys)

theorem put_perm {α : Type} (le : α → α → Bool) (x : α) (l : List α) :
    (x :: l).Perm (put le x l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)

theorem arrange_perm {α : Type} (le : α → α → Bool) (l : List α) :
    l.Perm (arrange le l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (List.Perm.cons y ih).trans (put_perm le y _)

def gamesOK (s : Schedule) := s.all (fun g => decide (inBounds g))
def pairsOK (s : Schedule) := arrange beforePair (s.map matchId) == allPairs
def roundsOK (s : Schedule) := (List.range 23).all fun r =>
  arrange Nat.ble (playing s r) == teams

theorem sound (s : Schedule) (fg : gamesOK s = true)
    (fp : pairsOK s = true) (fr : roundsOK s = true) : Legal s := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    exact of_decide_eq_true ((List.all_eq_true.mp fg) g hg)
  · have h := arrange_perm beforePair (s.map matchId)
    rw [eq_of_beq fp] at h
    exact h
  · intro r hr
    have h := arrange_perm Nat.ble (playing s r)
    have e : arrange Nat.ble (playing s r) == teams :=
      (List.all_eq_true.mp fr) r (List.mem_range.mpr hr)
    rw [eq_of_beq e] at h
    exact h
