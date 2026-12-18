/-
A verified replay checker for explicit move lists (milestone M2).
Configurations are stored in a binary tree `CT`; `run` replays a list of moves, checking the rules;
`run_sound` shows that a successful replay is a `Reach`.
-/
import Cup.Defs

namespace Cup

/-- Concrete configurations: a binary tree of stack sizes. -/
inductive CT where
  | nil : CT
  | node : ℕ → CT → CT → CT

namespace CT

/-- The number of cups on vertex `p`. -/
def get : CT → V → ℕ
  | nil, _ => 0
  | node n _ _, [] => n
  | node _ l _, false :: p => l.get p
  | node _ _ r, true :: p => r.get p

/-- Overwrite the number of cups on vertex `p` (no effect outside the tree). -/
def set : CT → V → ℕ → CT
  | nil, _, _ => nil
  | node _ l r, [], x => node x l r
  | node n l r, false :: p, x => node n (l.set p x) r
  | node n l r, true :: p, x => node n l (r.set p x)

/-- One cup on every vertex of `T_h`. -/
def full : ℕ → CT
  | 0 => node 1 nil nil
  | h + 1 => node 1 (full h) (full h)

/-- `t` has exactly the shape of `T_h`. -/
def Full : ℕ → CT → Prop
  | 0, node _ nil nil => True
  | h + 1, node _ l r => Full h l ∧ Full h r
  | _, _ => False

theorem full_Full (h : ℕ) : Full h (full h) := by
  induction h with
  | zero => simp [full, Full]
  | succ h ih => exact ⟨ih, ih⟩

theorem full_get (h : ℕ) : (full h).get = init h := by
  induction h with
  | zero =>
    funext p
    match p with
    | [] => simp [full, get, init]
    | false :: q => simp [full, get, init]
    | true :: q => simp [full, get, init]
  | succ h ih =>
    funext p
    match p with
    | [] => simp [full, get, init]
    | false :: q => simp [full, get, ih, init]
    | true :: q => simp [full, get, ih, init]

theorem Full.set {h : ℕ} {t : CT} (ht : Full h t) (p : V) (x : ℕ) : Full h (t.set p x) := by
  induction h generalizing t p with
  | zero =>
    match t, ht with
    | node n nil nil, _ =>
      match p with
      | [] => simp [CT.set, Full]
      | false :: q => simp [CT.set, Full]
      | true :: q => simp [CT.set, Full]
  | succ h ih =>
    match t, ht with
    | node n l r, ⟨hl, hr⟩ =>
      match p with
      | [] => exact ⟨hl, hr⟩
      | false :: q => exact ⟨ih hl q, hr⟩
      | true :: q => exact ⟨hl, ih hr q⟩

theorem Full.get_eq_zero {h : ℕ} {t : CT} (ht : Full h t) (p : V) (hp : h < p.length) : t.get p = 0 := by
  induction h generalizing t p with
  | zero =>
    match t, ht with
    | node n nil nil, _ =>
      match p with
      | [] => simp at hp
      | false :: q => simp [get]
      | true :: q => simp [get]
  | succ h ih =>
    match t, ht with
    | node n l r, ⟨hl, hr⟩ =>
      match p with
      | [] => simp at hp
      | false :: q => exact ih hl q (by simpa using hp)
      | true :: q => exact ih hr q (by simpa using hp)

theorem Full.get_set {h : ℕ} {t : CT} (ht : Full h t) (p : V) (hp : p.length ≤ h) (x : ℕ) :
    (t.set p x).get = upd t.get p x := by
  induction h generalizing t p with
  | zero =>
    match t, ht with
    | node n nil nil, _ =>
      match p with
      | [] =>
        funext q
        match q with
        | [] => simp [CT.set, get, upd]
        | false :: q => simp [CT.set, get, upd]
        | true :: q => simp [CT.set, get, upd]
      | _ :: q => simp at hp
  | succ h ih =>
    match t, ht with
    | node n l r, ⟨hl, hr⟩ =>
      match p with
      | [] =>
        funext q
        match q with
        | [] => simp [CT.set, get, upd]
        | false :: q => simp [CT.set, get, upd]
        | true :: q => simp [CT.set, get, upd]
      | false :: p =>
        have := ih hl p (by simpa using hp)
        funext q
        match q with
        | [] => simp [CT.set, get, upd]
        | false :: q => simp [CT.set, get, upd, this]
        | true :: q => simp [CT.set, get, upd]
      | true :: p =>
        have := ih hr p (by simpa using hp)
        funext q
        match q with
        | [] => simp [CT.set, get, upd]
        | false :: q => simp [CT.set, get, upd]
        | true :: q => simp [CT.set, get, upd, this]

/-- One move `u → v`, checked against the rules: source and target non-empty, distance = size of the stack. -/
def mv (t : CT) (u v : V) : Option CT :=
  if t.get u != 0 && t.get v != 0 && dist u v == t.get u then
    some ((t.set u 0).set v (t.get u + t.get v))
  else none

/-- Replay a list of moves. -/
def run : CT → List (V × V) → Option CT
  | t, [] => some t
  | t, m :: ms =>
    match mv t m.1 m.2 with
    | some t' => run t' ms
    | none => none

theorem mv_sound {h : ℕ} {t t' : CT} (ht : Full h t) {u v : V} (hm : mv t u v = some t') :
    Full h t' ∧ Step h t.get t'.get := by
  unfold mv at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hu : u.length ≤ h := by
      by_contra hcon
      exact h1 (ht.get_eq_zero u (by omega))
    have hv : v.length ≤ h := by
      by_contra hcon
      exact h2 (ht.get_eq_zero v (by omega))
    have huv : u ≠ v := by
      rintro rfl
      rw [dist_self] at h3
      exact h1 h3.symm
    injection hm with hm
    subst hm
    refine ⟨(ht.set u 0).set v _, ?_⟩
    have e : (((t.set u 0).set v (t.get u + t.get v)).get) = move t.get u v := by
      rw [Full.get_set (ht.set u 0) v hv, Full.get_set ht u hu]
      funext q
      unfold upd move
      by_cases e1 : q = u
      · subst e1; simp [huv]
      · by_cases e2 : q = v
        · simp [e2]
          intro e3; exact absurd e3.symm huv
        · simp [e1, e2]
    rw [e]
    exact Step.mk _ u v hu hv h1 h2 h3
  · exact absurd hm (by simp)

theorem run_sound {h : ℕ} {t t' : CT} (ht : Full h t) {ms : List (V × V)} (hr : run t ms = some t') :
    Full h t' ∧ Reach h t.get t'.get := by
  induction ms generalizing t with
  | nil =>
    simp only [run, Option.some.injEq] at hr
    subst hr
    exact ⟨ht, Relation.ReflTransGen.refl⟩
  | cons m ms ih =>
    unfold run at hr
    split at hr
    · rename_i t1 h1
      obtain ⟨hf, hs⟩ := mv_sound ht h1
      obtain ⟨hf', hr'⟩ := ih hf hr
      exact ⟨hf', Relation.ReflTransGen.head hs hr'⟩
    · exact absurd hr (by simp)

/-- All vertices of the tree are empty. -/
def allZero : CT → Bool
  | nil => true
  | node n l r => n == 0 && l.allZero && r.allZero

theorem allZero_get {t : CT} (ht : t.allZero = true) (p : V) : t.get p = 0 := by
  induction t generalizing p with
  | nil => simp [get]
  | node n l r ihl ihr =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    match p with
    | [] => simpa [get] using h1
    | false :: q => simpa [get] using ihl h2 q
    | true :: q => simpa [get] using ihr h3 q

/-- All `2^(h+1) - 1` cups are on the root. -/
def isSolved (h : ℕ) : CT → Bool
  | nil => false
  | node n l r => n == 2 ^ (h + 1) - 1 && l.allZero && r.allZero

theorem isSolved_get {h : ℕ} {t : CT} (ht : isSolved h t = true) : t.get = solved h [] := by
  match t with
  | nil => simp [isSolved] at ht
  | node n l r =>
    simp only [isSolved, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    funext p
    match p with
    | [] => simp [get, solved, h1]
    | false :: q => simpa [get, solved] using allZero_get h2 q
    | true :: q => simpa [get, solved] using allZero_get h3 q

end CT

/-- The checker for an explicit root solution of `T_h`. -/
def checkDirect (h : ℕ) (ms : List (V × V)) : Bool :=
  match CT.run (CT.full h) ms with
  | some t => CT.isSolved h t
  | none => false

/-- Soundness of the checker: a move list accepted by `checkDirect` shows that the root is solvable. -/
theorem checkDirect_sound (h : ℕ) (ms : List (V × V)) (hc : checkDirect h ms = true) : Solvable h [] := by
  unfold checkDirect at hc
  split at hc
  · rename_i t ht
    obtain ⟨_, hr⟩ := CT.run_sound (CT.full_Full h) ht
    rw [CT.full_get, CT.isSolved_get hc] at hr
    exact ⟨Nat.zero_le _, hr⟩
  · exact absurd hc (by simp)

theorem solvable_zero : Solvable 0 [] := by
  refine ⟨le_rfl, ?_⟩
  have : init 0 = solved 0 [] := by
    funext p
    match p with
    | [] => simp [init, solved]
    | _ :: q => simp [init, solved]
  rw [this]
  exact Relation.ReflTransGen.refl

end Cup
