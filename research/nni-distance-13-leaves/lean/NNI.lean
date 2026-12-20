import Std

namespace NNI

-- The leaf numbered zero outside this term is implicit.
inductive Tree where
  | tip : Nat → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

open Tree

def paint (c : Nat → Nat) : Tree → Tree
  | tip i => tip (c i)
  | fork a b => fork (paint c a) (paint c b)

-- Recording swaps at cost zero implements the unordered convention.
inductive Move : Tree → Tree → Nat → Prop where
  | swap (a b) : Move (fork a b) (fork b a) 0
  | turn (a b t) : Move (fork (fork a b) t) (fork a (fork b t)) 1
  | back (a b t) : Move (fork a (fork b t)) (fork (fork a b) t) 1
  | left {x y n} (t) : Move x y n → Move (fork x t) (fork y t) n
  | right {x y n} (t) : Move x y n → Move (fork t x) (fork t y) n

inductive Walk : Tree → Tree → Nat → Prop where
  | nil (x) : Walk x x 0
  | cons {x y z i j} : Move x y i → Walk y z j → Walk x z (i+j)

variable {x y z : Tree} {i j : Nat}

theorem Walk.append (p : Walk x y i) (q : Walk y z j) : Walk x z (i+j) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => rw [Nat.add_assoc]; exact .cons h (ih q)

theorem Move.single (m : Move x y i) : Walk x y i :=
  .cons m (.nil _)

theorem Move.rev (m : Move x y i) : Move y x i := by
  induction m with
  | swap => exact .swap _ _
  | turn => exact .back _ _ _
  | back => exact .turn _ _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem Walk.rev (p : Walk x y i) : Walk y x i := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => rw [Nat.add_comm]; exact ih.append h.rev.single

theorem Walk.left (w : Walk x y i) (t : Tree) : Walk (fork x t) (fork y t) i := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (.left t h) ih

theorem Move.map (c : Nat → Nat) (m : Move x y i) :
    Move (paint c x) (paint c y) i := by
  induction m with
  | swap => exact .swap _ _
  | turn => exact .turn _ _ _
  | back => exact .back _ _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem Walk.map (c : Nat → Nat) (w : Walk x y i) :
    Walk (paint c x) (paint c y) i := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.map c) ih

theorem Move.lift (c : Nat → Nat) (h : Move x y i) :
    ∀ a, paint c a = x → ∃ b, paint c b = y ∧ Move a b i := by
  induction h with
  | swap =>
    intro a ha
    cases a with
    | tip => simp [paint] at ha
    | fork s t => simp [paint] at ha; exact ⟨fork t s, by simp [paint, ha], .swap _ _⟩
  | turn =>
    intro a ha
    cases a with
    | tip => simp [paint] at ha
    | fork s t =>
      cases s with
      | tip => simp [paint] at ha
      | fork u v =>
        simp [paint] at ha
        exact ⟨fork u (fork v t), by simp [paint, ha], .turn _ _ _⟩
  | back =>
    intro a ha
    cases a with
    | tip => simp [paint] at ha
    | fork s t =>
      cases t with
      | tip => simp [paint] at ha
      | fork u v =>
        simp [paint] at ha
        exact ⟨fork (fork s u) v, by simp [paint, ha], .back _ _ _⟩
  | left _ _ ih =>
    intro a ha
    cases a with
    | tip => simp [paint] at ha
    | fork s t =>
      simp [paint] at ha
      obtain ⟨b,hb,m⟩ := ih s ha.1
      exact ⟨fork b t, by simp [paint, hb, ha], .left t m⟩
  | right _ _ ih =>
    intro a ha
    cases a with
    | tip => simp [paint] at ha
    | fork s t =>
      simp [paint] at ha
      obtain ⟨b,hb,m⟩ := ih t ha.2
      exact ⟨fork s b, by simp [paint, hb, ha], .right s m⟩

theorem Walk.lift (c : Nat → Nat) (w : Walk x y i) :
    ∀ a, paint c a = x → ∃ b, paint c b = y ∧ Walk a b i := by
  induction w with
  | nil => exact fun a ha => ⟨a,ha,.nil _⟩
  | cons m _ ih =>
    intro a ha
    obtain ⟨b,hb,step⟩ := m.lift c a ha
    obtain ⟨d,hd,p⟩ := ih b hb
    exact ⟨d,hd,.cons step p⟩

-- Rigidity is only needed within the connected component of the target.
theorem quotient (c : Nat → Nat)
    (rigid : ∀ b n, Walk y b n → paint c b = paint c x → Walk x b 0) :
    Walk (paint c x) (paint c y) i ↔ Walk x y i := by
  constructor
  · intro p
    obtain ⟨b,hb,q⟩ := p.rev.lift c y rfl
    simpa using (rigid b i q hb).append q.rev
  · exact Walk.map c

def Potential (f : Tree → Nat) : Prop :=
  ∀ {a b n}, Move a b n → f b ≤ f a + n

theorem bound {f : Tree → Nat} (hf : Potential f) (w : Walk x y i) :
    f y ≤ f x + i := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons h _ ih => have := hf h; omega

-- Local certificate principle on an arbitrary graph (on actual classes).
section
variable {V : Type} (E : V → V → Prop)
inductive Path : V → V → Nat → Prop where
  | nil (a) : Path a a 0
  | step {a b t n} : E a b → Path b t n → Path a t (n+1)

theorem bellman (d : V → Nat) (s : V) (zero : ∀ a, d a = 0 ↔ a = s)
    (lip : ∀ a b, E a b → d a ≤ d b + 1)
    (desc : ∀ a, 0 < d a → ∃ b, E a b ∧ d a = d b + 1) (a : V) :
    Path E a s (d a) ∧ ∀ n, Path E a s n → d a ≤ n := by
  constructor
  · generalize h : d a = n
    induction n generalizing a with
    | zero => rw [(zero a).mp h]; exact .nil _
    | succ n ih =>
      obtain ⟨b,e,hb⟩ := desc a (by omega)
      exact .step e (ih b (by omega))
  · intro n p
    have hs := (zero s).mpr rfl
    induction p with
    | nil => omega
    | step h _ ih => have := lip _ _ h; specialize ih zero hs; omega
end

end NNI

namespace NNI
open Tree
-- Four local forms used by the concrete witness.
theorem inside {x y t : Tree} (p : Walk x y 1) :
    Walk (fork x t) (fork y t) 1 := p.left t

theorem other {x y t : Tree} (p : Walk x y 1) :
    Walk (fork t x) (fork y t) 1 :=
  (Move.swap t x).single.append (p.left t)

theorem twist {a b t : Tree} : Walk (fork (fork a b) t) (fork a (fork b t)) 1 :=
  (Move.turn a b t).single

theorem cross {a b t : Tree} : Walk (fork (fork a b) t) (fork b (fork a t)) 1 :=
  (Move.left t (Move.swap a b)).single.append twist

theorem flip {a b y : Tree} (p : Walk (fork a b) y 1) : Walk (fork b a) y 1 :=
  (Move.swap b a).single.append p

def leaves : Tree → List Nat
  | tip x => [x]
  | fork a b => leaves a ++ leaves b

theorem conserved (h : Walk x y i) : (leaves x).Perm (leaves y) := by
  have basic : ∀ {a b n}, Move a b n → (leaves a).Perm (leaves b) := by
    intro a b n m
    induction m with
    | swap => exact List.perm_append_comm
    | turn => simp [leaves, List.append_assoc]
    | back => simp [leaves, List.append_assoc]
    | left _ _ ih => exact ih.append_right _
    | right _ _ ih => exact ih.append_left _
  induction h with
  | nil => exact .refl _
  | cons m _ ih => exact (basic m).trans ih

end NNI
#print axioms NNI.quotient
#print axioms NNI.bellman
#print axioms NNI.conserved

namespace NNI
open Tree

theorem Walk.right (w : Walk x y i) (t : Tree) : Walk (fork t x) (fork t y) i := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (.right t h) ih

inductive Safe (c : Nat → Nat) : Tree → Prop where
  | single (a) (uniq : ∀ i, c i = c a → i = a) : Safe c (tip a)
  | cherry (a b) (eq : c b = c a) (pair : ∀ i, c i = c a → i = a ∨ i = b) :
      Safe c (fork (tip a) (tip b))
  | join {a b} (l : Safe c a) (r : Safe c b) : Safe c (fork a b)

theorem Safe.rigid {c : Nat → Nat} {s : Tree} (h : Safe c s) :
    ∀ t, (leaves t).Nodup → paint c t = paint c s → Walk s t 0 := by
  induction h with
  | single a uniq =>
    intro t _ e
    cases t with
    | fork => contradiction
    | tip i =>
      simp only [paint, Tree.tip.injEq] at e
      rw [uniq i e]
      exact .nil _
  | cherry a b eq pair =>
    intro t nd e
    cases t with
    | tip => contradiction
    | fork u v =>
      cases u <;> cases v <;> simp [paint, eq] at e
      rename_i x y
      simp [leaves] at nd
      rcases pair x e.1 with h|h <;> rcases pair y e.2 with g|g <;>
        rw [h,g] <;> first | exact .nil _ | exact (Move.swap _ _).single | omega
  | join _ _ ih₁ ih₂ =>
    intro t nd e
    cases t with
    | tip => contradiction
    | fork u v =>
      simp [paint] at e
      rw [leaves] at nd
      have l := ih₁ u (List.pairwise_append.mp nd).1 e.1
      have r := ih₂ v (List.pairwise_append.mp nd).2.1 e.2
      exact (l.left _).append (r.right _)

theorem Safe.exact {c : Nat → Nat} {s t : Tree} (h : Safe c s) (nd : (leaves t).Nodup) (k) :
    Walk (paint c s) (paint c t) k ↔ Walk s t k := by
  apply quotient
  intro b n p e
  exact h.rigid b ((conserved p).nodup_iff.mp nd) e
end NNI
#print axioms NNI.Safe.exact

namespace NNI

theorem leaves_paint (c : Nat → Nat) (t : Tree) :
    leaves (paint c t) = (leaves t).map c := by
  induction t with
  | tip => rfl
  | fork a b l r => simp [paint, leaves, l, r]

-- Certificate on coloured syntax, without needing to choose canonical
-- representatives in the statement. A Walk of cost 1 includes free swaps.
structure Certified (r : Tree) (d : Tree → Nat) : Prop where
  origin : d r = 0
  lip : Potential d
  zero : ∀ y, (leaves r).Perm (leaves y) → d y = 0 → Walk r y 0
  descent : ∀ y, (leaves r).Perm (leaves y) → 0 < d y →
    ∃ z, Walk y z 1 ∧ d y = d z + 1

theorem Certified.reach {r y : Tree} {d : Tree → Nat} (h : Certified r d)
    (ok : (leaves r).Perm (leaves y)) : Walk r y (d y) := by
  generalize e : d y = k
  induction k generalizing y with
  | zero => exact h.zero y ok e
  | succ k ih =>
    obtain ⟨z, p, hz⟩ := h.descent y ok (by omega)
    have smaller := ih (ok.trans (conserved p)) (by omega)
    exact smaller.append p.rev

theorem labelled_distance {c : Nat → Nat} {s t : Tree} {d : Tree → Nat}
    (src : Safe c s) (nd : (leaves t).Nodup) (ok : (leaves s).Perm (leaves t))
    (cert : Certified (paint c s) d) :
    Walk s t (d (paint c t)) ∧ ∀ k, Walk s t k → d (paint c t) ≤ k := by
  constructor
  · apply (src.exact nd _).mp
    apply cert.reach
    rw [leaves_paint, leaves_paint]
    exact ok.map c
  · intro k w
    simpa [cert.origin] using bound cert.lip (w.map c)

end NNI
#print axioms NNI.labelled_distance
