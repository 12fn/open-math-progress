import Mathlib.Data.List.Permutation
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Range

namespace Cdr

abbrev Word := List ℤ

def identity (n : ℕ) : Word := (List.range' 1 n).map Int.ofNat
def Valid (n : ℕ) (w : Word) : Prop :=
  (w.map Int.natAbs).Perm (List.range' 1 n)

def rc (w : Word) : Word := w.reverse.map (fun x => -x)

@[simp] theorem rc_rc (w : Word) : rc (rc w) = w := by
  simp [rc]

theorem rc_cons (x : ℤ) (w : Word) : rc (x :: w) = rc w ++ [-x] := by
  simp [rc]

theorem rc_end (w : Word) (x : ℤ) : rc (w ++ [x]) = -x :: rc w := by
  simp [rc]

-- Upper bounds on k are automatic on valid words.
def Right (x y : ℤ) : Prop :=
  ∃ k : ℤ, 0 < k ∧ (x = k ∧ y = -(k+1) ∨ x = -(k+1) ∧ y = k)

def Left (x y : ℤ) : Prop :=
  ∃ k : ℤ, 0 < k ∧ (x = -k ∧ y = k+1 ∨ x = k+1 ∧ y = -k)

def Joined (a b : ℤ) : Prop :=
  ∃ k : ℤ, 0 < k ∧ (a = k ∧ b = k+1 ∨ a = -(k+1) ∧ b = -k)

theorem right_join (x y : ℤ) : Right x y ↔ Joined x (-y) := by
  unfold Right Joined
  apply exists_congr
  intro k
  omega

theorem left_join (x y : ℤ) : Left x y ↔ Joined (-x) y := by
  unfold Left Joined
  apply exists_congr
  intro k
  omega

inductive Step : Word → Word → Prop where
  | right (l m r : Word) (x y : ℤ) (h : Right x y) :
      Step (l ++ [x] ++ (m ++ [y]) ++ r) (l ++ [x] ++ rc (m ++ [y]) ++ r)
  | left (l m r : Word) (x y : ℤ) (h : Left x y) :
      Step (l ++ (x :: m) ++ y :: r) (l ++ rc (x :: m) ++ y :: r)

-- Undo v u starts at v and splits an adjacency, obtaining u.
inductive Undo : Word → Word → Prop where
  | afterGap (l m r : Word) (a b : ℤ) (h : Joined a b) :
      Undo (l ++ [a] ++ (b :: m) ++ r) (l ++ [a] ++ rc (b :: m) ++ r)
  | beforeGap (l m r : Word) (a b : ℤ) (h : Joined a b) :
      Undo (l ++ (m ++ [a]) ++ b :: r) (l ++ rc (m ++ [a]) ++ b :: r)

theorem step_iff_undo {u v : Word} : Step u v ↔ Undo v u := by
  constructor
  · intro h
    cases h with
    | right l m r x y h =>
      simpa only [rc_end, rc_cons, rc_rc, Int.neg_neg] using
        Undo.afterGap l (rc m) r x (-y) ((right_join x y).mp h)
    | left l m r x y h =>
      simpa only [rc_cons, rc_end, rc_rc, Int.neg_neg] using
        Undo.beforeGap l (rc m) r (-x) y ((left_join x y).mp h)
  · intro h
    cases h with
    | afterGap l m r a b h =>
      have hp : Right a (-b) := (right_join _ _).mpr (by simpa using h)
      simpa only [rc_cons, rc_end, rc_rc, Int.neg_neg] using
        Step.right l (rc m) r a (-b) hp
    | beforeGap l m r a b h =>
      have hp : Left (-a) b := (left_join _ _).mpr (by simpa using h)
      simpa only [rc_cons, rc_end, rc_rc, Int.neg_neg] using
        Step.left l (rc m) r (-a) b hp

theorem valid_id (n : ℕ) : Valid n (identity n) := by
  simp [Valid, identity, Function.comp_def]

theorem rc_perm (l m r : Word) :
    ((l ++ rc m ++ r).map Int.natAbs).Perm ((l ++ m ++ r).map Int.natAbs) := by
  simp only [List.map_append, rc, List.map_map, Function.comp_def, Int.natAbs_neg,
    List.map_reverse]
  exact ((List.reverse_perm _).append_left _).append_right _

theorem step_valid {u v : Word} (h : Step u v) (n : ℕ) : Valid n u ↔ Valid n v := by
  have hp : (v.map Int.natAbs).Perm (u.map Int.natAbs) := by
    cases h with
    | right l m r x y _ => exact rc_perm (l ++ [x]) (m ++ [y]) r
    | left l m r x y _ => exact rc_perm l (x :: m) (y :: r)
  exact ⟨fun hu => hp.trans hu, fun hv => hp.symm.trans hv⟩

inductive Sortable (n : ℕ) : Word → Prop where
  | done : Sortable n (identity n)
  | move {u v : Word} : Step u v → Sortable n v → Sortable n u

theorem sortable_valid {n : ℕ} {w : Word} (h : Sortable n w) : Valid n w := by
  induction h with
  | done => exact valid_id n
  | move s _ ih => exact (step_valid s n).mpr ih

def preds (B : Set Word) : Set Word := {u | ∃ v ∈ B, Undo v u}

-- R is the reached set. P is the subset still pending expansion.
-- A batch B can be any nonempty subset of P, e.g. one unsigned row.
inductive Run (n : ℕ) : Set Word → Set Word → Prop where
  | start : Run n {identity n} {identity n}
  | batch {R P B : Set Word} (h : Run n R P) (sub : B ⊆ P) (ne : B.Nonempty) :
      Run n (R ∪ preds B) ((P \ B) ∪ (preds B \ R))

structure Correct (n : ℕ) (R P : Set Word) : Prop where
  seed : identity n ∈ R
  pending : P ⊆ R
  sound : ∀ u ∈ R, Sortable n u
  closed : ∀ v ∈ R, v ∉ P → ∀ u, Undo v u → u ∈ R

theorem invariant {n : ℕ} {R P : Set Word} (h : Run n R P) : Correct n R P := by
  induction h with
  | start =>
    refine ⟨rfl, fun _ hu => hu, ?_, ?_⟩
    · rintro u (hu : u = identity n)
      exact hu.symm ▸ Sortable.done
    · intro v hv hn
      exact (hn hv).elim
  | @batch R P B _ sub _ ih =>
    refine ⟨Or.inl ih.seed, ?_, ?_, ?_⟩
    · rintro u (hu|hu)
      · exact Or.inl (ih.pending hu.1)
      · exact Or.inr hu.1
    · rintro u (old|⟨v,hv,s⟩)
      · exact ih.sound u old
      · exact .move (step_iff_undo.mpr s) (ih.sound v (ih.pending (sub hv)))
    · intro v hv hn u s
      by_cases old : v ∈ R
      · by_cases member : v ∈ B
        · exact Or.inr ⟨v,member,s⟩
        · have prev : v ∉ P := fun hp => hn (Or.inl ⟨hp, member⟩)
          exact Or.inl (ih.closed v old prev u s)
      · exact (hn (Or.inr ⟨Or.resolve_left hv old,old⟩)).elim

theorem terminal {n : ℕ} {R : Set Word} (run : Run n R ∅) (u : Word) :
    u ∈ R ↔ Valid n u ∧ Sortable n u := by
  have inv := invariant run
  constructor
  · intro hu
    exact ⟨sortable_valid (inv.sound u hu), inv.sound u hu⟩
  · rintro ⟨hvalid, hu⟩
    clear hvalid
    induction hu with
    | done => exact inv.seed
    | @move x y s _ ih =>
      exact inv.closed y ih (by simp) x (step_iff_undo.mp s)

def signs : List ℕ → List Word
  | [] => [[]]
  | a :: as => (signs as).map (Int.ofNat a :: ·) ++ (signs as).map (-Int.ofNat a :: ·)

theorem signed_copy (w : Word) : w ∈ signs (w.map Int.natAbs) := by
  induction w with
  | nil => simp [signs]
  | cons a as ih =>
    rw [List.map_cons, signs, List.mem_append]
    rcases Int.natAbs_eq a with h|h
    · exact Or.inl (List.mem_map.mpr ⟨as,ih,congrArg (· :: as) h.symm⟩)
    · exact Or.inr (List.mem_map.mpr ⟨as,ih,congrArg (· :: as) h.symm⟩)

def space (n : ℕ) : Set Word := {w | Valid n w}

theorem finite_space (n : ℕ) : (space n).Finite := by
  apply (List.finite_toSet ((List.range' 1 n).permutations.flatMap signs)).subset
  intro w hw
  exact List.mem_flatMap.mpr ⟨w.map Int.natAbs,List.mem_permutations.mpr hw,signed_copy w⟩

-- Count valid states which have not yet been expanded, including unseen ones.
noncomputable def fuel (n : ℕ) (R P : Set Word) := (space n \ (R \ P)).ncard

theorem drops {n : ℕ} {R P B : Set Word} (h : Run n R P) (sub : B ⊆ P)
    (ne : B.Nonempty) :
    fuel n (R ∪ preds B) ((P \ B) ∪ (preds B \ R)) < fuel n R P := by
  apply Set.ncard_lt_ncard _ ((finite_space n).subset Set.sdiff_subset)
  have inv := invariant h
  constructor
  · rintro u ⟨valid, fresh⟩
    refine ⟨valid, ?_⟩
    rintro ⟨old, notPending⟩
    apply fresh
    refine ⟨Or.inl old, ?_⟩
    rintro (pending|new)
    · exact notPending pending.1
    · exact new.2 old
  · rintro incl
    obtain ⟨w, hw⟩ := ne
    have p := sub hw
    have r := inv.pending p
    have s : w ∈ space n \ (R \ P) :=
      ⟨sortable_valid (inv.sound w r), fun hp => hp.2 p⟩
    apply (incl s).2
    refine ⟨Or.inl r, ?_⟩
    rintro (unexpanded|new)
    · exact unexpanded.2 hw
    · exact new.2 r

theorem completion {n : ℕ} {R P : Set Word} (h : Run n R P) :
    ∃ T, Run n T ∅ := by
  rcases Set.eq_empty_or_nonempty P with he|hne
  · exact ⟨R, he ▸ h⟩
  · have progress := drops h (Set.Subset.refl P) hne
    exact completion (h.batch (Set.Subset.refl P) hne)
termination_by fuel n R P
decreasing_by exact progress

theorem result (n : ℕ) :
    ∃ T, Run n T ∅ ∧ ∀ w, w ∈ T ↔ Valid n w ∧ Sortable n w := by
  obtain ⟨T,h⟩ := completion (Run.start (n := n))
  exact ⟨T,h,terminal h⟩

#print axioms step_iff_undo
#print axioms drops
#print axioms terminal
#print axioms result

-- A separate, local certificate can be justified by strict progress.
def link (x y : ℤ) : ℕ := if x + 1 = y then 1 else 0

def bonds : Word → ℕ
  | [] | [_] => 0
  | x :: y :: xs => link x y + bonds (y :: xs)

theorem bound (w : Word) : bonds w ≤ w.length := by
  induction w with
  | nil => simp [bonds]
  | cons x l ih =>
    cases l with
    | nil => simp [bonds]
    | cons a l =>
      rw [bonds, List.length_cons]
      unfold link
      split <;> omega

theorem cut (l r : Word) (x y : ℤ) :
    bonds ((l ++ [x]) ++ y :: r) = bonds (l ++ [x]) + link x y + bonds (y :: r) := by
  induction l with
  | nil => simp [bonds]
  | cons a t ih =>
    cases t with
    | nil => simp [bonds, Nat.add_assoc]
    | cons b t =>
      simp only [List.cons_append, bonds] at ih ⊢
      omega

theorem lower (l r : Word) : bonds l + bonds r ≤ bonds (l ++ r) := by
  induction l with
  | nil => simp [bonds]
  | cons a t ih =>
    cases t with
    | nil =>
      cases r with
      | nil => simp [bonds]
      | cons b r => simp [bonds]
    | cons b t =>
      simp only [List.cons_append, bonds] at ih ⊢
      omega

theorem split_at (l r : Word) (x : ℤ) (h : x+1 ∉ r) :
    bonds ((l ++ [x]) ++ r) = bonds (l ++ [x]) + bonds r := by
  cases r with
  | nil => simp [bonds]
  | cons y r =>
    rw [cut]
    have hxy : x+1 ≠ y := fun e => h (e.symm ▸ List.mem_cons_self)
    simp [link, hxy]

theorem bonds_rc (w : Word) : bonds (rc w) = bonds w := by
  induction w with
  | nil => simp [rc]
  | cons a l ih =>
    cases l with
    | nil => simp [rc,bonds]
    | cons b l =>
      have eq : link (-b) (-a) = link a b := by
        unfold link
        split <;> split <;> omega
      rw [rc_cons, rc_cons, show [-a] = -a :: [] from rfl, cut, eq, ← rc_cons, ih, bonds]
      change bonds (b :: l) + link a b + 0 = link a b + bonds (b :: l)
      omega

theorem right_increase (l m r : Word) (x y : ℤ) (pair : Right x y)
    (nd : ((l ++ [x] ++ (m ++ [y]) ++ r).map Int.natAbs).Nodup) :
    bonds (l ++ [x] ++ (m ++ [y]) ++ r) < bonds (l ++ [x] ++ rc (m ++ [y]) ++ r) := by
  obtain ⟨k,hk,hp⟩ := pair
  have xy : x+1 = -y := by omega
  have yx : y+1 = -x := by omega
  have miss₁ : x+1 ∉ m ++ [y] := by
    rw [xy]
    rw [List.map_append] at nd
    have h := nd.of_append_left
    rw [List.map_append] at h
    have h' := h.of_append_right
    rw [List.map_append] at h'
    intro hmem
    rcases List.mem_append.mp hmem with e|e
    · have he := List.mem_map_of_mem (f := Int.natAbs) e
      rw [Int.natAbs_neg] at he
      exact List.disjoint_left.mp h'.disjoint he (by simp)
    · simp only [List.mem_singleton] at e
      omega
  have miss₂ : y+1 ∉ r := by
    rw [yx]
    rw [List.map_append] at nd
    intro hmem
    have he := List.mem_map_of_mem (f := Int.natAbs) hmem
    rw [Int.natAbs_neg] at he
    exact List.disjoint_left.mp nd.disjoint (List.mem_map_of_mem (by simp)) he
  have first : bonds (l ++ [x] ++ (m ++ [y]) ++ r) =
      bonds (l ++ [x]) + bonds (m ++ [y]) + bonds r := by
    rw [← List.append_assoc (l ++ [x]) m [y], split_at _ _ _ miss₂,
        List.append_assoc (l ++ [x]) m [y], split_at _ _ _ miss₁]
  have joined : bonds (l ++ [x] ++ rc (m ++ [y])) =
      bonds (l ++ [x]) + 1 + bonds (m ++ [y]) := by
    rw [← bonds_rc (m ++ [y]), rc_end, cut]
    simp [link,xy]
  have le := lower (l ++ [x] ++ rc (m ++ [y])) r
  omega

theorem rc_append (a b : Word) : rc (a ++ b) = rc b ++ rc a := by
  simp [rc]

theorem increase {n : ℕ} {u v : Word} (valid : Valid n u) (s : Step u v) :
    bonds u < bonds v := by
  have nd : (u.map Int.natAbs).Nodup := valid.nodup_iff.mpr (List.nodup_range' 1)
  cases s with
  | right l m r x y hp => exact right_increase l m r x y hp nd
  | left l m r x y hp =>
    have pair : Right (-y) (-x) := by
      obtain ⟨k,hk,hp⟩ := hp
      exact ⟨k,hk,by omega⟩
    have nd' : ((rc (l ++ (x :: m) ++ y :: r)).map Int.natAbs).Nodup := by
      simpa only [rc,List.map_map,Function.comp_def,Int.natAbs_neg,List.map_reverse,List.nodup_reverse] using nd
    rw [rc_append, rc_append, rc_cons, rc_cons, ← List.append_assoc (rc r ++ [-y])] at nd'
    have progress := right_increase (rc r) (rc m) (rc l) (-y) (-x) pair nd'
    rw [← bonds_rc (l ++ (x :: m) ++ y :: r),
        ← bonds_rc (l ++ rc (x :: m) ++ y :: r)]
    simp only [rc_append, rc_cons, rc_rc, List.append_assoc, Int.neg_neg] at progress ⊢
    exact progress

def Local (n : ℕ) (mark : Word → Prop) : Prop :=
  ∀ w, Valid n w → (mark w ↔ w = identity n ∨ ∃ v, Step w v ∧ mark v)

theorem local_sound {n : ℕ} {mark : Word → Prop} (h : Local n mark) (w : Word)
    (valid : Valid n w) (hw : mark w) : Sortable n w := by
  rcases (h w valid).mp hw with e|⟨v,s,hv⟩
  · exact e.symm ▸ Sortable.done
  · have inc := increase valid s
    have val := (step_valid s n).mp valid
    have length : v.length = n := by simpa using val.length_eq
    have cap := bound v
    exact .move s (local_sound h v val hv)
termination_by n - bonds w
decreasing_by omega

theorem local_iff {n : ℕ} {mark : Word → Prop} (h : Local n mark) (w : Word)
    (valid : Valid n w) : mark w ↔ Sortable n w := by
  refine ⟨local_sound h w valid, ?_⟩
  clear valid
  intro hw
  induction hw with
  | done => exact (h _ (valid_id n)).mpr (Or.inl rfl)
  | move s hv ih =>
    exact (h _ (sortable_valid (.move s hv))).mpr (Or.inr ⟨_,s,ih⟩)

#print axioms increase
#print axioms local_iff

end Cdr

namespace Cdr

-- Concrete checks of the interval endpoints, including -1 and -n.
theorem paper_5_2 : Step [3,-1,-2,5,4] [1,-3,-2,5,4] := by
  exact Step.left [] [-1] [5,4] 3 (-2) ⟨2, by decide +kernel⟩

theorem paper_5_12 : Step [2,4,3,5,-1,6] [-5,-3,-4,-2,-1,6] ∧
    Step [-5,-3,-4,-2,-1,6] [1,2,4,3,5,6] := by
  exact ⟨Step.left [] [4,3,5] [6] 2 (-1) ⟨1, by decide +kernel⟩,
    Step.left [] [-3,-4,-2,-1] [] (-5) 6 ⟨5, by decide +kernel⟩⟩

theorem oeis_two : Step [1,-2] [1,2] ∧ Step [-1,2] [1,2] := by
  exact ⟨Step.right [] [] [] 1 (-2) ⟨1, by decide +kernel⟩,
    Step.left [] [] [] (-1) 2 ⟨1, by decide +kernel⟩⟩

#print axioms paper_5_2
#print axioms paper_5_12
#print axioms oeis_two
end Cdr
