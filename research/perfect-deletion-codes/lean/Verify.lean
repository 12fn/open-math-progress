import Std

abbrev Word := List Nat
abbrev Pair := Nat × Nat

def pairs : Word → List Pair
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

theorem mem_pairs (p : Pair) (w : Word) :
    p ∈ pairs w ↔ [p.1,p.2].Sublist w := by
  rcases p with ⟨a,b⟩
  induction w with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, List.mem_append, ih, List.sublist_cons_iff]
    simp [List.singleton_sublist, eq_comm, or_comm, and_comm, and_assoc]

def ball (w : Word) := (pairs w).eraseDups
def square (q : Nat) := (List.range q).flatMap fun x => (List.range q).map (x,·)

theorem square_mem (q : Nat) (p : Pair) :
    p ∈ square q ↔ p.1 < q ∧ p.2 < q := by
  rcases p with ⟨a,b⟩
  simp [square]

theorem square_unique (q : Nat) : (square q).Nodup := by
  unfold square List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact List.nodup_range.imp (by simp)
  · apply List.nodup_range.imp
    intro x y h a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [h]

def Perfect (n q m : Nat) (C : List Word) : Prop :=
  C.length = m ∧ C.Nodup ∧
  (∀ w ∈ C, w.length = n ∧ ∀ a ∈ w, a < q) ∧
  (∀ p : Pair, p.1 < q → p.2 < q → ∃ w ∈ C, [p.1,p.2].Sublist w) ∧
  C.Pairwise (fun u v => ∀ p : Pair, [p.1,p.2].Sublist u → ¬ [p.1,p.2].Sublist v)

def bucket (q k : Nat) (p : Pair) : Bool := !(p.1*q + p.2).testBit k

def radix (q : Nat) : Nat → List Pair → List Pair
  | 0, l => l
  | k+1, l =>
    radix q k (l.filter (bucket q k)) ++ radix q k (l.filter fun a => !bucket q k a)

theorem radix_perm (q k : Nat) (l : List Pair) : (radix q k l).Perm l := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [radix]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm (bucket q k) l)
def check (n q m : Nat) (C : List Word) : Bool :=
  C.length == m &&
  C.all (fun w => w.length == n && w.all (fun x => decide (x < q)) && !(pairs w).isEmpty) &&
  (radix q ((q*q).log2+1) (C.flatMap ball) == square q)

theorem sound {n q m : Nat} {C : List Word} (h : check n q m C = true) :
    Perfect n q m C := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hm,hw⟩,he⟩ := h
  have hp := (radix_perm q ((q*q).log2+1) (C.flatMap ball)).symm
  rw [he] at hp
  have hn := hp.nodup_iff.mpr (square_unique q)
  have hd := (List.pairwise_flatMap.mp hn).2
  refine ⟨hm, ?_, fun w h => (hw w h).1, ?_, ?_⟩
  · apply hd.imp_of_mem
    intro a b ha _ hab eq
    subst b
    have he := (hw a ha).2
    cases hpa : pairs a with
    | nil => simp [hpa] at he
    | cons x xs =>
      have hx : x ∈ ball a := by simp [ball,hpa]
      exact hab x hx x hx rfl
  · intro p x y
    obtain ⟨w,hc,hp'⟩ := List.mem_flatMap.mp (hp.mem_iff.mpr ((square_mem q p).mpr ⟨x,y⟩))
    exact ⟨w,hc,(mem_pairs p w).mp (List.mem_eraseDups.mp hp')⟩
  · apply hd.imp
    intro a b hab p x y
    exact hab p (List.mem_eraseDups.mpr ((mem_pairs p a).mpr x))
      p (List.mem_eraseDups.mpr ((mem_pairs p b).mpr y)) rfl
