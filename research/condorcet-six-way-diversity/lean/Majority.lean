import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card

namespace Diversity

abbrev Names := List Nat
abbrev Rank := Nat → Nat
abbrev Domain := List Rank

def Valid (X : Names) (D : Domain) : Prop :=
  ∀ w ∈ D, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → w x ≠ w y

def votes (P : Domain) (x y : Nat) := P.countP fun w => decide (w x < w y)

def Wins (P : Domain) (x y : Nat) := P.length < 2 * votes P x y

def CD (X : Names) (D : Domain) : Prop :=
  ∀ P : Domain, P ⊆ D → P.length % 2 = 1 →
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Wins P x y → Wins P y z → Wins P x z

def Chain (D : Domain) (x y z : Nat) : Prop :=
  ∃ w ∈ D, w x < w y ∧ w y < w z

def Free (X : Names) (D : Domain) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Chain D x y z → Chain D y z x → Chain D z x y → False

variable {X : Names} {D P : Domain} {x y z : Nat}

theorem no_rotations (h : CD X D) : Free X D := by
  rintro x hx y hy z hz ⟨u,hu,a,b⟩ ⟨v,hv,c,d⟩ ⟨w,hw,e,f⟩
  have g := h [u,v,w] (by simp [List.subset_def, hu,hv,hw]) (by simp) x hx y hy z hz
  simp only [Wins, votes, List.length_cons, List.length_nil, List.countP_cons,
    List.countP_nil, decide_eq_true_eq] at g
  split_ifs at g <;> omega

private theorem joint (a : Wins P x y) (b : Wins P y z) (inc : P ⊆ D) :
    Chain D x y z := by
  by_contra no
  have aux : ∀ Q : Domain, Q ⊆ D → votes Q x y + votes Q y z ≤ Q.length := by
    intro Q
    induction Q with
    | nil => simp [votes]
    | cons w Q ih =>
      intro sub
      have small := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have bad : ¬(w x < w y ∧ w y < w z) := fun h => no ⟨w,sub (by simp),h⟩
      simp only [votes, List.countP_cons, decide_eq_true_eq, List.length_cons] at small ⊢
      split_ifs <;> omega
  have := aux P inc
  unfold Wins at *
  omega

private theorem total (v : Valid X D) (inc : P ⊆ D) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) : votes P x y + votes P y x = P.length := by
  induction P with
  | nil => simp [votes]
  | cons w P ih =>
    have prev := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
    have diff := v w (inc (by simp)) x hx y hy ne
    simp only [votes, List.countP_cons, decide_eq_true_eq, List.length_cons] at prev ⊢
    split_ifs <;> omega

theorem transitive (v : Valid X D) (h : Free X D) : CD X D := by
  intro P inc odd x hx y hy z hz a b
  have first := joint a b inc
  have ne : z ≠ x := by
    obtain ⟨w,_,i,j⟩ := first
    intro eq
    rw [eq] at j
    omega
  by_contra no
  have c : Wins P z x := by
    have := total v inc hz hx ne
    unfold Wins at *
    omega
  exact h x hx y hy z hz first (joint b c inc) (joint c a inc)

def view (S : Names) (w : Rank) : List (List Bool) :=
  S.map fun x => S.map fun y => decide (w x < w y)

def Rich (S : Names) (D : Domain) (s : Nat) : Prop :=
  ∃ L : Domain, L ⊆ D ∧ s ≤ L.length ∧ (L.map (view S)).Nodup

def Abundant (X : Names) (D : Domain) (s : Nat) : Prop :=
  ∀ S : Names, S ⊆ X → S.Nodup → S.length = 6 → Rich S D s

theorem view_eq {S : Names} {u v : Rank} :
    view S u = view S v ↔ ∀ x ∈ S, ∀ y ∈ S, decide (u x < u y) = decide (v x < v y) := by
  simp only [view, List.map_inj_left]

theorem rich_mono {S T : Names} {s : Nat} (inc : S ⊆ T) (h : Rich S D s) :
    Rich T D s := by
  obtain ⟨L,sub,big,good⟩ := h
  refine ⟨L,sub,big,?_⟩
  simp only [List.Nodup, List.pairwise_map] at good ⊢
  exact good.imp fun {a b} ne eq =>
    ne (view_eq.mpr fun x hx y hy => view_eq.mp eq x (inc hx) y (inc hy))

end Diversity
