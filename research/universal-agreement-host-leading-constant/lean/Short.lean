import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
namespace Hosts.Short
open Finset

/-- Full binary trees. At applications leaves have distinct labels. -/
inductive Tree (α : Type) where
  | tip (x : α)
  | fork (l r : Tree α)

open Hosts.Short.Tree
variable {α : Type} [DecidableEq α]

def height : Tree α → ℕ
  | tip _ => 0
  | fork l r => max (height l) (height r) + 1

def tips : Tree α → Finset α
  | tip x => {x}
  | fork l r => tips l ∪ tips r

/-- The sides of some fork, in either orientation. -/
inductive Cut : Tree α → Finset α → Finset α → Prop where
  | here (l r) : Cut (fork l r) (tips l) (tips r)
  | left {l r x y} : Cut l x y → Cut (fork l r) x y
  | right {l r x y} : Cut r x y → Cut (fork l r) x y
  | flip {s x y} : Cut s x y → Cut s y x

/-- Witness a rooted comb by repeatedly peeling one common label at
forks facing the same way. The active set is restricted to both continuing
sides, so all subsequent labels lie there. -/
inductive Common (S V : Tree α) : Finset α → ℕ → Prop where
  | start {A} (x : α) : x ∈ A → Common S V A 1
  | step {A X Y U W B r} (z : α) :
      Cut S X Y → Cut V U W → z ∈ A → z ∈ Y → z ∈ W →
      B ⊆ A → B ⊆ X → B ⊆ U → Common S V B r → Common S V A (r+1)

lemma count (A X Y : Finset α) (sub : A ⊆ X ∪ Y) :
    A.card ≤ (A ∩ X).card + (A ∩ Y).card := by
  calc
    A.card = (A ∩ (X ∪ Y)).card := by rw [inter_eq_left.mpr sub]
    _ ≤ _ := by rw [inter_union_distrib_left]; exact card_union_le _ _

lemma forkBound (A : Finset α) (k : ℕ) (S : Tree α)
    (small : ∀ X Y, Cut S X Y → (A ∩ X).card ≤ k ∨ (A ∩ Y).card ≤ k) :
    (A ∩ tips S).card ≤ height S * k + 1 := by
  induction S with
  | tip x =>
    have h := card_le_card (inter_subset_right (s₁ := A) (s₂ := ({x} : Finset α)))
    simpa [tips,height] using h
  | fork l r il ir =>
    have ll := il (fun X Y c => small X Y (.left c))
    have rr := ir (fun X Y c => small X Y (.right c))
    have hl := Nat.mul_le_mul_right k (le_max_left (height l) (height r))
    have hr := Nat.mul_le_mul_right k (le_max_right (height l) (height r))
    simp only [tips,height,inter_union_distrib_left,Nat.add_mul,one_mul]
    apply (card_union_le _ _).trans
    rcases small _ _ (.here l r) with p|p <;> omega

lemma findCut {A : Finset α} {k : ℕ} {S : Tree α}
    (sub : A ⊆ tips S) (big : height S * k + 1 < A.card) :
    ∃ X Y, Cut S X Y ∧ k < (A ∩ X).card ∧ k < (A ∩ Y).card := by
  by_contra! bad
  have h := forkBound A k S (by
    intro X Y c
    exact or_iff_not_imp_left.mpr (fun p => bad X Y c (by omega)))
  rw [inter_eq_left.mpr sub] at h
  omega

lemma coverCut {A : Finset α} {S : Tree α} (sub : A ⊆ tips S) (big : 1 < A.card) :
    ∃ U W, Cut S U W ∧ A ⊆ U ∪ W ∧ (A ∩ U).Nonempty ∧ (A ∩ W).Nonempty := by
  induction S with
  | tip x => have h := card_le_card sub; simp [tips] at h; omega
  | fork l r il ir =>
    rw [tips] at sub
    by_cases u : (A ∩ tips l).Nonempty
    · by_cases w : (A ∩ tips r).Nonempty
      · exact ⟨_,_,.here l r,sub,u,w⟩
      have sl : A ⊆ tips l := fun a ha =>
        (mem_union.mp (sub ha)).resolve_right (fun h => w ⟨a,mem_inter.mpr ⟨ha,h⟩⟩)
      obtain ⟨x,y,c,h⟩ := il sl
      exact ⟨x,y,.left c,h⟩
    have sr : A ⊆ tips r := fun a ha =>
      (mem_union.mp (sub ha)).resolve_left (fun h => u ⟨a,mem_inter.mpr ⟨ha,h⟩⟩)
    obtain ⟨x,y,c,h⟩ := ir sr
    exact ⟨x,y,.right c,h⟩

def Simple (S : Tree α) := ∀ X Y, Cut S X Y → Disjoint X Y

/-- If the hypothesis on smaller active sets gives r leaves, the two
forks give r+1. No height bound on V is needed. -/
lemma addOne {S V : Tree α} (simple : Simple S) (A : Finset α)
    (s : A ⊆ tips S) (v : A ⊆ tips V) {n r : ℕ}
    (big : height S * (2*n) + 1 < A.card)
    (ih : ∀ B ⊆ A, n < B.card → Common S V B r) :
    Common S V A (r+1) := by
  obtain ⟨X,Y,c,px,py⟩ := findCut s big
  let E := (A ∩ X) ∪ (A ∩ Y)
  have es : E ⊆ A := union_subset inter_subset_left inter_subset_left
  have sizable : 1 < E.card := by
    have dis : Disjoint (A ∩ X) (A ∩ Y) :=
      (simple X Y c).mono inter_subset_right inter_subset_right
    unfold E
    rw [card_union_of_disjoint dis]
    omega
  obtain ⟨U,W,d,cov,eu,ew⟩ := coverCut (es.trans v) sizable
  have pick (U W : Finset α) (d : Cut V U W) (cov : E ⊆ U ∪ W)
      (ew : (E ∩ W).Nonempty) (large : n < ((A ∩ X) ∩ U).card) :
      Common S V A (r+1) := by
    by_cases other : ((A ∩ Y) ∩ W).Nonempty
    · obtain ⟨z,hz⟩ := other
      obtain ⟨ha,hw⟩ := mem_inter.mp hz
      have sub : (A ∩ X) ∩ U ⊆ A := inter_subset_left.trans inter_subset_left
      exact .step z c d (mem_inter.mp ha).1 (mem_inter.mp ha).2 hw
        sub (inter_subset_left.trans inter_subset_right) inter_subset_right (ih _ sub large)
    have yu : A ∩ Y ⊆ U := by
      intro a ha
      exact (mem_union.mp (cov (mem_union_right _ ha))).resolve_right
        (fun hw => other ⟨a, mem_inter.mpr ⟨ha,hw⟩⟩)
    obtain ⟨z,hz⟩ := ew
    obtain ⟨he,hw⟩ := mem_inter.mp hz
    have hx := (mem_union.mp he).resolve_right (fun p => other ⟨z,mem_inter.mpr ⟨p,hw⟩⟩)
    exact .step z c.flip d (mem_inter.mp hx).1 (mem_inter.mp hx).2 hw
      inter_subset_left inter_subset_right yu (ih _ inter_subset_left (by omega))
  have sz := count (A ∩ X) U W (Subset.trans subset_union_left cov)
  by_cases bigU : n < ((A ∩ X) ∩ U).card
  · exact pick U W d cov ew bigU
  exact pick W U d.flip (by rwa [union_comm]) eu (by omega)

/-- Contrapositive of (4), with a rooted comb as agreement witness. -/
theorem shortTree {S V : Tree α} (simple : Simple S) (t : ℕ)
    (ht : 1 ≤ t) (bound : height S ≤ t) (p : ℕ) (A : Finset α)
    (s : A ⊆ tips S) (v : A ⊆ tips V) (big : (4*t)^p < A.card) :
    Common S V A (p+2) := by
  induction p generalizing A with
  | zero =>
    apply addOne simple A s v (n := 0) (r := 1) (by simpa using big)
    intro B _ h
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact .start x hx
  | succ p ih =>
    apply addOne simple A s v (n := (4*t)^p)
    · rw [pow_succ] at big
      have pos : 0 < (4*t)^p := Nat.pow_pos (by omega)
      have e := Nat.mul_le_mul_right (2*(4*t)^p) bound
      have f : 1 ≤ t * (4*t)^p := Nat.mul_pos ht pos
      nlinarith
    · intro B sub h
      exact ih B (sub.trans s) (sub.trans v) h

#print axioms Hosts.Short.shortTree
end Hosts.Short
