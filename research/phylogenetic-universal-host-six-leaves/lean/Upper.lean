import Branches
import Matrix
import Mathlib.Data.Fintype.Basic

namespace Upper
open Dir Branch
abbrev Centre := Dir → Branch
def rest (t : Centre) (i : Dir) :=
  fork (t (cycle i)) (t (cycle (cycle i)))

def Valid (t : Centre) :=
  ∀ i, simple (t i) ∧ Disjoint (tips (t i)) (tips (rest t i)) ∧
    tips (t i) ∪ tips (rest t i) = Finset.univ

-- Look only for the two types of common labelled restrictions used here.
def Witness (t s : Centre) :=
  (∃ i j k, distinct i j k ∧ 2 ≤ n (t A) (s i) ∧ 2 ≤ n (t B) (s j) ∧ 2 ≤ n (t C) (s k)) ∨
  (∃ i j, Common (t i) (rest s j) ∧ Common (rest t i) (s j))

theorem splitCount {t : Centre} (v : Valid t) (x : Branch) (i : Dir) :
    n x (t i) + n x (rest t i) = (tips x).card := by
  have hd := (v i).2.1
  have he := (v i).2.2
  unfold n
  rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,he,Finset.inter_univ]
  exact hd.mono Finset.inter_subset_right Finset.inter_subset_right

theorem total {t : Centre} (v : Valid t) (x : Branch) :
    n x (t A) + n x (t B) + n x (t C) = (tips x).card := by
  have h := splitCount v x A
  have hd : Disjoint (tips (t B)) (tips (t C)) :=
    (v B).2.1.mono_right (Finset.subset_union_left (s₂:=tips (t A)))
  simp only [rest,cycle,n,tips,Finset.inter_union_distrib_left] at h
  rw [Finset.card_union_of_disjoint
    (hd.mono (Finset.inter_subset_right (s₁:=tips x)) Finset.inter_subset_right)] at h
  exact (Nat.add_assoc _ _ _).trans h

def Big (z : Branch) :=
  ∃ x y, z = fork x y ∧ 3 ≤ (tips x).card ∧ 3 ≤ (tips y).card

theorem almost {t : Centre} (v : Valid t) (x y : Branch) (i : Dir)
    (h : n (fork x y) (t i) ≤ 1) (a : 3 ≤ (tips x).card) (b : 3 ≤ (tips y).card)
    (c : 6 ≤ (tips (fork x y)).card) : Common (fork x y) (rest t i) := by
  have hx := splitCount v x i
  have hy := splitCount v y i
  have hz := splitCount v (fork x y) i
  have h1 : n x (t i) ≤ n (fork x y) (t i) :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_left (by exact fun _ a => a))
  have h2 : n y (t i) ≤ n (fork x y) (t i) :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_right (by exact fun _ a => a))
  have h3 : n (fork x y) (rest t i) ≤ n x (rest t i) + n y (rest t i) := by
    simp only [n,tips,Finset.union_inter_distrib_right]
    apply Finset.card_union_le
  apply twoColour <;> omega

def row (t s : Centre) (i : Dir) : Row := fun j => n (t i) (s j)
theorem cut {t s : Centre} (v : Valid s) (i : Dir)
    (h : Big (t i)) (ht : simple (t i)) (sz : 6 ≤ (tips (t i)).card)
    (g : Win (row t s i) (row t s (cycle i)) (row t s (cycle (cycle i)))) :
    Witness t s := by
  right
  obtain ⟨x,y,e,a,b⟩ := h
  unfold Win Easy Hard at g
  simp only [row,e] at g
  rw [e] at ht sz
  rcases g with ⟨j,hj,p⟩ | ⟨j,hj,p,q⟩
  · refine ⟨i,j,e.symm ▸ almost v x y j hj a b sz, twoColour _ _ _ p.1 p.2.1 p.2.2⟩
  have hx := splitCount v x j
  have hy := splitCount v y j
  have lx := le_fork x (s (cycle j)) (s (cycle (cycle j)))
  have ly := le_fork y (s (cycle j)) (s (cycle (cycle j)))
  have hxy : n x (s j) + n y (s j) = 1 := by
    simp only [n, tips, Finset.union_inter_distrib_right] at hj
    unfold n
    rw [← Finset.card_union_of_disjoint]
    · exact hj
    · exact ht.2.2.mono Finset.inter_subset_left Finset.inter_subset_left
  unfold rest at hx hy
  have alt : (2 ≤ n x (s (cycle j)) ∧ 1 ≤ n y (s j)) ∨
          (2 ≤ n y (s (cycle j)) ∧ 1 ≤ n x (s j)) ∨
          (2 ≤ n x (s (cycle (cycle j))) ∧ 1 ≤ n y (s j)) ∨
          (2 ≤ n y (s (cycle (cycle j))) ∧ 1 ≤ n x (s j)) := by omega
  have r : cycle (cycle (cycle j)) = j := by cases j <;> rfl
  rcases alt with o|o|o|o
  · refine ⟨i,cycle (cycle j),?_,twoColour _ _ _ q.1 q.2.1 q.2.2⟩
    rw [e,rest,r]
    exact cross (.inr (.inl o))
  · refine ⟨i,cycle (cycle j),?_,twoColour _ _ _ q.1 q.2.1 q.2.2⟩
    rw [e,rest,r]
    exact cross (.inr (.inr (.inr o)))
  · refine ⟨i,cycle j,?_,twoColour _ _ _ p.1 p.2.1 p.2.2⟩
    rw [e,rest,r]
    exact cross (.inl o)
  · refine ⟨i,cycle j,?_,twoColour _ _ _ p.1 p.2.1 p.2.2⟩
    rw [e,rest,r]
    exact cross (.inr (.inr (.inl o)))

def host : Centre
  | A => fork (fork (leaf 0) (fork (leaf 1) (leaf 2))) (fork (leaf 3) (fork (leaf 4) (leaf 5)))
  | B => fork (fork (leaf 6) (fork (leaf 7) (leaf 8))) (fork (leaf 9) (fork (leaf 10) (leaf 11)))
  | C => fork (fork (leaf 12) (fork (leaf 13) (leaf 14)))
      (fork (fork (leaf 15) (leaf 16)) (fork (leaf 17) (leaf 18)))

theorem hostValid : Valid host := by
  intro i
  cases i <;> simp only [host, simple, rest, cycle] <;> decide +kernel

theorem hostBig (i : Dir) : Big (host i) := by
  cases i <;> exact ⟨_,_,rfl,by decide +kernel,by decide +kernel⟩

theorem order19 (s : Centre) (v : Valid s)
    (cap : ∀ i, (tips (s i)).card ≤ 9) : Witness host s := by
  have cs : ∀ i, Bounded (row host s A i + row host s B i + row host s C i) := by
    intro i
    have g := total hostValid (s i)
    have lo := Finset.card_pos.mpr (nonempty_tips (s i))
    have hi := cap i
    unfold row n
    rw [Finset.inter_comm, Finset.inter_comm (tips (host B)), Finset.inter_comm (tips (host C))]
    unfold n at g
    rw [g]
    exact ⟨lo,hi⟩
  have sum (i : Dir) : row host s i A + row host s i B + row host s i C = (tips (host i)).card :=
    total v (host i)
  have win (i : Dir) := cut (t:=host) v i (hostBig i) (hostValid i).1
    (by cases i <;> decide +kernel)
  rcases matrix _ _ _ ((sum A).trans (by decide +kernel))
    ((sum B).trans (by decide +kernel)) ((sum C).trans (by decide +kernel)) cs with g|g|g|g
  · exact .inl g
  · exact win A g
  · exact win B g
  · exact win C g

#print axioms hostValid
#print axioms order19
end Upper
