import Finite
import Case6
import Case7
import Case8
import Case9

namespace Diversity

def Optimum (n s : Nat) :=
  (∃ D, Valid (List.range n) D ∧ CD (List.range n) D ∧ Abundant (List.range n) D s) ∧
  (∀ X : Names, X.Nodup → n ≤ X.length →
    ∀ D, Valid X D → CD X D → ¬Abundant X D (s+1))

private theorem combine {n s : Nat} {D : Domain} (hn : 6 ≤ n)
    (cert : EmptyTable n (s+1))
    (w : Valid (List.range n) D ∧ CD (List.range n) D ∧ Abundant (List.range n) D s) :
    Optimum n s :=
  ⟨⟨D,w⟩,fun _ nd big _ v cd =>
    exclude (obstruction_of_empty cert) hn (Nat.succ_pos _) nd big v cd⟩

theorem exactEight (e : EmptyTable 8 42) : Optimum 8 41 :=
  combine (by decide) e witness8

theorem exactNine (e : EmptyTable 9 40) : Optimum 9 39 :=
  combine (by decide) e witness9

theorem exactSix (e : EmptyTable 6 46) : Optimum 6 45 :=
  combine (by decide) e witness6

theorem exactSeven (e : EmptyTable 7 43) : Optimum 7 42 :=
  combine (by decide) e witness7

theorem exclusions (e : EmptyTable 8 42) (f : EmptyTable 9 40)
    {X : Names} {D : Domain} (nd : X.Nodup) (v : Valid X D) (cd : CD X D) :
    (8 ≤ X.length → ¬Abundant X D 42) ∧
    (9 ≤ X.length → ¬Abundant X D 40 ∧ ¬Abundant X D 41) :=
  cutoffs (obstruction_of_empty e) (obstruction_of_empty f) nd v cd

#print axioms exactEight
#print axioms exactNine
#print axioms exactSix
#print axioms exactSeven
#print axioms exclusions
end Diversity
