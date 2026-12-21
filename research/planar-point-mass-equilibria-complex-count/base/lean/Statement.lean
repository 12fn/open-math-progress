import Theorem

noncomputable section
namespace Cel
open Set

variable {I : Type} [LinearOrder I] [OrderTop I] [Fintype I]

def aVec (i : I) : Axes I → ℝ := Pi.single (.inl i) 1
def bVec (i : I) : Axes I → ℝ := Pi.single (.inr (.inl i)) 1
def wVec (i : I) : Axes I → ℝ := Pi.single (.inr (.inr i)) 1

/-- Exponents in (11) after the permutation taking the pivot to the last index. -/
def paper (I : Type) [LinearOrder I] [OrderTop I] : Axes I → Set (Axes I → ℝ)
  | .inl i => if i = ⊤ then
      insert 0 (insert (aVec ⊤) (range fun j => aVec j + 3 • wVec j))
    else {0, aVec ⊤, aVec i}
  | .inr (.inl i) => if i = ⊤ then
      insert 0 (insert (bVec ⊤) (range fun j => bVec j + 3 • wVec j))
    else {0, bVec ⊤, bVec i}
  | .inr (.inr i) => {0, (2 : ℝ) • (aVec i + wVec i), (2 : ℝ) • (bVec i + wVec i)}

variable {J : Type} [Fintype J] [DecidableEq J]
def projected (d : ℝ) (R : Row J) := range (fun k => d • liftZ (R.vec k).1)

omit [Fintype J] [DecidableEq J] in
lemma triples (d : ℝ) (a b c : Term J) : projected d (triple a b c) =
    {d • liftZ a.1, d • liftZ b.1, d • liftZ c.1} := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    change Fin 3 at k
    fin_cases k
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  rintro (rfl | rfl | rfl)
  · exact ⟨(0:Fin 3),rfl⟩
  · exact ⟨(1:Fin 3),rfl⟩
  · exact ⟨(2:Fin 3),rfl⟩

omit [LinearOrder I] [OrderTop I] [Fintype J] [DecidableEq J] in
lemma forces (a : Term J) (f : I → Term J) : projected 1 (force a f) =
    insert 0 (insert (liftZ a.1) (range fun j => liftZ (f j).1)) := by
  have zero : liftZ (0 : J → ℤ) = 0 := by ext; simp [liftZ]
  unfold projected
  simp only [one_smul]
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    change Menu I at k
    rcases k with _|(_|j)
    · exact .inl zero
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨j,rfl⟩)
  rintro (rfl | rfl | ⟨j,rfl⟩)
  · exact ⟨(none:Menu I),zero⟩
  · exact ⟨(some none:Menu I),rfl⟩
  · exact ⟨(some (some j):Menu I),rfl⟩

lemma paper_eq (H : Heights I) : newton (terms H) scale = paper I := by
  have zero : liftZ (0 : Axes I → ℤ) = 0 := by ext; simp [liftZ]
  have v (j : Axes I) : liftZ (Pi.single j 1) = Pi.single j 1 := by
    funext k; simp [liftZ,Pi.single_apply]
  have add (x y : Axes I → ℤ) : liftZ (x+y) = liftZ x + liftZ y := by
    ext; simp [liftZ]
  have mul (x : Axes I → ℤ) : liftZ (3 • x) = 3 • liftZ x := by
    ext; simp [liftZ]
  have lift3 (p : Term (Axes I)) : liftZ (3 • p).1 = 3 • liftZ p.1 := mul p.1
  funext j
  change projected (scale j) (system H j) = _
  rcases j with i|i|i
  · change projected 1 _ = _
    rw [system,paper]
    split
    · rw [forces]; simp only [Prod.fst_add,zero_add,va,vw,ht,varT,aVec,wVec,add,lift3,v]
    rw [triples]; simp [va,ht,varT,aVec,v,zero]
  · change projected 1 _ = _
    rw [system,paper]
    split
    · rw [forces]; simp only [Prod.fst_add,zero_add,vb,vw,ht,varT,bVec,wVec,add,lift3,v]
    rw [triples]; simp [vb,ht,varT,bVec,v,zero]
  rw [system,scale,paper,triples]
  simp only [Prod.fst_add,Prod.fst_zero,add_zero,smul_zero,va,vb,vw,ht,varT,aVec,bVec,wVec,add,v,zero]

/-- Conjecture 1 with n positive. No lifting data occur in the statement. -/
theorem conjecture_one (n : ℕ) [NeZero n] :
    mv (paper (Fin n)) = (9 * (n:ℝ)^2 + n + 2) * 2^(n-1) := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m =>
    have h := mixed_volume m
    unfold supports at h
    rw [paper_eq] at h
    simpa using h

#print axioms conjecture_one
end Cel
