import Obstruction

noncomputable section
namespace Eriksson
open MvPolynomial

/-- The exponent map definition equals substitution over the ground field. -/
theorem substitution {W : Type} (f : W → V) (K : Type*) [Field K] :
    model f (K:=K) = eval₂Hom C (fun i => monomial (encode (f i)) 1) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [eval₂Hom_C]
    change model f (monomial 0 r) = monomial 0 r
    rw [model_monomial]
    simp
  · intro i
    rw [model_X, eval₂Hom_X']

/-- The variable set after identification. -/
abbrev Columns (t : Tree) := Set.range (col t)

def Both (K : Type*) [Field K] (t : Tree) (d : ℕ) :=
  Needs K (col t) d ∧ Needs K (fun c : Columns t => c.val) d

theorem handleBound {t : Tree} {d : ℕ} (hd : 3 ≤ d) (ht : Delay t (2*d-4) (d-1))
    (hb : HasB (handle t) d) (K : Type*) [Field K] :
    Both K (handle t) d := by
  obtain ⟨a,ha⟩ := hasA t
  obtain ⟨b,hb⟩ := hb
  let z := solid false (handle t)
  have hz : (col (handle t) z).2 = (0,0,0) := by simp [z]
  have hE : 0 < edges (handle t) := by simp [handle,edges]
  constructor
  · exact obstruction K hd hE (fun i => (counts (handle t) i).1)
      (slopeHandle hd ht) ha hb hz
  · let g := fun c : Columns (handle t) => c.val
    let label (i : Word (handle t)) : Columns (handle t) := ⟨col _ i,i,rfl⟩
    refine obstruction (f:=g) K hd hE ?_ ?_ (a:=label a) (b:=label b) (z:=label z) ha hb hz
    · rintro ⟨_,i,rfl⟩
      exact (counts (handle t) i).1
    · rintro ⟨_,i,rfl⟩
      exact slopeHandle hd ht i

/-- Eriksson's two conjectures fail on this full tree with 18 edges. -/
theorem nineteen (K : Type*) [Field K] :
    edges smallTree = 18 ∧ Both K smallTree 3 :=
  ⟨rfl, handleBound (t:=perfect 3) (by decide) (delayPerfect (by decide) _) smallB K⟩

/-- In both presentations every generating set has a member of degree at
least d, for each d ≥ 3 and every field. -/
theorem everyDegree (d : ℕ) (hd : 3 ≤ d) (K : Type*) [Field K] :
    Both K (family d) d :=
  handleBound (t:=middle (2*d) (d-1)) hd
    (delayMiddle (by omega) _) (familyB d hd) K

#print axioms substitution
#print axioms nineteen
#print axioms everyDegree
end Eriksson
