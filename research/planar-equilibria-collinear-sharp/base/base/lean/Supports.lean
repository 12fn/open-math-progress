import Strict

noncomputable section
namespace Cel
variable {J : Type} [Fintype J] [DecidableEq J]

def varT (j : J) : Term J := (Pi.single j 1,0)
def ht (h : ℝ) : Term J := (0,h)

def evHom (u : Slope J) (z : J → Circle1) : Term J →+ D where
  toFun := eval u z
  map_zero' := by
    have eq : liftZ (0 : J → ℤ) = 0 := by ext; simp [liftZ]
    simp [eval,actZ,eq]
  map_add' a b := by
    have add : liftZ (a.1+b.1) = liftZ a.1+liftZ b.1 := by ext; simp [liftZ]
    apply Prod.ext
    · simp only [eval,Prod.fst_add,Prod.snd_add,add,map_add]; ring
    · simp [eval,actZ,add_smul,Finset.sum_add_distrib]

lemma evVar (u : Slope J) (z : J → Circle1) (j : J) :
    evHom u z (varT j) = (u ((Pi.basisFun ℝ J) j),z j) := by
  have eq : liftZ (Pi.single j 1) = (Pi.basisFun ℝ J) j := by
    ext i
    by_cases e : i = j <;> simp [liftZ,Pi.basisFun_apply,e]
  change eval u z (varT j) = _
  simp [eval,varT,eq,actZ,Pi.single_apply,ite_smul]

omit [DecidableEq J] in
lemma evHt (u : Slope J) (z : J → Circle1) (h : ℝ) :
    evHom u z (ht h) = r h := by
  have eq : liftZ (0 : J → ℤ) = 0 := by ext; simp [liftZ]
  change eval u z (ht h) = _
  simp [eval,ht,eq,actZ,r]

structure Row (J : Type) where
  K : Type
  inst : Fintype K
  ne : Nonempty K
  vec : K → Term J

attribute [instance] Row.inst Row.ne

def triple (a b c : Term J) : Row J := ⟨Fin 3,inferInstance,inferInstance,![a,b,c]⟩
def force {I : Type} [Fintype I] (x : Term J) (f : I → Term J) : Row J :=
  ⟨Menu I,inferInstance,inferInstance,fun m => match m with
    | none => 0
    | some none => x
    | some (some i) => f i⟩

def scores (u : Slope J) (z : J → Circle1) (R : Row J) : R.K → D :=
  fun k => evHom u z (R.vec k)

omit [DecidableEq J] in
lemma scores_triple (u : Slope J) (z : J → Circle1) (a b c : Term J) :
    scores u z (triple a b c) = three (evHom u z a) (evHom u z b) (evHom u z c) := by
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

omit [DecidableEq J] in
lemma scores_force {I : Type} [Fintype I] (u : Slope J) (z : J → Circle1)
    (x : Term J) (f : I → Term J) :
    scores u z (force x f) = menu (evHom u z x) (fun i => evHom u z (f i)) := by
  funext i
  change Menu I at i
  rcases i with _|(_|i)
  · exact map_zero (evHom u z)
  · rfl
  · rfl

abbrev Axes (I : Type) := I ⊕ I ⊕ I
variable {I : Type} [LinearOrder I] [OrderTop I] [Fintype I]

def va (i : I) : Term (Axes I) := varT (.inl i)
def vb (i : I) : Term (Axes I) := varT (.inr (.inl i))
def vw (i : I) : Term (Axes I) := varT (.inr (.inr i))

-- Integer exponent vectors with one height per term. Distance
-- exponents are multiplied by 'scale' in the support below.
def system (H : Heights I) : Axes I → Row (Axes I)
  | .inl i => if i = ⊤ then force (va ⊤) (fun k => ht H.T + va k + 3 • vw k)
      else triple (ht (H.c i)) (va ⊤) (va i)
  | .inr (.inl i) => if i = ⊤ then force (vb ⊤)
      (fun k => ht (H.T + 2*H.h k) + vb k + 3 • vw k)
      else triple (ht (H.c i)) (vb ⊤) (vb i)
  | .inr (.inr i) => triple 0 (va i + vw i) (vb i + ht (H.h i) + vw i)

def terms (H : Heights I) := fun i => (system H i).vec
def scale : Axes I → ℝ
  | .inr (.inr _) => 2
  | _ => 1

def pt (u : Slope (Axes I)) (z : Axes I → Circle1) : Point I :=
  ⟨evHom u z (va ⊤),evHom u z (vb ⊤),
    fun i => evHom u z (va i),fun i => evHom u z (vb i),fun i => evHom u z (vw i)⟩

variable (H : Heights I) (u : Slope (Axes I)) (z : Axes I → Circle1)

lemma fits_good (h : Fits (terms H) u z) : Good H (pt u z) := by
  change ∀ j, Tie (scores u z (system H j)) at h
  constructor
  · intro i
    rw [link]; split
    · subst i; rfl
    have e := h (.inl i)
    rw [system,if_neg ‹i ≠ ⊤›,scores_triple,evHt] at e
    exact tie_tri e
  · intro i
    rw [link]; split
    · subst i; rfl
    have e := h (.inr (.inl i))
    rw [system,if_neg ‹i ≠ ⊤›,scores_triple,evHt] at e
    exact tie_tri e
  · intro i
    have e := h (.inr (.inr i))
    simp only [system,scores_triple,map_zero,map_add,evHt] at e
    exact tie_tri e
  · have e := h (.inl ⊤)
    rw [system,if_pos rfl] at e
    simp only [scores_force,map_add,map_nsmul,evHt] at e
    exact tie_many e
  · have e := h (.inr (.inl ⊤))
    rw [system,if_pos rfl] at e
    simp only [scores_force,map_add,map_nsmul,evHt] at e
    exact tie_many e

lemma good_sharp (h : Good H (pt u z)) (j : Axes I) : Sharp (scores u z (system H j)) := by
  have s := h.strict
  rcases j with i|i|i
  · by_cases p : i = ⊤
    · rw [system,if_pos p]
      simp only [scores_force,map_add,map_nsmul,evHt]
      exact s.2.1
    rw [system,if_neg p,scores_triple,evHt]
    exact ((s.1 i).1 ‹i ≠ ⊤›).1
  · by_cases p : i = ⊤
    · rw [system,if_pos p]
      simp only [scores_force,map_add,map_nsmul,evHt]
      exact s.2.2
    rw [system,if_neg p,scores_triple,evHt]
    exact ((s.1 i).1 ‹i ≠ ⊤›).2
  simp only [system,scores_triple,map_zero,map_add,evHt]
  exact (s.1 i).2

end Cel
