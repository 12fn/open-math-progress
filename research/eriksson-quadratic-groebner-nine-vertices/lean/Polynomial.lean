import Finish
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
namespace Nine
open MvPolynomial

/-- The four ordinary exponents in order 00, 01, 10, 11. -/
def counts (T : Shape) (w : Word9) : Fin 4 →₀ ℕ :=
  let a := column T w
  Finsupp.equivFunOnFinite.symm ![a.1.toNat, a.2.1.toNat, a.2.2.1.toNat, a.2.2.2.toNat]

def asInts : (Fin 4 →₀ ℕ) →+ V where
  toFun a := (a 0, a 1, a 2, a 3)
  map_zero' := by simp
  map_add' x y := by simp

theorem asInts_inj : Function.Injective asInts := by
  intro a b eq
  simp [asInts] at eq
  ext i
  fin_cases i <;> simp [eq]

theorem counts_spec (T : Shape) (w : Word9) :
    asInts (counts T w) = column T w := by
  have edge_nn (p c : ℕ) : (0 : V) ≤ edge w p c := by
    unfold edge
    split <;> decide
  have plus_nn {a b : V} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
    ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1,
      add_nonneg ha.2.2.1 hb.2.2.1, add_nonneg ha.2.2.2 hb.2.2.2⟩
  have h : (0 : V) ≤ column T w := by
    dsimp only [column]
    repeat' first | apply plus_nn | apply edge_nn
  have h1 : 0 ≤ (column T w).1 := h.1
  have h2 : 0 ≤ (column T w).2.1 := h.2.1
  have h3 : 0 ≤ (column T w).2.2.1 := h.2.2.1
  have h4 : 0 ≤ (column T w).2.2.2 := h.2.2.2
  simp [asInts, counts, h1, h2, h3, h4]

variable {K : Type*} [Field K]

/-- Eriksson's map into the polynomial ring on four variables. -/
def model (T : Shape) : MvPolynomial Word9 K →+* MvPolynomial (Fin 4) K :=
  eval₂Hom C (fun w => monomial (counts T w) 1)

theorem model_X (T : Shape) (w : Word9) :
    model T (X w : MvPolynomial Word9 K) = monomial (counts T w) 1 :=
  eval₂Hom_X' _ _ _

def includePoly : MvPolynomial (Fin 4) K →+* AddMonoidAlgebra K V :=
  AddMonoidAlgebra.mapDomainRingHom K asInts

theorem include_monomial (d : Fin 4 →₀ ℕ) (k : K) :
    includePoly (monomial d k) = AddMonoidAlgebra.single (asInts d) k :=
  AddMonoidAlgebra.mapDomain_single (f:=asInts) (a:=d) (r:=k)

theorem agrees (T : Shape) :
    includePoly.comp (model T) = phi T (K:=K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    rw [RingHom.comp_apply, model, eval₂Hom_C]
    change includePoly (monomial 0 k) = phi T (monomial 0 k)
    rw [include_monomial, phi_monomial, map_zero, map_zero]
  · intro w
    rw [RingHom.comp_apply, model_X, include_monomial, counts_spec, phi_X]

theorem ker_model (T : Shape) :
    RingHom.ker (model T (K:=K)) = RingHom.ker (phi T (K:=K)) := by
  have inj : Function.Injective (includePoly (K:=K)) :=
    AddMonoidAlgebra.mapDomain_injective asInts_inj
  ext f
  rw [RingHom.mem_ker, RingHom.mem_ker, ← agrees, RingHom.comp_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => inj (by rw [h, map_zero])⟩

/-- Finiteness, generation, degree bound and leading monomial divisibility
for the kernel in the ordinary polynomial formulation. -/
theorem polynomialGB (T : Shape) (K : Type*) [Field K] :
    (basis T K).Finite ∧
    Ideal.span (basis T K) = RingHom.ker (model T (K:=K)) ∧
    (∀ g ∈ basis T K, model T g = 0 ∧ g ≠ 0 ∧ g.totalDegree ≤ 2) ∧
    (∀ f : MvPolynomial Word9 K, model T f = 0 → f ≠ 0 →
      ∃ g ∈ basis T K, (order T).degree g ≤ (order T).degree f) := by
  simp only [← RingHom.mem_ker, ker_model]
  simpa only [QuadraticGB, RingHom.mem_ker] using nine T K

#print axioms counts_spec
#print axioms model_X
#print axioms polynomialGB
end Nine
