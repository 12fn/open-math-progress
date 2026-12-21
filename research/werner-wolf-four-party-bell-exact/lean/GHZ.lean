import Operator
namespace Bell
noncomputable section
open Complex Matrix
open scoped ComplexConjugate

abbrev Qubit := Matrix Bool Bool ℂ

def flip (z : ℂ) : Qubit := Matrix.of (fun a b =>
  if a = b then 0 else if a then z else conj z)

lemma dichotomic {z : ℂ} (hz : ‖z‖ = 1) :
    star (flip z) = flip z ∧ flip z * flip z = 1 := by
  constructor
  · ext i j
    cases i <;> cases j <;> simp [flip]
  · ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, flip, Complex.mul_conj, Complex.conj_mul',
        normSq_eq_norm_sq,hz]

def acts (Y : Fin 4 → ℂ) (i : Fin 4) (j : ℕ) :=
  flip (if j=0 then 1 else Y i)

-- 16 times the Bell matrix entry between constant computational basis strings.
def entry (L : List ℤ) (X : Fin 4 → ℕ → Qubit) (a b : Bool) :=
  op L (fun i j => X i j a b)

def ghz (L : List ℤ) (X : Fin 4 → ℕ → Qubit) (t : ℂ) :=
  (entry L X false false + entry L X false true*t + conj t*entry L X true false +
    conj t*entry L X true true*t)/32

private lemma phase (z : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ conj t*z = ↑‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨z/↑‖z‖,?_,?_⟩
  · rw [norm_div,norm_real,Real.norm_eq_abs,abs_norm,div_self hp.ne']
  · rw [map_div₀,conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _
      (ofReal_ne_zero.mpr hp.ne')]

lemma ghz_eval (L : List ℤ) (Y : Fin 4 → ℂ) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ghz L (acts Y) t = ↑(‖phaseOp L Y‖ / 16) := by
  obtain ⟨t,ht,eq⟩ := phase (phaseOp L Y)
  have d (a : Bool) : entry L (acts Y) a a = 0 := by
    simp [entry,op,acts,flip]
  have e : entry L (acts Y) true false = phaseOp L Y := by
    simp [entry,op,phaseOp,acts,flip]
  have f : entry L (acts Y) false true = conj (phaseOp L Y) := by
    simp only [entry,op,phaseOp,acts,flip,of_apply,map_sum,map_mul,map_intCast]
    simp
  have g := congrArg (starRingEnd ℂ) eq
  rw [map_mul, starRingEnd_self_apply,conj_ofReal,mul_comm] at g
  refine ⟨t,ht,?_⟩
  rw [ghz,d,d,e,f,g,eq]
  push_cast
  ring

theorem lower {n : ℕ} {s : ℝ} (h : Optimum (poly n) s) :
    ∃ (Y : Fin 4 → ℂ) (t : ℂ), (∀ i, ‖Y i‖ = 1) ∧ ‖t‖ = 1 ∧
      (∀ i j, star (acts Y i j) = acts Y i j ∧ acts Y i j * acts Y i j = 1) ∧
      ghz (table n) (acts Y) t = ↑s := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,he⟩ := h.2
  let Y : Fin 4 → ℂ := ![u,v,w,z]
  have uy (i : Fin 4) : ‖Y i‖ = 1 := by fin_cases i <;> simp [Y,hu,hv,hw,hz]
  obtain ⟨t,ht,et⟩ := ghz_eval (table n) Y
  refine ⟨Y,t,uy,ht,?_,?_⟩
  · intro i j
    exact dichotomic (by split <;> simp [uy])
  rw [et,scalar _ (by simp [table]),norm_mul]
  apply congrArg Complex.ofReal
  change ‖(2 : ℂ)‖ * ‖poly n u v w z‖ / 16 = s
  norm_num
  linarith
#print axioms lower
end
end Bell
