import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

open Polynomial Finset
noncomputable section
namespace Projection
variable {K : Type*} [Field K] [CharZero K] {q L : ℕ}

abbrev Index (q L : ℕ) := Fin q → Fin L
abbrev Term (q L : ℕ) := Index q L × Fin L × Fin L

def total (a : Index q L) := ∑ i, (a i).val

-- The V-derivative multiplier in the coefficient of V^(-1-a).
def residueFactor (K : Type*) [Field K] (a b : Index q L) : K :=
  ∏ i, (descPochhammer K (b i).val).eval
    (((b i).val : K) - 1 - (a i).val)

theorem residue_self (a : Index q L) : residueFactor K a a ≠ 0 := by
  unfold residueFactor
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [Ne, descPochhammer_eval_eq_ascPochhammer, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k,lt,eq⟩
  have h : (k : K) = (a i).val := eq.trans (by ring)
  exact lt.ne (Nat.cast_injective h)

omit [CharZero K] in
theorem residue_off {a b : Index q L} (hne : b ≠ a) (h : total a ≤ total b) :
    residueFactor K a b = 0 := by
  have ex : ∃ i, (a i).val < (b i).val := by
    by_contra! hle
    have ex' : ∃ i, (b i).val < (a i).val := by
      by_contra! hge
      exact hne (funext fun i => Fin.ext (le_antisymm (hle i) (hge i)))
    obtain ⟨i,hi⟩ := ex'
    exact h.not_gt (sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ i,hi⟩)
  obtain ⟨i,hi⟩ := ex
  unfold residueFactor
  apply prod_eq_zero (mem_univ i)
  rw [descPochhammer_eval_eq_ascPochhammer, ascPochhammer_eval_eq_zero_iff]
  exact ⟨(a i).val,hi,by ring⟩

def fallingSum (g : Fin L → K) : K[X] :=
  ∑ j, C (g j) * descPochhammer K j.val

omit [CharZero K] in
theorem falling_eval (g : Fin L → K) (m : ℕ) :
    (fallingSum g).eval (m : K) = ∑ j, g j * (m.descFactorial j.val : K) := by
  simp only [fallingSum,eval_finsetSum,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]

theorem falling_ne (g : Fin L → K) (ex : ∃ j, g j ≠ 0) : fallingSum g ≠ 0 := by
  classical
  let s := univ.filter (fun j => g j ≠ 0)
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using ex
  obtain ⟨j,hj,hmin⟩ := exists_min_image s Fin.val hs
  have hn : g j ≠ 0 := (mem_filter.mp hj).2
  intro hz
  have e := falling_eval g j.val
  rw [hz,eval_zero,sum_eq_single j] at e
  · apply (mul_ne_zero hn _ e.symm)
    exact Nat.cast_ne_zero.mpr (mt Nat.descFactorial_eq_zero_iff_lt.mp (lt_irrefl _))
  · intro i _ hne
    by_cases h : g i = 0
    · rw [h,zero_mul]
    have hlt := lt_of_le_of_ne (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
      (fun eq => hne (Fin.ext eq.symm))
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,Nat.cast_zero,mul_zero]
  · simp

-- F records the coefficients at t^m V^h. The family of operators is
-- t^(L+j-r) d_t^j d_V^b, read at t^(n+L) V^(-1-a).
def readTerm (F : ℕ → (Fin q → ℤ) → K) (a : Index q L) (n : ℕ)
    (t : Term q L) : K :=
  residueFactor K a t.1 * ((n+t.2.1.val).descFactorial t.2.2.val : K) *
    F (n+t.2.1.val) (fun i => ((t.1 i).val : ℤ) - 1 - (a i).val)

def target (F : ℕ → (Fin q → ℤ) → K) (n : ℕ) := F n (fun _ => -1)

theorem extract (F : ℕ → (Fin q → ℤ) → K) (g : Term q L → K)
    (ex : ∃ i, g i ≠ 0)
    (rel : ∀ a n, ∑ t, g t * readTerm F a n t = 0) :
    ∃ p : Fin L → K[X], (∃ r, p r ≠ 0) ∧
      ∀ n : ℕ, ∑ r, (p r).eval (↑(n+r.val)) * target F (n+r.val) = 0 := by
  classical
  let s := univ.filter (fun t => g t ≠ 0)
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using ex
  obtain ⟨⟨a,r,j⟩,ha,hmin⟩ := exists_min_image s (fun t => total t.1) hs
  refine ⟨fun u => fallingSum (fun v => g (a,u,v)), ⟨r,falling_ne _ ⟨j,(mem_filter.mp ha).2⟩⟩,?_⟩
  intro n
  have h := rel a n
  rw [Fintype.sum_prod_type,sum_eq_single a] at h
  · apply (mul_eq_zero.mp (show residueFactor K a a *
        (∑ u : Fin L, (fallingSum (fun v => g (a,u,v))).eval (↑(n+u.val)) *
        target F (n+u.val)) = 0 from ?_)).resolve_left (residue_self _)
    rw [← h,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [falling_eval,sum_mul,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have he : (fun i => ((a i).val : ℤ) - 1 - (a i).val) = (fun _ => -1) :=
      funext fun i => by ring
    simp only [target,readTerm,he]
    ring
  · intro b _ hne
    refine sum_eq_zero fun t _ => ?_
    by_cases z : g (b,t) = 0
    · simp [z]
    have hb : total a ≤ total b := hmin (b,t) (mem_filter.mpr ⟨mem_univ _,z⟩)
    simp [readTerm,residue_off hne hb]
  · simp

/-- A low-dimensional representation of the cleared derivatives suffices.
The linear maps read coefficients after dividing by their common denominator. -/
theorem projection {B : ℕ}
    (large : B^(q+1) < L^q*(L*L))
    (F : ℕ → (Fin q → ℤ) → K)
    (v : Term q L → Index (q+1) B → K)
    (read : Index q L → ℕ → (Index (q+1) B → K) →ₗ[K] K)
    (h : ∀ a n t, read a n (v t) = readTerm F a n t) :
    ∃ p : Fin L → K[X], (∃ r, p r ≠ 0) ∧
      ∀ n : ℕ, ∑ r, (p r).eval (↑(n+r.val)) * target F (n+r.val) = 0 := by
  classical
  have dep : ¬ LinearIndependent K v := by
    intro hv
    apply large.not_ge
    simpa only [Term,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Module.finrank_pi] using hv.fintype_card_le_finrank
  obtain ⟨g,rel,ex⟩ := Fintype.not_linearIndependent_iff.mp dep
  apply extract F g ex
  intro a n
  have e := congrArg (read a n) rel
  simpa only [map_sum,map_smul,map_zero,h,smul_eq_mul] using e

theorem boxProjection (D : ℕ) (scale : L = D^(q+1)+1)
    (F : ℕ → (Fin q → ℤ) → K)
    (v : Term q L → Index (q+1) (D*L) → K)
    (read : Index q L → ℕ → (Index (q+1) (D*L) → K) →ₗ[K] K)
    (h : ∀ a n t, read a n (v t) = readTerm F a n t) :
    ∃ p : Fin L → K[X], (∃ r, p r ≠ 0) ∧
      ∀ n : ℕ, ∑ r, (p r).eval (↑(n+r.val)) * target F (n+r.val) = 0 := by
  refine projection ?_ F v read h
  have pos : 0 < L := scale.symm ▸ Nat.succ_pos _
  have lt : D^(q+1) < L := scale.symm ▸ Nat.lt_succ_self _
  rw [mul_pow]
  calc
    _ < L * L^(q+1) := Nat.mul_lt_mul_of_pos_right lt (pow_pos pos _)
    _ = L^q * (L * L) := by rw [pow_succ]; ring

#print axioms boxProjection
end Projection
