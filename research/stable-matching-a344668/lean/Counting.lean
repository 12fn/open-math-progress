import Criterion
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.BigOperators

namespace Marriage
noncomputable section
open Classical Matrix Finset Equiv.Perm
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
variable {n : Nat} (M W : Side n)

def ind (P : Prop) : ℤ := if P then 1 else 0
def Fits (p : Perm n) : Prop := ∀ i, p i ≠ i → Points M W i (p i)
def parity (p : Perm n) : ℤ := (sign p : ℤ) * (-1) ^ p.support.card

def A : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun j i => ind (i = j) - ind (Points M W i j))

theorem det_expansion :
    (A M W).det = ∑ p : Perm n, parity p * ind (Fits M W p) := by
  rw [det_apply']
  refine Fintype.sum_congr _ _ fun p => ?_
  by_cases h : Fits M W p
  · have oneTerm (i : Fin n) :
        A M W (p i) i = if i ∈ p.support then -1 else 1 := by
      by_cases b : p i = i
      · have no : ¬ Points M W i i := fun t => lt_irrefl _ t.1
        simp [A, ind, b, no,mem_support]
      · simp [A, ind, h i b, Ne.symm b, mem_support, b]
    have l : (univ.filter fun i => i ∈ p.support) = p.support := by ext; simp
    simp only [oneTerm, prod_ite, l, prod_const]
    simp [parity,ind,h]
  · have no := h
    unfold Fits at no
    push Not at no
    obtain ⟨i,ne,b⟩ := no
    have z : A M W (p i) i = 0 := by simp [A,ind,Ne.symm ne,b]
    rw [prod_eq_zero (f := fun j => A M W (p j) j) (mem_univ i) z]
    simp [ind,h]

theorem det_zero (p : Perm n) (ne : p ≠ 1) (h : Fits M W p) :
    (A M W).det = 0 := by
  let v : Fin n → ℤ := fun i => ind (i ∈ p.support)
  have kernel : A M W *ᵥ v = 0 := by
    ext j
    change ∑ i, A M W j i * v i = 0
    have entry (i : Fin n) :
        A M W j i * v i =
        ind (i = j) * v i - ind (p i = j) * v (p i) := by
      have same : v (p i) = v i := by simp only [v, apply_mem_support]
      rw [same]
      by_cases b : p i = i
      · simp [v,ind,b,mem_support]
      · have eq : Points M W i j ↔ p i = j :=
          ⟨fun c => functional M W (h i b) c, fun c => c ▸ h i b⟩
        simp only [A,Matrix.of_apply,eq,sub_mul]
    simp only [entry,sum_sub_distrib]
    rw [Equiv.sum_comp p (fun i => ind (i = j) * v i), sub_self]
  have ann := congrArg (fun w => (A M W).adjugate *ᵥ w) kernel
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at ann
  obtain ⟨i,b⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp ne)
  simpa [v,ind,mem_support.mp b] using congrFun ann i

theorem acyclic :
    ind (¬ HasCycles M W) = ∑ p : Perm n, parity p * ind (Fits M W p) := by
  by_cases h : HasCycles M W
  · rw [← det_expansion]
    obtain ⟨p,ne,b⟩ := h
    rw [det_zero M W p ne b]
    exact if_neg (not_not.mpr ⟨p,ne,b⟩)
  · rw [sum_eq_single (1 : Perm n)]
    · have f : Fits M W 1 := by simp [Fits]
      simp [ind,parity,h,f]
    · intro p _ ne
      have b : ¬ Fits M W p := fun t => h ⟨p,ne,t⟩
      simp [ind,b]
    · simp

def Good (p : Perm n) : Prop := Stable M W p ∧ ∀ q, Stable M W q → q = p
def Unique : Prop := ∃ p, Good M W p

/-- Count labelled pairs of preference arrays. -/
def census (n : Nat) : ℕ :=
  (univ.filter (fun z : Side n × Side n => Unique z.1 z.2)).card

def relM (p : Perm n) : Side n ≃ Side n where
  toFun M i := p.trans (M i)
  invFun M i := p.symm.trans (M i)
  left_inv M := by funext i; ext j; simp
  right_inv M := by funext i; ext j; simp

def relW (p : Perm n) : Side n ≃ Side n where
  toFun W j := W (p j)
  invFun W j := W (p.symm j)
  left_inv W := by funext i; simp
  right_inv W := by funext i; simp

theorem relStable (p q : Perm n) :
    Stable (relM p M) (relW p W) q ↔ Stable M W (q.trans p) := by
  constructor
  · intro h i j
    simpa [relM,relW] using h i (p.symm j)
  · intro h i j
    simpa [relM,relW] using h i (p j)

theorem relGood (p : Perm n) :
    Good M W p ↔ Good (relM p M) (relW p W) 1 := by
  constructor
  · rintro ⟨hp,all⟩
    refine ⟨(relStable M W p 1).mpr hp,fun q hq => ?_⟩
    have e := all _ ((relStable M W p q).mp hq)
    exact Equiv.Perm.ext fun i => p.injective (Equiv.congr_fun e i)
  · rintro ⟨hp,all⟩
    refine ⟨(relStable M W p 1).mp hp,fun q hq => ?_⟩
    have inv : (q.trans p.symm).trans p = q := by ext i; simp
    have e := all (q.trans p.symm) ((relStable M W p _).mpr (by rwa [inv]))
    exact Equiv.Perm.ext fun i => p.symm_apply_eq.mp (Equiv.congr_fun e i)

theorem unique_sum :
    ind (Unique M W) = ∑ p : Perm n, ind (Good M W p) := by
  by_cases h : Unique M W
  · have a := h
    obtain ⟨p,b⟩ := a
    rw [sum_eq_single p]
    · simp [ind,h,b]
    · intro q _ ne
      have no : ¬ Good M W q := fun t => ne (b.2 q t.1)
      simp [ind,no]
    · simp
  · have zero (p : Perm n) : ¬ Good M W p := fun b => h ⟨p,b⟩
    simp [ind,h,zero]

theorem factor (n : Nat) :
    (census n : ℤ) = (n.factorial : ℤ) * ∑ M : Side n, ∑ W : Side n, ind (Good M W 1) := by
  have start : (census n : ℤ) = ∑ z : Side n × Side n, ind (Unique z.1 z.2) := by
    unfold ind census
    rw [sum_boole]
  rw [start,Fintype.sum_prod_type]
  simp only [unique_sum]
  have swapS (M : Side n) : (∑ W : Side n, ∑ p : Perm n, ind (Good M W p)) =
       ∑ p : Perm n, ∑ W : Side n, ind (Good M W p) := sum_comm
  simp only [swapS]
  rw [sum_comm]
  have inner (p : Perm n) : (∑ M : Side n, ∑ W : Side n, ind (Good M W p)) =
      ∑ M : Side n, ∑ W : Side n, ind (Good M W 1) := by
    refine Fintype.sum_equiv (relM p) _ _ fun X => ?_
    exact Fintype.sum_equiv (relW p) _ _ fun Y => congrArg ind (propext (relGood X Y p))
  simp only [inner,sum_const,card_univ,nsmul_eq_mul,Perm,Fintype.card_perm,Fintype.card_fin]

theorem and_ind (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases a : P <;> simp [ind,a]

def Event (p q : Perm n) : Prop := Stable M W 1 ∧ Fits M W p ∧ Fits W M q

theorem expand :
    ind (Good M W 1) = ∑ pq : Perm n × Perm n,
      parity pq.1 * parity pq.2 * ind (Event M W pq.1 pq.2) := by
  unfold Good
  rw [criterion, and_ind, and_ind, acyclic, acyclic, Fintype.sum_prod_type, sum_mul, mul_sum]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [mul_sum,mul_sum]
  refine Fintype.sum_congr _ _ fun q => ?_
  simp only [Event,and_ind]
  ac_rfl

def eventCount (p q : Perm n) : ℤ := ∑ M : Side n, ∑ W : Side n, ind (Event M W p q)

theorem signed_census (n : Nat) :
    (census n : ℤ) = (n.factorial : ℤ) * ∑ pq : Perm n × Perm n,
      parity pq.1 * parity pq.2 * eventCount pq.1 pq.2 := by
  rw [factor]
  congr 1
  let F := fun (X Y : Side n) (pq : Perm n × Perm n) =>
    parity pq.1 * parity pq.2 * ind (Event X Y pq.1 pq.2)
  simp only [expand]
  change (∑ X, ∑ Y, ∑ pq, F X Y pq) = _
  have a (X : Side n) : (∑ Y, ∑ pq, F X Y pq) = ∑ pq, ∑ Y, F X Y pq := sum_comm
  simp only [a]
  rw [sum_comm]
  simp only [F,eventCount,mul_sum]

#print axioms signed_census
end
end Marriage
