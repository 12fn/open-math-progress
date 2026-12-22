import Cap
import Refutation
import Mathlib.Analysis.Matrix.PosDef

open Finset Matrix Module
noncomputable section
namespace Inward

lemma avg_scale (r : Rule) (n : ℕ) (s : ℤ) (c : ℝ) (F : Path → ℝ) :
    avg r n s (fun x => c * F x) = c * avg r n s F := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih => rw [avg, avg, ih, ih]; ring

lemma quadratic (r : Rule) (n : ℕ) (v : Fin n → ℝ) :
    avg r n 0 (fun x => (∑ i, v i * x i)^2) = v ⬝ᵥ (C r n *ᵥ v) := by
  have eq (x : Path) : (∑ i, v i * x i)^2 =
      ∑ i, ∑ j, (v i * v j) * (x i * x j) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [eq]
  rw [avg_sum r n 0 (fun i x => ∑ j, (v i*v j)*(x i*x j))]
  unfold mulVec dotProduct
  apply sum_congr rfl
  intro i _
  rw [avg_sum r n 0 (fun j x => (v i*v j)*(x i*x j)),mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [entry,avg_scale]
  ring

theorem large {n : ℕ} (r : Rule) (v : Fin n → ℝ) (a : ℝ)
    (h : a * ∑ i, v i ^ 2 < v ⬝ᵥ (C r n *ᵥ v)) :
    ∃ μ : ℝ, End.HasEigenvalue (C r n).toLin' μ ∧ a < μ := by
  let D := a • (1 : Matrix (Fin n) (Fin n) ℝ) - C r n
  have hd : D.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    ext i j
    simp [D, Matrix.one_apply,symm r j i,eq_comm]
  have e : ¬ D.PosSemidef := by
    intro hp
    have he := hp.dotProduct_mulVec_nonneg v
    unfold D at he
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
        dotProduct_sub, dotProduct_smul] at he
    simp only [sq,dotProduct] at h
    exact (not_le_of_gt h) (sub_nonneg.mp he)
  rw [hd.posSemidef_iff_eigenvalues_nonneg,Pi.le_def] at e
  push Not at e
  obtain ⟨j,hj⟩ := e
  refine ⟨a - hd.eigenvalues j, ?_, ?_⟩
  · let u := (hd.eigenvectorBasis j).ofLp
    apply End.hasEigenvalue_of_hasEigenvector (x := u)
    rw [End.hasEigenvector_iff,End.mem_eigenspace_iff,toLin'_apply]
    have hu : D *ᵥ u = hd.eigenvalues j • u := hd.mulVec_eigenvectorBasis j
    unfold D at hu
    rw [sub_mulVec,smul_mulVec,one_mulVec] at hu
    constructor
    · rw [sub_smul, ← hu, sub_sub_cancel]
    · intro hz
      exact hd.eigenvectorBasis.orthonormal.ne_zero j
        ((WithLp.ofLp_injective 2) (by simpa [u] using hz))
  · change hd.eigenvalues j < 0 at hj; linarith
end Inward

namespace Delayed
def rule : Inward.Rule where
  q := up
  lo := by intro d; unfold up p; split_ifs <;> norm_num
  hi := by intro d; unfold up p; split_ifs <;> norm_num
  sym := by
    intro d
    simp only [up,Int.natAbs_neg]
    split_ifs <;> first | omega | ring
  inward := by intro d hd; unfold up p; split_ifs <;> first | omega | norm_num

def coeff (t n : ℕ) (j : Fin n) := weight (t+j.val)

lemma size (t n : ℕ) : energy t n = ∑ i, coeff t n i ^ 2 := by
  induction n generalizing t with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy, ih, Fin.sum_univ_succ]
    simp only [coeff, Fin.val_zero,Fin.val_succ,Nat.add_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show t+1+i.val=t+i.val.succ by omega]

def score (t n : ℕ) (x : Inward.Path) := ∑ i, coeff t n i * x i

lemma push_score (t n : ℕ) (x : Inward.Path) (b : ℝ) :
    score t (n+1) (Inward.push b x) = score (t+1) n x + weight t*b := by
  rw [score,Fin.sum_univ_succ,score,add_comm]
  simp only [coeff, Fin.val_zero,Fin.val_succ,Nat.add_zero,Inward.push]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show t+i.val.succ=t+1+i.val by omega]

lemma path (t k n : ℕ) (f : ℝ → ℝ) :
    avg t k n f =
      Inward.avg rule n (2*(k:ℤ)-t) (fun x => f (score t n x)) := by
  induction n generalizing t k f with
  | zero => simp [avg,Inward.avg,score]
  | succ n ih =>
    simp only [avg,Inward.avg,ih,push_score,mul_one,mul_neg_one,← sub_eq_add_neg,
      Int.natCast_add,Int.natCast_one]
    rw [show 2*(k:ℤ)-(t+1:ℤ) = 2*(k:ℤ)-t-1 by ring,
        show 2*((k:ℤ)+1)-(t+1:ℤ) = 2*(k:ℤ)-t+1 by ring]
    exact add_comm _ _

theorem counterexample :
    ∃ μ : ℝ, End.HasEigenvalue (Inward.C rule 240).toLin' μ ∧ 1+1/100 < μ := by
  apply Inward.large rule (coeff 0 240)
  rw [← Inward.quadratic, ← size]
  have h := lower 0
  rw [path] at h
  simpa only [Int.natCast_zero,mul_zero,sub_zero,add_zero,score] using h

-- A single statement tying the profile, the ceiling and the covariance together.
theorem monotone_failure :
    ∃ (f : ℕ → ℝ) (r : Inward.Rule) (M μ : ℝ),
      Monotone f ∧ (∀ k, 1/2 ≤ f k ∧ f k ≤ 1) ∧
      (∀ d : ℤ, r.q d =
        if d = 0 then 1/2 else if d < 0 then f d.natAbs else 1 - f d.natAbs) ∧
      IsGreatest {u : ℝ | ∃ k : ℕ, 0 < k ∧ u = 2*f k-1} M ∧
      End.HasEigenvalue (Inward.C r 240).toLin' μ ∧ 1+M < μ := by
  obtain ⟨μ,hμ,gt⟩ := counterexample
  exact ⟨p, rule, 1/100, μ, valid.1, valid.2.1, fun _ => rfl, valid.2.2, hμ, gt⟩

#print axioms Delayed.counterexample
#print axioms Delayed.monotone_failure
end Delayed
