import Squares
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
open Matrix Finset Module

noncomputable section
namespace Coin

-- Covariance from the actual path law, indexed from zero.
def Sigma (p : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => cov p n i.val j.val

lemma entry (p : ℝ) (n : ℕ) (i j : Fin n) :
    Sigma p n i j = (if i = j then 2*p else 0) - (2*p-1) * symK p n i j := by
  simpa [Sigma,symK,Fin.val_inj] using cov_formula p n i j i.isLt j.isLt

lemma bound {p : ℝ} (h : Valid p) (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i * (Sigma p n *ᵥ x) i) ≤ 2*p * ∑ i, x i ^ 2 := by
  have row (i : Fin n) :
      x i * (Sigma p n *ᵥ x) i =
        2*p * x i ^ 2 - (2*p-1) * ∑ j, x i * symK p n i j * x j := by
    simp only [mulVec,dotProduct,entry,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true]
    simp_rw [mul_assoc, ← mul_sum]
    ring
  simp_rw [row]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  exact sub_le_self _ (mul_nonneg (by linarith [h.lo]) (psd h n x))

lemma attain (p : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    End.HasEigenvalue (Sigma p n).toLin' (2*p) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let v : Fin n → ℝ := Pi.single a 1 - Pi.single b 1
  have ne : a ≠ b := by simp [a,b]
  apply End.hasEigenvalue_of_hasEigenvector (x := v)
  rw [End.hasEigenvector_iff,End.mem_eigenspace_iff,toLin'_apply]
  constructor
  · funext i
    have eq : symK p n i a = symK p n i b := same p i
    have unit (j : Fin n) : (Sigma p n *ᵥ Pi.single j 1) i = Sigma p n i j := by
      simp [mulVec,dotProduct,Pi.single_apply]
    unfold v
    rw [mulVec_sub,Pi.sub_apply,unit,unit,entry,entry,eq,Pi.smul_apply,
      smul_eq_mul,Pi.sub_apply,Pi.single_apply,Pi.single_apply]
    split_ifs <;> ring
  · intro e
    have := congrFun e a
    simp [v,ne] at this

-- Markaryan and Rosenberger, conjecture following Theorem 4.1.
theorem maximum_eigenvalue {p : ℝ} {n : ℕ} (hn : 2 ≤ n) (lo : 1/2 ≤ p) (hi : p ≤ 1) :
    IsGreatest {μ : ℝ | End.HasEigenvalue (Sigma p n).toLin' μ} (2*p) := by
  refine ⟨attain p n hn, ?_⟩
  intro μ hμ
  change End.HasEigenvalue (Sigma p n).toLin' μ at hμ
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  rw [End.hasEigenvector_iff,End.mem_eigenspace_iff,toLin'_apply] at hx
  have pos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i,e⟩ := Function.ne_iff.mp hx.2
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero e⟩
  have b := bound ⟨lo,hi⟩ n x
  rw [hx.1] at b
  have c (i : Fin n) : x i * (μ • x) i = μ * x i ^ 2 := by
    rw [Pi.smul_apply,smul_eq_mul]; ring
  simp_rw [c] at b
  rw [← mul_sum] at b
  exact le_of_mul_le_mul_right b pos

#print axioms Coin.maximum_eigenvalue
#print axioms Coin.bound
end Coin
