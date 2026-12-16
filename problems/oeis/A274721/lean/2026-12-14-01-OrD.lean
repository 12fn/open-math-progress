import OrA
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation OMA.A274721.Near

def tr (N i h : ℕ) : ℂ :=
  if i ≤ h then (-2)^i * ((N-i).choose (h-i):ℂ) else 0

theorem triangular (he : e ≤ N) (hh : h < K) :
    (P N e).coeff h = ∑ i : Fin K, bin e i.val * tr N i.val h := by
  have x : P N e = ∑ i ∈ Finset.range (e+1),
      C (bin e i * (-2)^i) * (X^i * (X+C 1)^(N-i)) := by
    have m : lin 1 (-1) = C (-2)*X + (X+C 1) := by simp [lin,map_ofNat]; ring
    have n : lin 1 1 = X+C 1 := by simp [lin,add_comm]
    rw [P,block,m,n,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have il := Finset.mem_range.mp hi
    rw [show N-i=e-i+(N-e) by omega,pow_add,mul_pow,bin,map_mul,map_pow,map_natCast]
    ring
  rw [x,finsetSum_coeff,Fin.sum_univ_eq_sum_range (fun i => bin e i * tr N i h)]
  have p (i : ℕ) :
      (C (bin e i * (-2)^i) * (X^i * (X+C 1)^(N-i))).coeff h = bin e i * tr N i h := by
    rw [coeff_C_mul,coeff_X_pow_mul',tr]
    split
    · rw [coeff_X_add_C_pow,one_pow,one_mul,mul_assoc]
    · simp
  simp only [p]
  rcases le_total (e+1) K with hk|hk
  · apply Finset.sum_subset (Finset.range_mono hk)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : e < j)]
  · symm
    apply Finset.sum_subset (Finset.range_mono hk)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [tr,if_neg (by omega : ¬j ≤ h)]

def B (K N : ℕ) : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i h => tr N i.val h.val
def D (K N : ℕ) : Matrix (Col K) (Col K) ℂ := Matrix.fromBlocks (B K N) 0 0 (B K N)

theorem det_D (K N : ℕ) : ‖(D K N).det‖ = 2^(K*(K-1)) := by
  have hu : (B K N).IsUpperTriangular := by
    intro i j h
    exact if_neg (not_le_of_gt (show j.val < i.val from h))
  rw [D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_of_isUpperTriangular hu,norm_mul,norm_prod]
  have h (i : Fin K) : ‖B K N i i‖ = 2^i.val := by
    simp [B,tr,norm_pow]
  simp only [h,Finset.prod_pow_eq_pow_sum,← pow_add,← mul_two,
    Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id_mul_two]

def m0 (E : Col K → ℕ) (G : Col K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun i j => Sum.elim (fun h : Fin K => bin (E i) h.val)
    (fun h : Fin K => G i * bin (E i) h.val) j

def m1 (N : ℕ) (E : Col K → ℕ) (G : Col K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun i j => Sum.elim (fun h : Fin K => (P N (E i)).coeff h.val)
    (fun h : Fin K => G i * (P N (E i)).coeff h.val) j

theorem det_m1 (E : Col K → ℕ) (G : Col K → ℂ) (hE : ∀ i, E i ≤ N) :
    ‖(m1 N E G).det‖ = ‖(m0 E G).det‖ * 2^(K*(K-1)) := by
  have g : m1 N E G = m0 E G * D K N := by
    ext i j : 1
    cases j with
    | inl h =>
      simpa [m1,m0,D,B,Matrix.mul_apply,Fintype.sum_sum_type] using triangular (hE i) h.isLt
    | inr h =>
      simp [m1,m0,D,B,Matrix.mul_apply,Fintype.sum_sum_type,triangular (hE i) h.isLt,
        Finset.mul_sum,mul_assoc]
  rw [g,Matrix.det_mul,norm_mul,det_D]

end
end OMA.A274721.Rotation
