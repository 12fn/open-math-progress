import R6bi
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

structure Test (c n Z R D : ℕ) (h : ℝ) : Prop where
  pos : 0 < R
  spec : ∀ A i : ℕ, i < A →
    0 < leftEnd R A i ∧ leftEnd R A i ≤ 4*root n ∧
    0 < rightEnd D R A i ∧ rightEnd D R A i ≤ 4*root n ∧
    h ≤ pred c n Z (leftEnd R A i) + pred c n Z (rightEnd D R A i)

def fieldP (t w : ℝ) := RedLog.pool (edge t) (edge (t+w))

theorem inP (hp : p ∈ fieldP t w) : p.Prime ∧ p%4=3 ∧ t < Real.log p ∧ Real.log p ≤ t+w := by
  obtain ⟨hp,h₀,hu,hl⟩ := RedLog.mem_pool.mp hp
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [edge,Nat.floor_lt (Real.exp_pos _).le] at hl
  rw [edge,Nat.le_floor_iff (Real.exp_pos _).le] at hu
  exact ⟨hp,h₀,(Real.lt_log_iff_exp_lt h).mpr hl,(Real.log_le_iff_le_exp h).mpr hu⟩

theorem field_lower (ht : 0 ≤ t) (hw : 0 < w) (hv : 2*(50+2*surplus) ≤ w) :
    w/2 ≤ ∑ p ∈ fieldP t w, g p*Real.log p := by
  have hp := edge_spec ht
  have hq := edge_spec (add_nonneg ht hw.le)
  have hh : edge t ≤ edge (t+w) := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  rw [fieldP,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono hh)]
  linarith only [hp.2.2,hq.2.1,hv,g_lower hq.1,g_sum hp.1]

theorem nonrich (hp : p%4=3) (hh : (blocked n p).card ≤ 1) :
    1/(p:ℝ) ≤ Joint.excess (gauss n) p := by
  have hv : ¬ DivSum.valid 1 p := by simp [DivSum.valid];omega
  rw [Joint.excess,gauss_eq n (by omega : p%2=1),DivSum.chi,if_neg hv,
    floorAt,if_pos hp,g]
  push_cast
  field_simp
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hh' : ((blocked n p).card:ℝ) ≤ 1 := by exact_mod_cast hh
  field_simp
  linarith

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem price_low (hk : 0 < K) (hl : 0 < L) (hz : 1 < Z) :
    Joint.price K L * (K*Real.log Z) ≤ width Z L / 4 := by
  have hw := width_pos hz hl
  have ht : 4*(L:ℝ)*K ≤ cells K L := by unfold Joint.cells;push_cast;linarith
  have hp : 0 < (cells K L:ℝ) := by exact_mod_cast cells_pos K L
  have hh : spare L * (4*L*K:ℝ) ≤ (cells K L:ℝ)/4 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (spare_small L)
      (by positivity : (0:ℝ) ≤ 4*L*K),hp]
  rw [Joint.price,width,div_mul_eq_mul_div,div_le_iff₀ hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (x:=(Z:ℝ)) (by exact_mod_cast (show 1 ≤ Z by omega)))]

theorem prime_or (t : ℝ) (ht : 0 ≤ t) (hz : 1 < Z) (hk : 0 < K) (hl : 0 < L)
    (hu : t+width Z L ≤ K*Real.log Z) (hv : 2*(50+2*surplus) ≤ width Z L) (n : ℕ) :
    (∃ p ∈ fieldP t (width Z L), 2 ≤ (blocked n p).card) ∨
    Joint.price K L ≤ ∑ p ∈ fieldP t (width Z L), Joint.excess (gauss n) p := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  push Not at h
  have hh : 0 < K*Real.log Z := mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hz))
  apply le_of_mul_le_mul_right _ hh
  apply (price_low hk hl hz).trans
  have he := field_lower ht (width_pos hz hl) hv
  rw [sum_mul]
  have hh' := sum_le_sum (s:=fieldP t (width Z L)) (fun p hp =>
    mul_le_mul (nonrich (inP hp).2.1 (Nat.le_of_lt_succ (h p hp)))
      ((inP hp).2.2.2.trans hu) (ht.trans (inP hp).2.2.1.le)
      (le_trans (by positivity) (nonrich (inP hp).2.1 (Nat.le_of_lt_succ (h p hp)))))
  apply le_trans _ hh'
  rw [show (∑ p ∈ fieldP t (width Z L), 1/(p:ℝ)*Real.log p) =
      (∑ p ∈ fieldP t (width Z L), g p*Real.log p)/2 by
        rw [sum_div]
        apply sum_congr rfl
        intro p _
        unfold g
        ring]
  linarith

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem log_root (n : ℕ) :
    5000*unit (8*n+1) - 1 ≤ Real.log (root n) ∧
    Real.log (4*root n:ℕ) ≤ 5000*unit (8*n+1)+3 := by
  have hp : 1 ≤ root n := Nat.le_sqrt.mpr (by omega)
  have hr : 0 < (root n:ℝ) := by exact_mod_cast hp
  have ht : (root n:ℝ)^2 ≤ ↑(8*n+1:ℕ) := by
    exact_mod_cast (show root n ^ 2 ≤ 8*n+1 by rw [sq];exact Nat.sqrt_le _)
  have hh : (↑(8*n+1:ℕ):ℝ) ≤ (2*root n:ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (8*n+1)).le.trans
      (Nat.pow_le_pow_left (show root n + 1 ≤ 2*root n by omega) 2)
  have he := Real.log_le_log (by positivity) ht
  have he' := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hr.ne'] at he'
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hr.ne']
  unfold unit
  constructor
  · linarith only [he',Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [he,Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

def pivot (n Z : ℕ) := 1000*unit (8*n+1) - Real.log Z/10

theorem pivot_range (g : Setup n Z Y K L) (hl : 5 ≤ L) :
    Real.log Z ≤ pivot n Z ∧ 999*unit (8*n+1) ≤ pivot n Z ∧
    pivot n Z+width Z L ≤ 1001*unit (8*n+1) ∧
    pivot n Z+width Z L ≤ K*Real.log Z := by
  have he := g.short hl
  rw [Nat.cast_ofNat] at he
  have hv := RedLog.log_bound (by omega) g.big
  have h₁ := g.logs
  have h₂ := g.log
  unfold pivot unit at *
  constructor <;> [skip;constructor <;> [skip;constructor]] <;> linarith

end
end Divide

end A262954
