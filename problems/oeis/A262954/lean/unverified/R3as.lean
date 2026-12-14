import R3ar
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def pool (n H Z : ℕ) := candidates n H (primesTo Z)
def scale (n H Z : ℕ) : ℝ := H*delta n Z
def atDiv (n i m : ℕ) : ℝ := if m ∣ Sift.residual n i then (chi 1 m:ℝ) else 0
def partialDiv (Z X n i : ℕ) : ℝ := ∑ m ∈ shortSet Z X, atDiv n i m

theorem block_iff (hm : 0 < m) (hx : (point n i)^4 < n) :
    point n i%m ∈ blocked n m ↔ m ∣ Sift.residual n i := by
  have h : point n i%m ≡ point n i [MOD m] := Nat.mod_mod _ _
  have he := (h.pow 4).mul_left 8
  rw [blocked,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hm)]
  change _ ↔ m ∣ 8*(n-(point n i)^4)+1
  rw [show 8*(n-(point n i)^4)+1 = 8*n+1-8*(point n i)^4 by omega,
    ← Nat.modEq_iff_dvd' (by omega)]
  exact ⟨he.symm.trans, he.trans⟩

theorem pool_lt (hi : i ∈ pool n H Z) : i < H := mem_range.mp (mem_filter.mp hi).1

theorem pool_rough (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z) :
    Rough Z (Sift.residual n i) := by
  intro p hp hd
  by_contra! h
  have ht : p ≠ 2 := by intro h; subst p; unfold Sift.residual at hd; omega
  have he := (mem_filter.mp hi).2 p (mem_primesTo.mpr ⟨h,hp,ht⟩)
  exact he ((block_iff hp.pos (phase_spec hn (pool_lt hi)).1).mpr hd)

theorem atDiv_sum (hn : (2*H)^4 ≤ n) (hm : 0 < m) (Z : ℕ) :
    ∑ i ∈ pool n H Z, atDiv n i m =
    (chi 1 m:ℝ) * #{i ∈ pool n H Z | point n i%m ∈ blocked n m} := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  simp only [atDiv,block_iff hm (phase_spec hn (pool_lt hi)).1]


theorem atDiv_error (hn : (2*H)^4 ≤ n) (hm : 0 < m)
    (hr : Rough (cutoff j) m) (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(∑ i ∈ pool n H (cutoff j), atDiv n i m) - scale n H (cutoff j)*gauss n m| ≤
    scale n H (cutoff j) * (2^243/2^s) * |gauss n m| := by
  have ht := rough_odd (cutoff_le j) hr
  have he : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
  rw [atDiv_sum hn hm,abs_gauss n ht,gauss_eq n ht,scale,
    show (H:ℝ)*delta n (cutoff j)*((chi 1 m:ℝ)*(blocked n m).card/m) =
      (chi 1 m:ℝ)*((blocked n m).card*(H/(m:ℝ)*delta n (cutoff j))) by ring,
    ← mul_sub,abs_mul,he,one_mul]
  exact (survive_block n hr hh).trans_eq (by ring)

theorem scale_nn (n H Z : ℕ) : 0 ≤ scale n H Z :=
  mul_nonneg (by positivity) (delta_pos n Z).le

theorem partial_error (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) :
    |(∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i) -
      scale n H (cutoff j)*part (ps (cutoff j) X) (gauss n) (Real.log X)| ≤
    scale n H (cutoff j) * (2^243/2^s) * V (ps (cutoff j) X) (gauss n) := by
  unfold partialDiv
  rw [sum_comm,← short_gauss n hx,mul_sum,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_short n hx)
    (mul_nonneg (scale_nn ..) (by positivity)))
  rw [mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,hl,hr,_⟩ := mem_short.mp hm
  exact atDiv_error hn hm hr ((Nat.mul_le_mul_right _ hl).trans hh)


theorem partial_lower (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j)) :
    scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7))) ≤
      ∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i := by
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hv := gauss_valid (cutoff_le j) X n
  have h₁ := positive hz hl hx hu hv ht k hk he
  have hp : 0 < Real.log (cutoff j) := by linarith
  have h₂ : V (ps (cutoff j) X) (gauss n) ≤ Real.exp (4*(U+7)) := by
    apply le_trans (V_le hz hp hx hv)
    rw [Real.exp_le_exp,div_le_iff₀ hp]
    linarith only [hl,ht]
  have h₃ := (abs_le.mp (partial_error hn hx hh)).1
  have hs := scale_nn n H (cutoff j)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hs,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hs (by positivity : (0:ℝ) ≤ 2^243/2^s))]

end
end Straight

end A262954
