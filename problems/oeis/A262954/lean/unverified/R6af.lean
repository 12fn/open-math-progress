import R6ae
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable (c : ℕ)
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
variable {b₁ : ℕ}
theorem complement_chi {b₁ : ℕ} (hb : b₁%8=1) (hm : m ∣ b₁) :
    chi c (b₁/m) = chi c m := by
  have hv : m*(b₁/m)%8 = 1 := by rw [Nat.mul_div_cancel' hm,hb]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b₁ : Fin 8, (a.val*b₁.val)%8 = 1 → b₁.val = a.val := by decide
  have he : b₁/m%8 = m%8 := hh ⟨m%8,by omega⟩ ⟨b₁/m%8,by omega⟩ hv
  simp only [chi,DivSum.valid,he]

theorem sum_bound (hc : c=1 ∨ c=2) (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ pool n H Z, (DivSum.sigma c (Sift.residual n i):ℝ) ≤ 8 := by
  rcases hc with rfl|rfl
  · exact Straight.pool_sigma hn hf Z
  let S := (pool n H Z).image (point n)
  have h : ∀ x ∈ S, eligible n x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact phase_spec hn (pool_lt hi)
  have hv := DivSum.first_bound hf (s:=S) (fun x hx => (h x hx).1)
  unfold total S at hv
  rw [sum_image (by intro i _ j _ hij; unfold point at hij; omega)] at hv
  unfold Sift.residual
  unfold point at hv
  exact_mod_cast (hv.trans (by decide : (4:ℤ) ≤ 8))

def near (Y b₁ : ℕ) : ℝ := ∑ m ∈ b₁.divisors with m ≤ Y, (chi c m:ℝ)

def pref (Y m : ℕ) : ℝ := if m ≤ Y then (chi c m:ℝ) else 0
def defect (D R L b₁ m k : ℕ) : ℝ :=
  pref c (leftEnd R L k) m + pref c (rightEnd D R L k) (b₁/m) - (chi c m:ℝ)

theorem defect_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b₁) (hb' : b₁ ≤ D)
    (hg : 2*L*(D-b₁) ≤ D) (ho : b₁%8=1) (hm : m ∣ b₁) :
    ∑ k ∈ range L, |defect c D R L b₁ m k| ≤ 1 := by
  have h (k : ℕ) : |defect c D R L b₁ m k| =
      if overlap D R L b₁ m k then (1:ℝ) else 0 := by
    have he := covers hR hL hb hb' hm k
    have hi : |(chi c m:ℝ)| = 1 := by unfold chi; split <;> norm_num
    rw [defect,pref,pref,complement_chi c ho hm,overlap]
    by_cases ha : m ≤ leftEnd R L k <;> by_cases hc : b₁/m ≤ rightEnd D R L k
    · simp [ha,hc,hi]
    · simp [ha,hc]
    · simp [ha,hc]
    · tauto
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ht : #{k ∈ range L | overlap D R L b₁ m k} ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    exact one_overlap hR hL hb hb' hg hm (mem_range.mp hk) (mem_range.mp hl) hk' hl'
  exact_mod_cast ht

theorem paired_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b₁) (hb' : b₁ ≤ D)
    (hg : 2*L*(D-b₁) ≤ D) (ho : b₁%8=1) :
    ∑ k ∈ range L, |near c (leftEnd R L k) b₁ + near c (rightEnd D R L k) b₁ -
      (sigma c b₁:ℝ)| ≤ b₁.divisors.card := by
  have hu (Y : ℕ) : near c Y b₁ = ∑ m ∈ b₁.divisors, pref c Y m := by
    rw [near,sum_filter]; rfl
  have hv (Y : ℕ) : near c Y b₁ = ∑ m ∈ b₁.divisors, pref c Y (b₁/m) := by
    rw [hu]
    have he (m : ℕ) (hm : m ∈ b₁.divisors) : b₁/m ∈ b₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1,hb.ne'⟩
    have hi (m : ℕ) (hm : m ∈ b₁.divisors) : b₁/(b₁/m) = m :=
      Nat.div_div_self (Nat.mem_divisors.mp hm).1 hb.ne'
    exact (sum_bij' (fun m _ => b₁/m) (fun m _ => b₁/m) he he hi hi (fun _ _ => rfl)).symm
  have he (k : ℕ) : near c (leftEnd R L k) b₁ + near c (rightEnd D R L k) b₁ -
      (sigma c b₁:ℝ) = ∑ m ∈ b₁.divisors, defect c D R L b₁ m k := by
    rw [hu,hv,sigma,Int.cast_sum,← sum_add_distrib,← sum_sub_distrib]
    rfl
  simp_rw [he]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))
  rw [sum_comm]
  exact (sum_le_sum (fun m hm =>
    defect_sum c hR hL hb hb' hg ho (Nat.mem_divisors.mp hm).1)).trans_eq (by simp)


end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)

def fan (K s : ℕ) := 2^(K+s+3)
def tol (s : ℕ) : ℝ := 1/(2:ℝ)^s
def totalAt (c n Z H X : ℕ) := ∑ i ∈ pool n H Z, near c X (residual n i)

theorem fan_pos (K s : ℕ) : 0 < fan K s := by unfold fan; positivity
theorem tol_pos (s : ℕ) : 0 < tol s := by unfold tol; positivity

theorem paired_upper (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hr : 0 < R) (ha : 0 < A) (ha' : A ≤ Z)
    (hf : ¬ GoalAt n) :
    ∑ k ∈ range A, (totalAt c n Z H (leftEnd R A k) +
      totalAt c n Z H (rightEnd (8*n+1) R A k)) ≤
      (pool n H Z).card*(2:ℝ)^K + A*8 := by
  have h₁ := MainWeight.size_of_gap hz hn
  let P := pool n H Z
  have h₂ (i) (hi : i ∈ P) :
      ∑ k ∈ range A, (near c (leftEnd R A k) (residual n i) +
        near c (rightEnd (8*n+1) R A k) (residual n i)) ≤
        (2:ℝ)^K + A*(sigma c (residual n i):ℝ) := by
    have h₃ := res_pos n i
    have h₄ := RedLog.residual_le n i
    have hh := paired_sum c hr ha h₃ h₄ (Bands.gap_size hn ha' (pool_lt hi))
      (by unfold Sift.residual;omega)
    have hv := rdiv_card hz h₃ (h₄.trans hu)
    rw [Bands.pool_div h₁ hi] at hv
    have h₅ := (sum_le_sum (fun k _ => le_abs_self _)).trans hh
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h₅
    exact sub_le_iff_le_add.mp (h₅.trans (by exact_mod_cast hv))
  have hv := sum_le_sum h₂
  rw [sum_comm,sum_add_distrib (s:=P),sum_const,nsmul_eq_mul,← mul_sum] at hv
  simp only [totalAt,← sum_add_distrib]
  apply hv.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_bound c hc h₁ hf Z) (by positivity))

end
end Joint

end A262954
