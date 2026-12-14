import R6bv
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
theorem term_small (hz : 1 < Z) (hm : p.Coprime m) (hr : r < m)
    (hd : p ∈ modSet Z 0 X) (c n H : ℕ) :
    |term c n H m r p| ≤ 2*(blocked n p).card := by
  have ho := rough_odd hz (mem_filter.mp hd).2
  have hi : |(chi c p:ℚ)| = 1 := by unfold DivSum.chi; split <;> norm_num
  rw [term,abs_mul,hi,one_mul]
  have h₁ := line_block H n ho hm hr
  have h₂ : |((line H m r).card - H/(m:ℚ))*((blocked n p).card/(p:ℚ))| ≤ (blocked n p).card := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (blocked n p).card/(p:ℚ))]
    exact (mul_le_of_le_one_left (by positivity) (line_error H hr)).trans
      (div_le_self (by positivity) (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).1))
  rw [Nat.cast_mul] at h₁
  unfold Bands.freq
  rw [abs_le]
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem small_sumD (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K)
    (hm : Refine.extendsBy Z (p^2) m) (hr : r < m) (H c : ℕ) :
    |sumD c n H m r p Z X| ≤ 2*(X*(cap K:ℚ)) := by
  apply le_trans (abs_sum_le_sum_abs ..)
  have he : off Z p X ⊆ modSet Z 0 X := by
    intro d hd
    obtain ⟨hl,hu,hh⟩ := mem_rough.mp (mem_filter.mp hd).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,hh⟩
  have hc (d) (hd : d ∈ off Z p X) : d.Coprime m := by
    obtain ⟨a,ha,rfl⟩ := hm
    exact ((mem_filter.mp hd).2.symm.pow_right 2).mul_right
      (rough_coprime (mem_filter.mp (he hd)).2 ha)
  apply (sum_le_sum (fun d hd => term_small hg.1 (hc d hd) hr (he hd) c n H)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum_of_subset_of_nonneg he (fun d _ _ => Nat.cast_nonneg _)).trans
  exact_mod_cast MainWeight.count_roots hg hk hx


def interval (Z p D X : ℕ) := (modSet Z D X).filter (fun d => p.Coprime d)
theorem split (h : D ≤ X) (Z c n H m k p : ℕ) :
    sumD c n H m k p Z X =
    sumD c n H m k p Z D + ∑ d ∈ interval Z p D X, term c n H m k d := by
  have he : off Z p X = off Z p D ∪ interval Z p D X := by
    ext d
    simp only [off,interval,Bands.modSet,mem_rough,mem_union,mem_filter,mem_Ioc]
    grind
  unfold sumD
  rw [he,sum_union]
  rw [disjoint_left]
  intro d ha hb
  exact (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1.not_ge
    (mem_rough.mp (mem_filter.mp ha).1).2.1

end
end Divide

end A262954
