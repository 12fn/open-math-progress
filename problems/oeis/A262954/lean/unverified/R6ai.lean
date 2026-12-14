import R6ah
open OMA.S_oeis_a262954
namespace A262954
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

theorem force_row (g : Base n H j K s) (hc : c=1 ∨ c=2)
    (hp : Panel c n (cutoff j) R h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X, inside (8*n+1) X ∧ ∃ m ≤ cutoff j^(4*s), smooth (cutoff j) m ∧
      ∃ r < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m r, weightFun c n (cutoff j) X s i| := by
  obtain ⟨X,hx,hl⟩ := panel_low hc g.space g.roof (cutoff_le j) hp hh g.wide g.enough hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := g.flat_bound hg
  rw [contrast_sum (MainWeight.size_of_gap (cutoff_le j) g.space)] at hv
  have ht : 0 < ((pool n H (cutoff j)).card:ℝ) := by
    have := g.enough
    have h : 0 < (pool n H (cutoff j)).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((pool n H (cutoff j)).card*(tol s/4)) =
      ((pool n H (cutoff j)).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]

open Bands (freq modSet)

def term (c n H m r d : ℕ) : ℚ := (chi c d:ℚ)*
  ((freq n H m r d:ℚ) - (line H m r).card*((blocked n d).card/(d:ℚ)))

theorem obs_eq (hn : (2*H)^4 ≤ n) (hi : i < H) (c X Z : ℕ) :
    obs c n Z X i =
      ∑ d ∈ roughSet Z X, if point n i%d ∈ blocked n d then (chi c d:ℚ) else 0 := by
  rw [obs,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,rdiv,Nat.mem_divisors,mem_rough]
  constructor
  · rintro ⟨⟨⟨hd,_⟩,hr⟩,hu⟩
    have hp := Nat.pos_of_dvd_of_pos hd (res_pos n i)
    exact ⟨⟨hp,hu,hr⟩,(block_iff hp (phase_spec hn hi).1).mpr hd⟩
  rintro ⟨⟨hl,hu,hr⟩,hd⟩
  exact ⟨⟨⟨(block_iff hl (phase_spec hn hi).1).mp hd,(res_pos n i).ne'⟩,hr⟩,hu⟩

theorem row_eq (hn : (2*H)^4 ≤ n) (hz : 1 < Z) (c X m r s : ℕ) :
    ∑ i ∈ line H m r, weightFun c n Z X s i =
      2^s * ∑ d ∈ modSet Z 0 X, term c n H m r d := by
  have he : modSet Z 0 X = roughSet Z X := by
    ext d; simp only [Bands.modSet,mem_rough,mem_filter,mem_Ioc,and_assoc]
  unfold weightFun contrast
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,modelQ,mul_sum,he]
  rw [sum_congr rfl (fun i (hi : i ∈ line H m r) => obs_eq hn
    (mem_range.mp (mem_filter.mp hi).1) c X Z),sum_comm,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,term,freq,Short.single,
    if_pos (rough_odd hz (mem_rough.mp hd).2.2)]
  ring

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
open Bands (freq modSet)
open MainWeight (cap)

theorem term_bound (hz : 1 < Z) (hm : smooth Z m) (hr : r < m)
    (hd : p ∈ modSet Z 0 X) (c n H : ℕ) :
    |term c n H m r p| ≤ 2*(blocked n p).card := by
  have ho := rough_odd hz (mem_filter.mp hd).2
  have hi : |(chi c p:ℚ)| = 1 := by unfold chi; split <;> norm_num
  rw [term,abs_mul,hi,one_mul]
  have h₁ := line_block H n ho (rough_coprime (mem_filter.mp hd).2 hm) hr
  have h₂ : |((line H m r).card - H/(m:ℚ))*((blocked n p).card/(p:ℚ))| ≤ (blocked n p).card := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (blocked n p).card/(p:ℚ))]
    exact (mul_le_of_le_one_left (by positivity) (line_error H hr)).trans
      (div_le_self (by positivity) (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).1))
  rw [Nat.cast_mul] at h₁
  unfold freq
  rw [abs_le]
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem early (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K)
    (hm : smooth Z m) (hr : r < m) (H c : ℕ) :
    |∑ d ∈ modSet Z 0 X, term c n H m r d| ≤ 2*(X*(cap K:ℚ)) := by
  apply le_trans (abs_sum_le_sum_abs ..)
  apply (sum_le_sum (fun d hd => term_bound hg.1 hm hr hd c n H)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast MainWeight.count_roots hg hk hx) (by norm_num)

theorem split_row (Z n H m r c : ℕ) (h : X ≤ Y) :
    ∑ d ∈ modSet Z 0 Y, term c n H m r d =
      (∑ d ∈ modSet Z 0 X, term c n H m r d) +
        ∑ d ∈ modSet Z X Y, term c n H m r d := by
  have he : modSet Z 0 Y = modSet Z 0 X ∪ modSet Z X Y := by
    ext a
    simp only [modSet,mem_union,mem_filter,mem_Ioc]
    grind
  rw [he,sum_union]
  rw [disjoint_left]
  intro a ha hb
  exact (mem_Ioc.mp (mem_filter.mp hb).1).1.not_ge (mem_Ioc.mp (mem_filter.mp ha).1).2

end
end Joint

end A262954
