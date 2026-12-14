import R6bs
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

theorem transfer (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, works n H p r ∧ line H m k ⊆ line H (p^2) r ∧
      H/(m:ℚ)/2^(240*j+124+s) <
        |∑ i ∈ line H m k, (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X)| := by
  obtain ⟨X,hx,m,hm,hs,k,hk,hv⟩ := force f g hn h hc hp hh hf
  have hl : 0 < |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| :=
    lt_of_le_of_lt (by unfold Bands.small;positivity) hv
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (abs_pos.mp hl)
  have ha : i%p^2=r := by
    by_contra hn
    rw [masked,if_neg hn] at he
    contradiction
  have hd : p^2 ∣ m := by obtain ⟨a,_,h⟩ := hs;exact ⟨a,h⟩
  have ht : line H m k ⊆ line H (p^2) r := by
    intro l hl
    obtain ⟨hl,hq⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hl,?_⟩
    rw [← Nat.mod_mod_of_dvd l hd,hq,← (mem_filter.mp hi).2,Nat.mod_mod_of_dvd _ hd,ha]
  refine ⟨X,hx,m,hm,hs,k,hk,g,ht,?_⟩
  have hw (i) (hi : i ∈ line H m k) :
      masked c n (cutoff j) X p r s i =
        2^s * (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X) :=
    if_pos (mem_filter.mp (ht hi)).2
  rw [sum_congr rfl hw,← mul_sum,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s)] at hv
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^s)
  apply lt_of_eq_of_lt _ hv
  rw [Bands.small,pow_add]
  field_simp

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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem Factor.cube (f : Factor n Z p) (hn : (2*H)^4 ≤ n) :
    2*H ≤ p^3 := by
  have hp := f.prime.pos
  have he : (↑(8*n+1:ℕ):ℝ) ≤ (p:ℝ)^12 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
    have hlo := f.lo
    unfold unit at hlo
    linarith only [hlo,Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)]
  have hh : 8*n+1 ≤ p^12 := by exact_mod_cast he
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [← pow_mul]
  exact hn.trans (le_trans (by omega) hh)

theorem Factor.count (f : Factor n Z p) :
    (blocked n (p^3)).card ≤ 4 := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red; omega
  rw [pow_succ,Local.unique_lift hp ho f.coprime (dvd_pow_self _ (by decide)) (pow_pos hp.pos _),
    sq,Local.unique_lift hp ho f.coprime (dvd_refl _) hp.pos]
  exact (block_valid hp ho).2.1

theorem Factor.few (f : Factor n Z p) (hn : (2*H)^4 ≤ n) (m k : ℕ) :
    #{i ∈ line H m k | p^3 ∣ residual n i} ≤ 4 := by
  apply le_trans _ f.count
  refine card_le_card_of_injOn (point n) ?_ ?_
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    have he := (block_iff (show 0 < p^3 by have := f.prime.pos;positivity) (phase_spec hn hh).1).mpr hd
    have hl : point n i < p^3 := lt_of_lt_of_le (by unfold point phase;split <;> omega) (f.cube hn)
    rw [Nat.mod_eq_of_lt hl] at he
    exact he
  intro i _ l _ h
  unfold point at h
  omega

theorem Factor.grow (f : Factor n Z p) (hd : 0 < d) :
    (blocked n (d*p)).card ≤ 4*(blocked n d).card := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red;omega
  by_cases hh : p ∣ d
  · rw [Local.unique_lift hp ho f.coprime hh hd]
    omega
  rw [Local.blocked_mul hd hp.pos (hp.coprime_iff_not_dvd.mpr hh).symm,mul_comm]
  exact Nat.mul_le_mul_right _ (block_valid hp ho).2.1

end
end Divide

end A262954
