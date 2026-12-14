import R4aq
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

theorem start_sharp (hx : 0 < X) : 2/3 ≤ series reciprocal X ∧ series reciprocal X ≤ 1 := by
  have h (j : ℕ) : reciprocal (j+2) ≤ reciprocal (j+1) := by
    unfold reciprocal
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hu := (variation (show 1 ≤ X from hx) (fun j _ => h j) (by unfold reciprocal; positivity)).2
  refine ⟨?_,by simpa [series,walk4,sign4,reciprocal] using hu⟩
  by_cases hx' : 3 ≤ X
  · have hl := (variation hx' (fun j _ => h j) (by unfold reciprocal; positivity)).1
    have he : series reciprocal 3 = 2/3 := by
      rw [series,show Icc (1:ℕ) 3 = {1,2,3} by decide]
      norm_num [sign4,reciprocal]
    rw [he,show walk4 3=0 by norm_num [walk4],zero_mul,sub_zero] at hl
    exact hl
  have he : series reciprocal 2 = 1 := by
    rw [series,show Icc (1:ℕ) 2 = {1,2} by decide]
    norm_num [sign4,reciprocal]
  interval_cases X
  · norm_num [series,sign4,reciprocal]
  rw [he]; norm_num

def charge (p : ℕ) := 1/(2*((p:ℝ)-4)) - 1/(2*(p:ℝ))

theorem charge_eq (hp : 7 ≤ p) : charge p = 2/((p:ℝ)*(p-4)) := by
  have ht : (7:ℝ) ≤ p := by exact_mod_cast hp
  have he : 0 < (p:ℝ)-4 := by linarith
  have hn : 0 < (p:ℝ) := by linarith
  unfold charge
  field_simp
  ring

theorem charge_step (hp : 7 ≤ p) : charge p / p + 2/(p:ℝ)^2 ≤ charge p := by
  have ht : (7:ℝ) ≤ p := by exact_mod_cast hp
  have he : 0 < (p:ℝ)-4 := by linarith
  have hn : 0 < (p:ℝ) := by linarith
  rw [charge_eq hp]
  field_simp
  linarith

theorem charge_nn (hp : 7 ≤ p) : 0 ≤ charge p := by
  have ht : (7:ℝ) ≤ p := by exact_mod_cast hp
  have he : 0 < (p:ℝ)-4 := by linarith
  rw [charge_eq hp]
  positivity


theorem charge_bound (hs : ∀ p ∈ S, 7 ≤ p ∧ p%4=3) (hm : 3 ≤ M)
    (hu : ∀ p ∈ S, p ≤ M) : ∑ p ∈ S, charge p ≤ 1/6 - 1/(2*(M:ℝ)) := by
  induction S using Finset.induction_on_max generalizing M with
  | empty =>
    have ht : (3:ℝ) ≤ M := by exact_mod_cast hm
    rw [sum_empty,sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  | insert p S hp ih =>
    obtain ⟨h₁,h₂⟩ := hs p (mem_insert_self ..)
    have h₃ := hu p (mem_insert_self ..)
    have h₄ := ih (fun q hq => hs q (mem_insert_of_mem hq)) (by omega : 3 ≤ p-4)
      (fun q hq => by have := hp q hq; have := (hs q (mem_insert_of_mem hq)).2; omega)
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at h₄
    rw [sum_insert (show p ∉ S by intro h; exact (lt_irrefl _) (hp p h)),charge]
    have hh : 0 < p := by omega
    have ht := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*p)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h₃ : (p:ℝ) ≤ M) (by norm_num))
    linarith only [ht,h₄]

theorem sharp_diff (hp : p.Prime) (hs : p ∉ S) (hr : p%4=3) (hv : r p = 2)
    (hh : 7 ≤ p) (ha : ∀ Y, 0 ≤ avg (coeff r S) Y ∧ avg (coeff r S) Y ≤ 1) (X : ℕ) :
    -charge p ≤ avg (diff r S p) X ∧ avg (diff r S p) X ≤ 0 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases h : X=0
    · rw [h,avg_zero]; exact ⟨neg_nonpos.mpr (charge_nn hh),le_rfl⟩
    obtain ⟨hu,hl⟩ := ih (X/p) (Nat.div_lt_self (by omega) hp.one_lt)
    obtain ⟨h₁,h₂⟩ := ha (X/p/p)
    rw [bad_diff hp hs hr hv]
    constructor
    · have he := div_le_div_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) p)
      have hf := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (p:ℝ))
      rw [neg_div] at he
      linarith only [he,hf,charge_step hh]
    exact sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg hl (by positivity)).trans (by positivity))


def Bad (r : ℕ → ℝ) (M : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ M ∧ p%4=3 ∧ r p = 2

theorem bad_bounds (hm : 3 ≤ M) (hs : Bad r M S) (hx : 0 < X) :
    2/3 - ∑ p ∈ S, charge p ≤ avg (coeff r S) X ∧ avg (coeff r S) X ≤ 1 := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa only [sum_empty,sub_zero,avg_start] using start_sharp hx
  | @insert p S hp ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs p (mem_insert_self ..)
    have ht : Bad r M S := fun q hq => hs q (mem_insert_of_mem hq)
    have he := charge_bound (S:=S) (fun q hq => ⟨(ht q hq).2.1,(ht q hq).2.2.2.1⟩)
      hm (fun q hq => (ht q hq).2.2.1)
    have ha (Y : ℕ) : 0 ≤ avg (coeff r S) Y ∧ avg (coeff r S) Y ≤ 1 := by
      rcases Nat.eq_zero_or_pos Y with h|h
      · simp [h]
      exact ⟨le_trans (by linarith only [he,show (0:ℝ) ≤ 1/(2*M) by positivity]) (ih ht h).1,
        (ih ht h).2⟩
    obtain ⟨hu,hv⟩ := sharp_diff h₁ hp h₄ h₅ h₂ ha X
    rw [avg_diff,sum_insert hp]
    constructor <;> linarith only [hu,hv,(ih ht hx).1,(ih ht hx).2]

theorem bad_half (hm : 3 ≤ M) (hs : Bad r M S) (hx : 0 < X) :
    1/2 ≤ avg (coeff r S) X := by
  have he := charge_bound (S:=S) (fun q hq => ⟨(hs q hq).2.1,(hs q hq).2.2.2.1⟩)
    hm (fun q hq => (hs q hq).2.2.1)
  linarith only [he,(bad_bounds hm hs hx).1,show (0:ℝ) ≤ 1/(2*M) by positivity]

end
end Uniform


end A262954
