import Split
import Short
namespace TernaryBound
open Finset OMA.R_oeis_a240886_R1

def total (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, g (Nat.digits 3 i).sum
def group3 (g : ℕ → ℕ) (s : ℕ) := g s + g (1+s) + g (2+s)
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum := sum_range_succ _ _

lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    rw [Nat.mul_succ,total_step,total_step,total_step,ih,total_step]
    have h (d : ℕ) (hd : d < 3) : (Nat.digits 3 (3*q+d)).sum = d+(Nat.digits 3 q).sum :=
      by rw [add_comm,digit_append q d hd]
    have e := h 0 (by decide)
    simp only [add_zero,zero_add] at e
    rw [h 1 (by decide),h 2 (by decide),e,group3]
    omega

lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w) := by
  induction w generalizing n g with
  | zero =>
    rw [pow_zero] at hn ⊢
    interval_cases n <;> simp [total]
  | succ w ih =>
    rw [pow_succ'] at hn ⊢
    rw [total_three]
    have hm : Monotone (group3 g) := by
      intro i j hij
      unfold group3
      gcongr <;> apply hg <;> omega
    obtain ⟨q,r,h,rfl⟩ : ∃ q r, r < 3 ∧ n = 3*q+r :=
      ⟨n/3,n%3,Nat.mod_lt _ (by decide),(Nat.div_add_mod _ _).symm⟩
    have hq := ih q _ hm (by omega)
    by_cases hr : r = 0
    · subst r
      rw [add_zero,total_three]
      linarith only [hq]
    have hq' := ih (q+1) _ hm (by omega)
    rw [total_step,group3] at hq'
    let s := (Nat.digits 3 q).sum
    have h₁ := Nat.mul_le_mul_right (3^w) (hg (by omega : s ≤ 1+s))
    have h₂ := Nat.mul_le_mul_right (3^w) (hg (by omega : 1+s ≤ 2+s))
    dsimp [s] at h₁ h₂
    have eq : (Nat.digits 3 (3*q)).sum = (Nat.digits 3 q).sum := by
      simpa using digit_append q 0 (by decide)
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · rw [total_step, total_three, eq]
      linarith only [hq,hq',h₁,h₂]
    · rw [total_step, total_step, total_three, eq,Nat.add_comm (3*q) 1,digit_append q 1 (by decide)]
      linarith only [hq,hq',h₁,h₂]


