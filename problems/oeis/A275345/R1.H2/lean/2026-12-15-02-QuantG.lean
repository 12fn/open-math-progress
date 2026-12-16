import ErrorG
import Penalty
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma shrink_gap {a b c k n : ℕ} {x : ℝ} (hx : (1/2 : ℝ)^b ≤ x)
    (hn : k+15*(c+(a+b*k)+1) ≤ n) :
    2^c * (19/20*x)^(n-k) < (1/2 : ℝ)^a * x^n := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hg : (19/20 : ℝ)^(n-k) < (1/2 : ℝ)^(c+(a+b*k)) := by
    calc
      _ ≤ (19/20 : ℝ)^(15*(c+(a+b*k)+1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (1/2 : ℝ)^(c+(a+b*k)+1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ < _ := by rw [pow_succ]; linarith [show (0 : ℝ) < (1/2 : ℝ)^(c+(a+b*k)) by positivity]
  have hle : (2 : ℝ)^c * (19/20 : ℝ)^(n-k) < (1/2 : ℝ)^a * x^k := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hg (by positivity))
    rw [pow_add (1/2 : ℝ) c, ← mul_assoc,← mul_pow,
      show (2 : ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)
  rw [mul_pow,← mul_assoc,show x^n=x^k*x^(n-k) by rw [← pow_add,Nat.add_sub_of_le (by omega)],
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right hle (by positivity)

def threshold (r : ℕ) :=
  (r+2) + 15 * (8*(r+2)+3 + ((r+1)*(r+7) + 2*(r+7)*(r+2)) + 1)

lemma MatchAt.repetitions {s t : Multiset ℕ} {n : ℕ} {u : ℝ}
    (h : MatchAt (enlarged s n) (enlarged t n) u) : n < threshold s.sum := by
  have he := h.hd
  simp only [enlarged,Multiset.sum_add,add_left_inj] at he
  have hs : ∀ e ∈ s, 1 ≤ e := fun e hh => h.hs e (Multiset.mem_add.mpr (.inl hh))
  have ht : ∀ e ∈ t, 1 ≤ e := fun e hh => h.ht e (Multiset.mem_add.mpr (.inl hh))
  have hn : s ≠ t := fun hst => h.ne (by rw [hst])
  obtain ⟨m,hm,hm',hd,hle⟩ := pick_rate hs ht he hn
  by_contra! hv
  unfold threshold at hv
  have h1 := h.error_sum he (by omega) hle
  have h2 := main_term hd hm' h.scaled_lower.le n
  exact (shrink_gap (rate_min hm hm') hv).not_ge (h2.trans h1)

end
end Granvik
