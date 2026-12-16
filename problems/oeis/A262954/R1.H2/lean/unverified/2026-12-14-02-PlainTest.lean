import PullPrefix

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

theorem origin_gt (e : Choice n Z k) (hk : 13≤k) : Z^(k-6)<origin n Z := by
  have hz := e.pos
  have hz' : 1<Z := by have := e.lo;omega
  apply lt_of_lt_of_le (Nat.pow_lt_pow_right hz' (show k-6<k-5 by omega))
  rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
  exact (Nat.pow_le_pow_right hz (by omega : k-5+20 ≤ 2*k+4)).trans e.sqrt

def slump (n Z k b : ℕ) := ∃ s, origin n Z≤ s ∧ s<origin n Z*Z^40 ∧
    plain n b (Z^(k+1)) (Z^(k-6)) s ≤
      -(cleanCount n b (Z^(k+1))*reserve n (Z^16)/(256*k*log Z))

theorem distal.plain (e : Choice n Z k) (h : Season Z k) (hf : distal n Z k b) :
    slump n Z k b := by
  have hk := h.index
  have hk' : 0<k := by omega
  have hz := e.pos
  have hz' : 1<Z := by have := e.lo;omega
  have hp : 0<log Z := by linarith only [h.log_pos]
  have ht := origin_gt e hk
  have hv := (Nat.zero_le _).trans_lt ht
  have hh : origin n Z<origin n Z*Z^40 := by
    exact lt_mul_of_one_lt_right hv (one_lt_pow₀ hz' (by decide))
  obtain ⟨s,hs,hx,he⟩ := (standard hv hz).pull ht hh n b (Z^(k+1))
  refine ⟨s,hs,hx,?_⟩
  rw [std_incline hv hz] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0<128*(log Z)^2)
  apply (he.trans hf).trans_eq
  unfold yieldAt
  field_simp
  <;> ring

theorem plain_test (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ slump n Z k 0 ∨ slump n Z k (Z^(k+1)) :=
  (far_test h e hf).imp_right fun hh => hh.imp (distal.plain e h) (distal.plain e h)

theorem plain_late (hk : 13≤k) :
    ∃ N, ∀ n≥N, ¬GoalAt n → ∃ Z, Choice n Z k ∧ Season Z k ∧
      (n∈exceptions Z k ∨ slump n Z k 0 ∨ slump n Z k (Z^(k+1))) := by
  obtain ⟨N,hN⟩ := season_at k hk
  refine ⟨N,fun n hn hf => ?_⟩
  obtain ⟨Z,e,h⟩ := hN n hn
  exact ⟨Z,e,h,(plain_test h e hf).imp_left (exceptions_mem e)⟩

end
end A262954.LogMean

