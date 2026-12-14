import R4bu
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

def bill (n : ℕ) := charge n * base n (order n)

theorem bill_pos (n : ℕ) : 0 < bill n :=
  mul_pos (charge_pos n) (by exact_mod_cast (show 0 < base n (order n) from base_pos ..))

theorem bill_bound (n : ℕ) :
    bill n ≤ 37442*((order n:ℝ)+1)^4*(bits n:ℝ)^6 := by
  have hv : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
  have hh : (base n (order n):ℝ) ≤ 194*((order n:ℝ)+1)*(bits n:ℝ)^2 := by
    rw [base,mesh]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (order n)) (sq_nonneg (bits n:ℝ))]
  apply le_trans (mul_le_mul (charge_small n) hh (Nat.cast_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem size_pair (h : bounded n J k (K+1) b Y) (hv : v ≤ b)
    (ha : A ∈ free n J k K (b-v) Y) (hp : p ∈ lastPrimes n J k Y v A) :
    (Explicit.length n:ℝ) ≤ 128*charge n*(p*modulus A:ℕ) ∧
      97*(p*modulus A) ≤ 96*(8*n+1) := by
  have ht := h _ (mem_filter.mp (make_pair hv ha hp)).1
  have hh := (last_mem.mp hp).2.2
  rwa [show modulus (insert p A) = p*modulus A from prod_insert
    (show p ∉ A from fun h => (hh p h).false)] at ht

theorem mixed_large (hn : 1000000 < n) (hy : Y ≤ 8*n+1)
    (hh : (Explicit.length n:ℝ)/32 ≤ charge n *
      pulse n (Explicit.length n) r (order n) k (K+1) b Y) :
    ∃ v < base n (order n), v ≤ b ∧
      (Explicit.length n:ℝ)/32 ≤ bill n *
        ((-1:ℝ)^k * mixed n (Explicit.length n) r (order n) k K b Y v) := by
  have hp : 0 < Explicit.length n := by have := Explicit.length_two hn; omega
  rw [pulse_eq hy,mul_sum] at hh
  have hl : (range (min (base n (order n)) (b+1))).card ≤ base n (order n) := by
    rw [card_range]; exact min_le_left ..
  obtain ⟨v,hv,_,he⟩ := largest (by positivity) hl hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_range.mp hv)
  refine ⟨v,h₁,by omega,?_⟩
  rw [← mul_assoc,mul_comm _ (charge n)] at he
  exact he


def Peak (n r : ℕ) :=
  let H := Explicit.length n
  let J := order n
  ∃ k ∈ Icc 1 J, ∃ K < k, ∃ b < period n J, ∃ Y ≤ 8*n+1,
    ∃ v < base n J, v ≤ b ∧ bounded n J k (K+1) b Y ∧
      (H:ℝ)/32 ≤ bill n * ((-1:ℝ)^k * mixed n H r J k K b Y v)

theorem peak_of_miss (hn : 1000000 < n) (hm : misses n r) : Peak n r := by
  obtain ⟨k,hk,K,hK,b,hb,Y,hy,hg,hh⟩ := surge hn hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hK
  cases K with
  | zero => omega
  | succ K =>
    obtain ⟨v,hv,hv',he⟩ := mixed_large hn hy hh
    exact ⟨k,hk,K,hu,b,hb,Y,hy,v,hv,hv',hg,he⟩

theorem forced_mixed (hn : 1000000 < n) (hf : ¬GoalAt n) :
    ∃ r < 3+3*Explicit.length n, Explicit.safe n r ∧ Peak n r := by
  obtain ⟨r,hr,hs,hc⟩ := Explicit.two_lines hf (Explicit.length n)
  exact ⟨r,hr,hs,peak_of_miss hn ⟨hr,hs,hc⟩⟩

theorem sufficient_mixed (hx : ∀ n > 1000000, n ≤ X → GoalAt n)
    (he : ∀ n > X, ∀ r < 3+3*Explicit.length n, Explicit.safe n r → ¬Peak n r) :
    ∀ n, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  rcases le_or_gt n X with h'|h'
  · exact hx n h h'
  by_contra hf
  obtain ⟨r,hr,hs,hp⟩ := forced_mixed h hf
  exact he n h' r hr hs hp

end
end Moments


end A262954
