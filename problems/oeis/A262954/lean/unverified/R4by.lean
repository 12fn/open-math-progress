import R4bx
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

structure Sized (n X : ℕ) : Prop where
  pos : 0 < X
  upper : X ≤ Explicit.length n
  lower : 512*bill n*(bits n:ℝ)^order n ≤ X
  fit : 128*charge n*(X:ℝ)^order n < Explicit.length n

theorem small_cost (h : Sized n X) :
    bill n * ((bits n:ℝ)^order n * (4*((Explicit.length n:ℝ)/X)+2)) ≤
      (Explicit.length n:ℝ)/64 := by
  have hx : (0:ℝ) < X := by exact_mod_cast h.pos
  have he := mul_le_mul_of_nonneg_right h.lower
    (by positivity : (0:ℝ) ≤ 4*((Explicit.length n:ℝ)/X)+2)
  have hu : (X:ℝ) ≤ Explicit.length n := by exact_mod_cast h.upper
  rw [mul_add (X:ℝ),mul_left_comm (X:ℝ) (4:ℝ),mul_div_cancel₀ _ hx.ne'] at he
  linarith only [he,hu,hx]

theorem regular_large (h : Sized n X) (hr : r < 3+3*Explicit.length n)
    (hy : Y ≤ 8*n+1) (hg : bounded n (order n) k (K+1) b Y)
    (hl : K+1 ≤ order n) (hv : v ≤ b)
    (he : (Explicit.length n:ℝ)/32 ≤ bill n *
      ((-1:ℝ)^k * mixed n (Explicit.length n) r (order n) k K b Y v)) :
    (Explicit.length n:ℝ)/64 ≤ bill n *
      ((-1:ℝ)^k * regular n (Explicit.length n) r (order n) k K b Y v) := by
  have hu := discard_singular hr hy hg hl hv h.pos h.fit
  have ht := (mul_le_mul_of_nonneg_left hu (bill_pos n).le).trans (small_cost h)
  have hh := mul_le_mul_of_nonneg_left (le_abs_self ((-1:ℝ)^k *
    (mixed n (Explicit.length n) r (order n) k K b Y v -
      regular n (Explicit.length n) r (order n) k K b Y v))) (bill_pos n).le
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
  linarith only [hh.trans ht,he]


theorem forced_regular (hn : 1000000 < n) (hf : ¬GoalAt n) (h : Sized n X) :
    let H := Explicit.length n
    let J := order n
    ∃ r < 3+3*H, Explicit.safe n r ∧
      ∃ k ∈ Icc 1 J, ∃ K < k, ∃ b < period n J, ∃ Y ≤ 8*n+1,
        ∃ v < base n J, v ≤ b ∧ bounded n J k (K+1) b Y ∧
          (H:ℝ)/64 ≤ bill n * ((-1:ℝ)^k * regular n H r J k K b Y v) := by
  obtain ⟨r,hr,hs,hp⟩ := forced_mixed hn hf
  obtain ⟨k,hk,K,hK,b,hb,Y,hy,v,hv,hv',hg,he⟩ := hp
  have hl : K+1 ≤ order n := hK.trans_le (mem_Icc.mp hk).2
  exact ⟨r,hr,hs,k,hk,K,hK,b,hb,Y,hy,v,hv,hv',hg,regular_large h hr hy hg hl hv' he⟩

end
end Moments


end A262954
