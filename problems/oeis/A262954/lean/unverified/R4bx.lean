import R4bw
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

def active (n J k K b Y v : ℕ) :=
  (free n J k K (b-v) Y).biUnion (lastPrimes n J k Y v)

def column (n H r J k K b Y v p : ℕ) :=
  ∑ A ∈ free n J k K (b-v) Y with p ∈ lastPrimes n J k Y v A,
    primeError n H r (modulus A) p

theorem swap_mixed (n H r J k K b Y v : ℕ) :
    mixed n H r J k K b Y v =
      ∑ p ∈ active n J k K b Y v, column n H r J k K b Y v p := by
  unfold column
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  have he := subset_biUnion_of_mem (lastPrimes n J k Y v) ha
  rw [← sum_filter]
  refine sum_congr ?_ (by intros; rfl)
  ext p
  rw [mem_filter]
  exact ⟨fun h => ⟨he h,h⟩,fun h => h.2⟩

theorem active_ground (hy : Y ≤ 8*n+1) (hp : p ∈ active n J k K b Y v) :
    p ∈ ground n := by
  obtain ⟨A,_,hp⟩ := mem_biUnion.mp hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (last_mem.mp hp).1
  exact mem_pool.mpr ⟨h₁,h₂,h₃.trans hy,h₄⟩

theorem col_bound (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hy : Y ≤ 8*n+1)
    (hp : p ∈ active n J k K b Y v) :
    |column n H r J k K b Y v p| ≤ (bits n:ℝ)^K*(4*((H:ℝ)/p)+2) :=
  one_prime hn hr (active_ground hy hp) _ (fun _ h => (mem_filter.mp h).1)

theorem active_large (h : bounded n J k (K+1) b Y)
    (hl : K+1 ≤ J) (hv : v ≤ b) (hp : p ∈ active n J k K b Y v) :
    (Explicit.length n:ℝ) ≤ 128*charge n*(p:ℝ)^J := by
  obtain ⟨A,ha,hp⟩ := mem_biUnion.mp hp
  exact last_large h hl hv ha hp


def regular (n H r J k K b Y v : ℕ) :=
  ∑ p ∈ active n J k K b Y v \ (8*n+1).primeFactors, column n H r J k K b Y v p

theorem discard_singular (hr : r < 3+3*Explicit.length n) (hy : Y ≤ 8*n+1)
    (h : bounded n J k (K+1) b Y) (hl : K+1 ≤ J) (hv : v ≤ b)
    (hx : 0 < X) (hs : 128*charge n*(X:ℝ)^J < Explicit.length n) :
    |mixed n (Explicit.length n) r J k K b Y v -
      regular n (Explicit.length n) r J k K b Y v| ≤
        (bits n:ℝ)^J * (4*((Explicit.length n:ℝ)/X)+2) := by
  let T := active n J k K b Y v
  let S := T \ (8*n+1).primeFactors
  let f := column n (Explicit.length n) r J k K b Y v
  rw [swap_mixed]
  change |∑ p ∈ T, f p - ∑ p ∈ S, f p| ≤ _
  rw [← sum_sdiff_eq_sub (show S ⊆ T from sdiff_subset)]
  have hu : T \ S ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_sdiff.mp hp
    exact by_contra fun h => he (mem_sdiff.mpr ⟨hp,h⟩)
  have hc := (card_le_card hu).trans (factor_count (by omega) le_rfl)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_card_nsmul _ _ ((bits n:ℝ)^K * (4*((Explicit.length n:ℝ)/X)+2)) ?_)
  · rw [nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      ((T \ S).card:ℝ) ≤ bits n) (by positivity : (0:ℝ) ≤ (bits n:ℝ)^K)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ ht hl)
  intro p hp
  have ht := (mem_sdiff.mp hp).1
  have hp' : X ≤ p := by
    by_contra! hh
    exact hs.not_ge ((active_large h hl hv ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hh.le) J)
      (mul_nonneg (by norm_num) (charge_pos n).le)))
  apply le_trans (col_bound (Explicit.length_fits n) hr hy ht)
  gcongr

end
end Moments


end A262954
