import R5cr
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

def middle (n r : ℕ) := (clean n (r^315) (r^209)).filter fun i =>
  ∃ d : ℕ, d ∣ Sift.residual n i ∧ d%4=1 ∧ r^207 ≤ d ∧ d ≤ r^630

theorem middle_pair (h : Located Y r n) (hi : i ∈ middle n r) :
    ∃ y, P n (point n i) y := by
  obtain ⟨hc,d,hd,h₁,h₂,h₃⟩ := mem_filter.mp hi
  have hh := base_upper h.big h.below
  rw [step,limit,← pow_add] at hh
  apply big_part h.fits hc hd h₁
  · apply ((RedLog.residual_le n i).trans hh).trans
    rw [← pow_mul]
    apply le_trans _ (Nat.mul_le_mul_right _ h₂)
    rw [← pow_add]
  · rw [← pow_mul]
    exact .inl h₃

theorem middle_lower (h : Located Y r n) : (middle n r).card ≤ OMA.S_oeis_a262954.a n := by
  choose! y hy using fun i => fun hi : i ∈ middle n r => middle_pair h hi
  let f : ℕ → ℕ × ℕ := fun i => (point n i,y i)
  have hf : Function.Injective f := by
    intro i j hij
    have ht := congrArg Prod.fst hij
    change point n i = point n j at ht
    unfold point at ht
    omega
  have hs : ↑((middle n r).image f) ⊆ {t : ℕ × ℕ | P n t.1 t.2} := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hy i hi
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ hf,OMA.S_oeis_a262954.a] using Set.ncard_le_ncard hs (finitePairs n)

end
end LastPair


end A262954
