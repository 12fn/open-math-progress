import R3ax
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

def rate : ℚ := 2^256

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem band_cost {w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 2^120)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    8*w*w^Q*rate^s ≤ (Q:ℚ)^s := by
  rw [hq,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg rate_pos.le _)
  calc
    _ ≤ 8*(2:ℚ)^120*((2:ℚ)^120)^Q := by gcongr
    _ = (2:ℚ)^(3+120+120*Q) := by rw [pow_add,pow_add,pow_mul]; norm_num
    _ ≤ 2^s := pow_le_pow_right₀ (by norm_num) (by omega)

theorem cost_alg {w v d e : ℚ} (hm : 0 ≤ M)
    (hd : 0 < d) (he : 0 < e) (hw : 0 ≤ w) (hw' : w ≤ 2^120) (hwe : 1 ≤ w*e)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    envelope (A*v+M*d/rate^(s+1)) (2*M*d) Q s w ≤
      A*(w*v) + M*(e*d)/rate^s := by
  have hr := rate_pos
  have hp : (0:ℚ) < Q := by rw [hq]; positivity
  have h₁ : 2*w*w ≤ rate := by
    unfold rate
    exact (show 2*w*w ≤ 2*(2:ℚ)^120*2^120 by gcongr).trans (by norm_num)
  have h₂ : 2*w ≤ rate*e := by
    linarith only [mul_le_mul_of_nonneg_right h₁ he.le,
      mul_le_mul_of_nonneg_left hwe hw]
  have h₃ : 8*w^Q*rate^s ≤ (Q:ℚ)^s*e := by
    linarith only [mul_le_mul_of_nonneg_right (band_cost hw hw' hq hs) he.le,
      mul_le_mul_of_nonneg_left hwe (by positivity : (0:ℚ) ≤ w^Q*rate^s)]
  have ht : M*d/rate^(s+1)*w ≤ M*(e*d)/rate^s/2 := by
    rw [pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ hm]
  have hu : 2*(2*M*d)*w^Q/(Q:ℚ)^s ≤ M*(e*d)/rate^s/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₃ hm]
  unfold envelope
  linarith only [ht,hu]


def amount (n : ℕ) (S : Finset ℕ) (s : ℕ) (A M : ℚ) :=
  A*weight (blocked n) S + M*density (blocked n) S/rate^s

theorem valid_set (n : ℕ) (ht : S ⊆ primesTo Y) :
    ∀ p ∈ S, Sift.Valid (blocked n) p :=
  fun p hp => (Straight.sieve_primes n _ p (ht hp)).1

theorem amount_nn (n : ℕ) (hs : S ⊆ primesTo Y) (s : ℕ) (ha : 0 ≤ A) (hm : 0 ≤ M) :
    0 ≤ amount n S s A M := by
  have hw := zero_le_one.trans (weight_ge (blocked n) S)
  have hd := density_pos (valid_set n hs)
  have hr := rate_pos
  unfold amount
  positivity

theorem amount_step (n : ℕ) (ht : T ⊆ S) (hy : S ⊆ primesTo Y)
    (hw : weight (blocked n) (S \ T) ≤ 2^120)
    (hm : 0 ≤ M) (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    envelope (amount n T (s+1) A M) (2*M*density (blocked n) T) Q s
      (weight (blocked n) (S \ T)) ≤ amount n S s A M := by
  have hd := valid_set n ((sdiff_subset (s:=S) (t:=T)).trans hy)
  have hd' := density_pos (valid_set n (ht.trans hy))
  have hw' := zero_le_one.trans (weight_ge (blocked n) (S \ T))
  have he : weight (blocked n) S = weight (blocked n) (S \ T)*weight (blocked n) T :=
    (prod_sdiff ht).symm
  have he' : density (blocked n) S = density (blocked n) (S \ T)*density (blocked n) T :=
    (prod_sdiff ht).symm
  unfold amount
  rw [he,he']
  exact cost_alg hm hd' (density_pos hd) hw' hw (weight_density hd) hq hs


theorem budget_down (hs : 2 ≤ s) (hh : m*cutoff (j+1)^(4*s) ≤ B) :
    (m*cutoff (j+1)^s)*cutoff j^(4*(s+1)) ≤ B := by
  rw [cutoff_succ,← pow_mul] at hh
  rw [cutoff_succ,← pow_mul,mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := cutoff_le j; omega)
    (by omega : 2*s+4*(s+1) ≤ 2*(4*s)))).trans hh

theorem budget_le (hy : 0 < Y) (hh : m*Y^s ≤ B) : m ≤ B :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans hh

end
end Bands

end A262954
