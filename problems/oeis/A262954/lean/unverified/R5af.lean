import R5ae
open OMA.S_oeis_a262954
namespace A262954
namespace Progressions
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}

def Reliable (h : Bool) (N : ℕ) (A r : ℝ) := ∀ ⦃H : ℕ⦄ ⦃f : ℕ → ℝ⦄ ⦃t η : ℝ⦄,
  Fair H N f t η A → ∀ n F, dir h (output n H N f F - t/B N) ≤ t*r + η*B N

theorem Reliable.weaken (hh : Reliable h N A r₁) (ha : A ≤ x) (hr : r₁ ≤ r₂) :
    Reliable h N x r₂ := by
  intro H f t η hf n F
  exact (hh (hf.down le_rfl ha) n F).trans
    (add_le_add (mul_le_mul_of_nonneg_left hr hf.total_nn) le_rfl)

theorem Reliable.min (hh : Reliable h N A r₁) (hg : Reliable h N A r₂) :
    Reliable h N A (min r₁ r₂) := by
  rcases le_total r₁ r₂ with hr|hr
  · rwa [min_eq_left hr]
  rwa [min_eq_right hr]

theorem zero_bound (A : ℝ) (N : ℕ) : Reliable false N A (1/B N) := by
  intro H f t η hf n F
  rw [dir,if_neg (by decide : ¬false = true),← mul_div_assoc,mul_one]
  linarith only [output_nn hf F n,mul_nonneg hf.tol_nn (B_pos N).le]

theorem Reliable.skip (hh : Reliable h N A r₁) (hp : N+1 ∉ primes (N+1)) :
    Reliable h (N+1) A r₁ := by
  intro H f t η hf n F
  simp only [output,Linear.pass,primes_none hp,B_skip hp]
  exact hh (hf.down N.le_succ le_rfl) n F

theorem B_bill (hp : N+1 ∈ primes (N+1)) (ht : 0 ≤ η) :
    η*B N + 2*(η/↑(N+1)*B N) ≤ η*B (N+1) := by
  have he := mul_le_mul_of_nonneg_left
    ((log_odds_range hp).1.trans (log_odds_range hp).2) (mul_nonneg ht (B_pos N).le)
  rw [B_hit hp]
  rw [g] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem Reliable.join (hp : N+1 ∈ primes (N+1)) (ha : Reliable h N A r₁)
    (hb : Reliable (!h) N (A/↑(N+1)) r₂) :
    Reliable h (N+1) A (r₁ + g (N+1)*r₂) := by
  intro H f t η hf n F
  rw [out_delta hp,dir_sub,dir_sum]
  have hu := ha (hf.down N.le_succ le_rfl) n F
  have hv := sum_le_sum (s:=range (N+1)) fun r hr =>
    mul_le_mul_of_nonneg_left
      (hb (hf.select hp N.lt_succ_self n (mem_range.mp hr)) n F)
      (F.nn (N+1) hp r (mem_range.mp hr))
  rw [← sum_mul,F.total _ hp] at hv
  simp only [dir_weight]
  apply (add_le_add hu hv).trans
  rw [g]
  have he := B_bill hp hf.tol_nn
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]


def initial (Y : ℕ) : ℝ := modulus (primes Y)
def reach (Y : ℕ) (W : ℝ) := initial Y * Real.exp W

theorem initial_pos (Y : ℕ) : 0 < initial Y := by
  unfold initial
  exact_mod_cast mod_pos (Subset.refl _)

theorem initial_ge (Y : ℕ) : 1 ≤ initial Y := by
  unfold initial
  exact_mod_cast mod_pos (Subset.refl _)

theorem initial_same (hp : N+1 ∉ primes (N+1)) : initial (N+1) = initial N := by
  rw [initial,initial,primes_none hp]

theorem initial_hit (hp : N+1 ∈ primes (N+1)) :
    initial (N+1) = ↑(N+1)*initial N := by
  have hn : N+1 ∉ primes N := fun h => (Nat.lt_succ_self _).not_ge (mem_primes.mp h).2.2
  rw [initial,initial,primes_hit hp,modulus,modulus,prod_insert hn,Nat.cast_mul]

theorem no_primes (h : Bool) : Reliable h 0 (initial 0) 0 := by
  intro H f t η hf n F
  have he := abs_le.mp (hf.base (initial_ge _))
  have hz : primes 0 = ∅ := by simp [primes]
  have hb : B 0 = 1 := by rw [B_prod,hz,prod_empty]
  cases h <;> simp [output,Linear.pass,hz,dir,hb] <;> linarith

theorem first (h : Bool) (N : ℕ) : Reliable h N (initial N) 0 := by
  induction N generalizing h with
  | zero => exact no_primes h
  | succ N ih =>
    by_cases hp : N+1 ∈ primes (N+1)
    · have hu : initial N ≤ initial (N+1) := by
        rw [initial_hit hp]
        exact le_mul_of_one_le_left (initial_pos N).le (by exact_mod_cast Nat.succ_pos _)
      have ht : initial N ≤ initial (N+1)/↑(N+1) := by
        rw [initial_hit hp,mul_div_cancel_left₀ _ (by positivity)]
      exact (Reliable.join hp ((ih h).weaken hu le_rfl)
        ((ih (!h)).weaken ht le_rfl)).weaken le_rfl (by simp)
    rw [initial_same hp]
    exact (ih h).skip hp

theorem reach_div (hp : 0 < p) (Y : ℕ) (W : ℝ) :
    reach Y (W-Real.log p) = reach Y W / p := by
  rw [reach,reach,Real.exp_sub,Real.exp_log (by exact_mod_cast hp),mul_div_assoc]

end
end Progressions



end A262954
