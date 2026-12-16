import D38
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


theorem sieve {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^160 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 4 ≤ p) :
    A.card*(base K*log Y*rest K Y P)^4 ≤ 4*X := by
  have ht : Tests v4 P (test v4 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1)
      (fun _ h => v4_bounds (by have := (prime_info.mp (hs h)).2.1;omega))
    intro p h
    have hp := (prime_info.mp (hs h)).2.1
    apply cost_aux (v4_bounds (show 9 ≤ p by omega)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by omega)
    have hu : ((support A p).card:ℝ)+4 ≤ p := by exact_mod_cast ha p h
    rw [v4,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-4)]
    nlinarith
  have hh := sieve_bound ht (Y := Y^4) (Nat.one_le_pow 4 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have he := (product hk hy hs).trans (Translates.keep hk hy (by decide : 1≤4) hk hs)
  have hv : Translates.v 4 = v4 := by ext; simp [Translates.v,v4]
  rw [hv] at he
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) A.card)]

structure Gate (A : Finset ℕ) (N Y v : ℕ) : Prop where
  small : A ⊆ good N (2*N)
  hy : Y ≤ N
  hv : 0 < v
  prime : ∀ x ∈ A, (2*x-1).Prime ∧
    ((2*x+v-1).Prime ∨ ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+v-1)

def offset (j : ℕ) (b : Bool) := if b then 2*j else 2*j+1

theorem affine {j x Y : ℕ} {b : Bool} (hx : Y < x) (hg : gateAt j b x) :
    (2*x+offset j b-1).Prime ∨
      ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+offset j b-1 := by
  cases b
  · exact Or.inr ⟨x+j,by omega,hg,by simp [offset];omega⟩
  · left
    rwa [show 2*x+offset j true-1=2*(x+j)-1 by simp [offset];omega]

end A239428.Moment
