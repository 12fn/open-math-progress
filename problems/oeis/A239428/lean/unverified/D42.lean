import D41
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def excluded (K Y d v : ℕ) :=
  ((primes K Y) ∩ (2*d).primeFactors) ∪ ((primes K Y) ∩ (2*d+v).primeFactors) ∪
    ((primes K Y) ∩ (2*d-v).primeFactors)

def allowed (K Y d v : ℕ) := primes K Y \ excluded K Y d v

theorem rows_le (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) :
    ((rows A d).card:ℝ)*(base K*log Y*rest K Y (allowed K Y d v))^4 ≤ 12*N := by
  have ht : rows A d ⊆ range (3*N) := by
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp (g.small (mem_filter.mp hx).1)).1
    exact mem_range.mpr (by omega)
  have hs : allowed K Y d v ⊆ primes K Y := sdiff_subset
  have h (p) (hp : p ∈ allowed K Y d v) : (support (rows A d) p).card+4 ≤ p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hl,hu⟩ := prime_info.mp h₁
    simp only [excluded,mem_union,mem_inter,h₁,true_and,Nat.mem_primeFactors,hp'] at h₂
    exact slots g hp' (by omega) hu (by omega) hd (by intro h; apply h₂; simp [h];omega) (by intro h; apply h₂; simp [h];omega)
      (by intro h; apply h₂; simp [h];omega)
  have hh := sieve hk hy hs (by omega : Y^160 ≤ 3*N) ht h
  push_cast at hh
  linarith

theorem penalty (hp : p.Prime) (hk : 24*r ≤ K) (hl : K < p) :
    1 ≤ unitFactor p ^ (12*r) * (1+(K:ℝ)/p) := by
  have h₀ := hp.pos
  have h₁ : (K:ℝ) ≤ p := by exact_mod_cast hl.le
  have h₂ : (24:ℝ)*r ≤ K := by exact_mod_cast hk
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hh : 1-(12:ℝ)*r/p ≤ unitFactor p ^ (12*r) := by
    have he := one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith [inv_le_one_of_one_le₀ hp']) (12*r)
    push_cast at he
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using he
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+(K:ℝ)/p))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) p)]

end A239428.Moment
