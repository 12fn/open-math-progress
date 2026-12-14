import R5q
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}

structure LocalWeights where
  f : ℕ → ℕ → ℝ
  nn : ∀ p ∈ primes p, ∀ j < p, 0 ≤ f p j
  le : ∀ p ∈ primes p, ∀ j < p, f p j ≤ 1
  total : ∀ p ∈ primes p, ∑ j ∈ range p, f p j ≤ 2

variable (L : LocalWeights)

def mass (p : ℕ) := ∑ j ∈ range p, L.f p j
def adjust (p : ℕ) := ((p:ℝ)-2)/(p-mass L p)
def norm (N : ℕ) := ∏ p ∈ primes N, adjust L p
def density (N : ℕ) := ∏ p ∈ primes N, (1-mass L p / (p:ℝ))

theorem prime_gt (hp : p ∈ primes N) : (2:ℝ) < p := by
  have := (mem_primes.mp hp).2.1
  exact_mod_cast (show 2 < p by omega)

theorem mass_le (hp : p ∈ primes N) : mass L p ≤ 2 := L.total p (self_prime hp)

theorem mass_lt (hp : p ∈ primes N) : mass L p < p :=
  (mass_le L hp).trans_lt (prime_gt hp)

theorem adjust_pos (hp : p ∈ primes N) : 0 < adjust L p :=
  div_pos (sub_pos.mpr (prime_gt hp)) (sub_pos.mpr (mass_lt L hp))

theorem adjust_le (hp : p ∈ primes N) : adjust L p ≤ 1 := by
  rw [adjust,div_le_iff₀ (sub_pos.mpr (mass_lt L hp))]
  linarith only [mass_le L hp]

theorem norm_pos (N : ℕ) : 0 < norm L N := prod_pos fun _ hp => adjust_pos L hp

theorem norm_le (N : ℕ) : norm L N ≤ 1 :=
  prod_le_one (fun _ hp => (adjust_pos L hp).le) (fun _ hp => adjust_le L hp)

theorem adjust_exact (hp : p ∈ primes N) :
    adjust L p * (1-mass L p / (p:ℝ)) * (1+odds p) = 1 := by
  have ht := (mass_lt L hp).ne'
  have hl : (0:ℝ) < p := by linarith [prime_gt hp]
  have he : adjust L p * (1-mass L p / (p:ℝ)) = 1-g p := by
    rw [adjust,g]
    have ha := sub_pos.mpr (mass_lt L hp)
    field_simp
  rw [he]
  linarith only [g_mul_odds hp]

theorem density_norm (N : ℕ) : norm L N * density L N * B N = 1 := by
  rw [norm,density,B_prod,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_eq_one fun _ hp => adjust_exact L hp

theorem density_eq (N : ℕ) : density L N = 1 / (norm L N * B N) := by
  rw [eq_div_iff (mul_pos (norm_pos L N) (B_pos _)).ne']
  linarith only [density_norm L N]

theorem density_pos (N : ℕ) : 0 < density L N := by
  rw [density_eq]
  exact div_pos zero_lt_one (mul_pos (norm_pos L N) (B_pos _))


def complete : Pattern where
  f p j := 1-adjust L p*(1-L.f p j)
  nn p hp j hj := sub_nonneg.mpr
    ((mul_le_of_le_one_left (sub_nonneg.mpr (L.le p hp j hj)) (adjust_le L hp)).trans
      (sub_le_self _ (L.nn p hp j hj)))
  le p hp j hj := sub_le_self _ (mul_nonneg (adjust_pos L hp).le
    (sub_nonneg.mpr (L.le p hp j hj)))
  total p hp := by
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum]
    change (p:ℝ) - adjust L p * (p-mass L p) = 2
    rw [adjust,div_mul_cancel₀ _ (sub_pos.mpr (mass_lt L hp)).ne']
    ring

def value (N x : ℕ) := ∏ p ∈ primes N, (1-L.f p (x%p))

def tally (N a k H : ℕ) := ∑ i ∈ range H, value L N (a+k*i)

theorem norm_pass (N x : ℕ) : pass (complete L) N x = norm L N * value L N x := by
  simp only [pass,complete,sub_sub_cancel,norm,value,prod_mul_distrib]

theorem norm_count (N a k H : ℕ) : count (complete L) N a k H = norm L N * tally L N a k H := by
  simp only [count,norm_pass,tally,mul_sum]

theorem transfer (N : ℕ) (h : Bool) (x t r E : ℝ) :
    dir h (norm L N*x - t / B N) ≤ t*r+E ↔
      dir h (x - t*density L N) ≤ (t*r+E)*B N*density L N := by
  have he : norm L N * (x - t*density L N) = norm L N*x - t / B N := by
    rw [density_eq]
    have hn := norm_pos L N
    have hb := B_pos N
    field_simp
    <;> ring
  rw [← he,dir_weight,← mul_le_mul_iff_right₀ (norm_pos L N) (c:=(t*r+E)*B N*density L N),
    show norm L N*((t*r+E)*B N*density L N) = t*r+E by
      calc
        _ = (t*r+E)*(norm L N*density L N*B N) := by ring
        _ = _ := by rw [density_norm,mul_one]]

end
end Linear



end A262954
