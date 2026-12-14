import R6ay
open OMA.S_oeis_a262954
namespace A262954
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}

def depth (K b : ℕ) := b / (2*K)
def lower (K b : ℕ) := 2^(b-depth K b)
def upper (b : ℕ) := 2^(b-1)
def primesIn (K b : ℕ) := RedLog.pool (lower K b) (upper b)
def cash (K : ℕ) : ℝ := 1/(100*K)
def dry (n K b : ℕ) := cash K ≤ drift (primesIn K b) n
def index (n : ℕ) := Nat.log 2 (root n)

theorem bspec (n : ℕ) : 2^(index n) ≤ root n ∧ root n < 2^(index n+1) := by
  have hp : 1 ≤ root n := Nat.le_sqrt.mpr (by omega)
  exact ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

theorem nupper (n : ℕ) : n < 2^(2*(index n)+2) := by
  have h := (Nat.lt_succ_sqrt' (8*n+1)).trans_le (Nat.pow_le_pow_left (bspec n).2 2)
  rw [← pow_mul,show (index n + 1) * 2 = 2*index n+2 by omega] at h
  omega

theorem depth_bound (hk : 0 < K) (hn : 8*n+1 ≤ cutoff j ^ K) :
    4*depth K (index n) ≤ 2^j := by
  have h₀ := (Nat.pow_le_pow_left (bspec n).1 2).trans
    ((show root n ^ 2 ≤ 8*n+1 by rw [sq];exact Nat.sqrt_le _).trans hn)
  rw [cutoff,← pow_mul,← pow_mul] at h₀
  have h₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₀
  have h₂ : 2*K*depth K (index n) ≤ index n := Nat.mul_div_le .. 
  apply Nat.le_of_mul_le_mul_right _ hk
  linarith only [h₁,h₂]

theorem prime_range (hk : 0 < K) (hn : 8*n+1 ≤ cutoff j ^ K)
    (hr : cutoff j ^ 2 ≤ root n) (hj : 3 ≤ j)
    (hx : upper (index n) ≤ X) (hx' : X ≤ 4*root n)
    (hp : p ∈ primesIn K (index n)) :
    p ∈ ps (cutoff j) X ∧ X ≤ p*cutoff j := by
  obtain ⟨hp,_,hu,hl⟩ := RedLog.mem_pool.mp hp
  have hh := depth_bound hk hn
  have h₁ := hr.trans_lt (bspec n).2
  rw [cutoff,← pow_mul] at h₁
  have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₁
  have h₃ : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₄ : cutoff j ≤ lower K (index n) :=
    Nat.pow_le_pow_right (by decide) (by omega : 2^j ≤ index n-depth K (index n))
  refine ⟨mem_ps.mpr ⟨h₄.trans_lt hl,hu.trans hx,hp⟩,?_⟩
  apply hx'.trans
  apply (Nat.mul_le_mul_left 4 (bspec n).2.le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ hl.le)
  rw [lower,cutoff,show (4:ℕ)=2^2 by rfl,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Central

end A262954
