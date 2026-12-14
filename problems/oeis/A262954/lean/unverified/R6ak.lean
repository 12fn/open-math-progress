import R6aj
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
open Bands (freq modSet)
open MainWeight (cap)
variable {d a₀ b₀ : ℕ}
open Bands (span' threshold)

theorem gain_pos (K L : ℕ) : 0 < gain K L :=
  pow_pos (div_pos (price_pos ..) (by positivity)) _

theorem ratio_gain (hu : (cells L L:ℝ)*4^L ≤ 2^a₀ * spare L) (d : ℕ) :
    tol ((d+a₀)*L) ≤ gain (2^d*L) L := by
  have h₀ : cells (2^d*L) L ≤ 2^d*cells L L := by
    unfold cells
    nlinarith only [Nat.one_le_pow d 2 (by decide)]
  have h₁ : 0 < (cells (2^d*L) L:ℝ) := by exact_mod_cast cells_pos .. 
  rw [tol,gain,pow_mul,← one_pow L (M:=ℝ),← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [price,div_div] 
  have hh : (cells (2^d*L) L:ℝ) ≤ (2:ℝ)^d*cells L L := by exact_mod_cast h₀
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^d)])

theorem gain_scale (L : ℕ) : ∃ d : ℕ, tol (2^d) ≤ gain (2^d*L) L / 2 := by
  obtain ⟨a₀,h⟩ := pow_unbounded_of_one_lt ((cells L L:ℝ)*4^L / spare L)
    (by norm_num : (1:ℝ) < 2)
  have hu := ((div_lt_iff₀ (spare_pos L)).mp h).le
  let d := 10 + a₀ + 2*L
  refine ⟨d,?_⟩
  have he : (d+a₀)*L + 1 ≤ 2^d := by
    apply le_trans _ (Loss.square_le_pow (show 10 ≤ d by unfold d;omega))
    have ha : a₀ ≤ d := by unfold d;omega
    have hb : 2*L ≤ d := by unfold d;omega
    nlinarith
  apply le_trans _ (div_le_div_of_nonneg_right (ratio_gain hu d) (by norm_num : (0:ℝ) ≤ 2))
  rw [tol,tol,div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by rw [← pow_succ];exact pow_le_pow_right₀ (by norm_num) he)

end
end Joint

end A262954
