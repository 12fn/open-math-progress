import R5af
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

def Valid (Y N : ℕ) (c : ℝ) := ∀ (h : Bool) (W : ℝ), start h ≤ level c N W →
  Reliable h N (reach Y W) (allowance h c N W)

theorem Valid.first (Y : ℕ) (hc : 0 < c) : Valid Y Y c := by
  intro h W hx
  have hv := level_forces hc hx
  exact (Progressions.first h Y).weaken (le_mul_of_one_le_right (initial_pos Y).le
    (Real.one_le_exp hv.le)) (pay_nn hc hx)

theorem Valid.skip (hn : Valid Y N c) (hp : N+1 ∉ primes (N+1)) :
    Valid Y (N+1) c := by
  intro h W hx
  simp only [Linear.level,B_skip hp] at hx
  simp only [allowance,Linear.level,B_skip hp]
  exact (hn h W hx).skip hp

theorem Valid.child (hn : Valid Y N c) (hc : 0 < c) (h : Bool) (w : ℝ)
    (hw : (start h:ℝ) ≤ level c N w + 25) :
    Reliable (!h) N (reach Y w) (charge h (level c N w) * (25/B N)) := by
  have ht := zero_bound (reach Y w) N
  have he : 1/25 * (25/B N) = 1/B N := by ring
  cases h
  · have ha : (start true:ℝ) ≤ level c N w := by
      norm_num [start] at hw ⊢
      linarith
    rw [charge,if_neg (by decide : ¬ false = true),charge_eq hc (level_forces hc ha)]
    exact hn true w ha
  rw [charge,if_pos rfl]
  split
  next hu =>
    have ha : (start false:ℝ) ≤ level c N w := by simpa [start] using hu
    rw [min_mul_of_nonneg _ _ (div_nonneg (by norm_num) (B_pos N).le),he,
      charge_eq hc (level_forces hc ha)]
    exact ht.min (hn false w ha)
  rw [he]
  exact ht

theorem Valid.step (hn : Valid Y N c) (hc : 0 < c)
    (hl : Real.log (N+1:ℕ) ≤ c*B N) : Valid Y (N+1) c := by
  by_cases hp : N+1 ∈ primes (N+1)
  · intro h W hx
    have hv := hx.trans (level_old hc hp hx)
    have hu := level_next hc hl W
    have hb := hn.child hc h _ (hv.trans hu)
    rw [reach_div (Nat.succ_pos N)] at hb
    exact (Reliable.join hp (hn h W hv) hb).weaken le_rfl (pay_step hc hp hx hu)
  exact hn.skip hp

theorem weighted (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    Valid Y N (coeff Y) := by
  have hc := coeff_pos (by linarith [log_huge hl] : 0 < Real.log Y)
  induction N, hn using Nat.le_induction with
  | base => exact Valid.first Y hc
  | succ t ht ih => exact ih.step hc (scale_lo hy hl ht)

end
end Progressions



end A262954
