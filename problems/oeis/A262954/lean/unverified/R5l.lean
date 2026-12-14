import R5k
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
variable {F : Pattern}
variable {r₁ r₂ E₁ E₂ : ℝ}

def Both (F : Pattern) (Y N : ℕ) (c : ℝ) := ∀ (h : Bool) (W : ℝ), start h ≤ level c N W →
  Control h F N (allowance h c N W) (costBound Y N W)

theorem Both.first (F : Pattern) (Y : ℕ) (hc : 0 < c) : Both F Y Y c := fun h W hx =>
  (crude h F Y).weaken (pay_nn hc hx) (cost_base Y (level_forces hc hx).le)

theorem Both.skip (hn : Both F Y N c) (hp : N+1 ∉ primes (N+1)) :
    Both F Y (N+1) c := by
  intro h W hx
  simp only [level,B_skip hp] at hx
  simp only [allowance,level,costBound,B_skip hp]
  exact Control.same (primes_none hp) (hn h W hx)

theorem Both.child (hn : Both F Y N c) (hc : 0 < c) (h : Bool) (w : ℝ)
    (hw : (start h:ℝ) ≤ level c N w + 25) :
    Control (!h) F N (charge h (level c N w) * (25/B N)) (costBound Y N w) := by
  have ht := Control.trivial F N (cost_pos Y N w).le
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

theorem level_old (hc : 0 < c) (hp : N+1 ∈ primes (N+1))
    (hx : start h ≤ level c (N+1) W) : level c (N+1) W ≤ level c N W := by
  rw [← sub_nonneg,level_drop c W hp]
  exact mul_nonneg (level_pos hc (level_forces hc hx) _).le (g_range hp).1.le

theorem pay_step (hc : 0 < c) (hp : N+1 ∈ primes (N+1))
    (hx : start h ≤ level c (N+1) W) (hu : level c N W ≤ level c N w + 25) :
    allowance h c N W + g (N+1)*(charge h (level c N w)*(25/B N)) ≤
      allowance h c (N+1) W := by
  have hw := level_forces hc hx
  have he := mul_le_mul_of_nonneg_right
    (profile_step hx (level_old hc hp hx) hu) (div_nonneg hc.le hw.le)
  rw [level_drop c W hp] at he
  rw [allowance,allowance,← level_scaled hc hw]
  linarith only [he]


theorem Both.step (hn : Both F Y N c) (hc : 0 < c)
    (hl : Real.log (N+1:ℕ) ≤ c*B N) : Both F Y (N+1) c := by
  by_cases hp : N+1 ∈ primes (N+1)
  · intro h W hx
    have hv := hx.trans (level_old hc hp hx)
    have hu := level_next hc hl W
    exact (Control.join hp (hn h W hv) (hn.child hc h _ (hv.trans hu))).weaken
      (pay_step hc hp hx hu) (cost_step Y W hp)
  exact hn.skip hp

theorem sieve (F : Pattern) (hc : 0 < c) (hy : Y ≤ N)
    (hl : ∀ t ≥ Y, Real.log (t+1:ℕ) ≤ c*B t) : Both F Y N c := by
  induction N, hy using Nat.le_induction with
  | base => exact Both.first F Y hc
  | succ t ht ih => exact ih.step hc (hl t ht)

def paddedPattern (n : ℕ) : Pattern where
  f p j := if j ∈ padded n p then 1 else 0
  nn _ _ _ _ := by split <;> norm_num
  le _ _ _ _ := by split <;> norm_num
  total p hp := by
    rw [← sum_filter,show (range p).filter (fun j => j ∈ padded n p) = padded n p from
      filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (pad_spec n hp).2.1),
      sum_const,(pad_spec n hp).2.2]
    norm_num

theorem pass_padded (n N x : ℕ) :
    pass (paddedPattern n) N x = if ∀ p ∈ primes N, x%p ∉ padded n p then 1 else 0 := by
  split
  next h => exact prod_eq_one fun p hp => by simp [paddedPattern,h p hp]
  next h =>
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    exact prod_eq_zero hp (by simp [paddedPattern,he])

variable {n : ℕ}
theorem count_live (n N H : ℕ) :
    count (paddedPattern n) N (phase n) 2 H = (live n N H).card := by
  simp only [count,live,survivors,pass_padded,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem allowance_low (hc : 0 < c) (hx : 52 ≤ level c N W) :
    allowance false c N W ≤ 0.98/B N := by
  have hl : (start false:ℝ) ≤ level c N W := by norm_num [start]; linarith
  have hw := level_forces hc hl
  have he : profile false (level c N W) ≤ 0.0392 * level c N W := by
    linarith only [profile_target hx,hx]
  have hu := mul_le_mul_of_nonneg_right he (div_nonneg hc.le hw.le)
  rw [mul_assoc,level_scaled hc hw] at hu
  exact hu.trans (le_of_eq (by ring))

theorem raw_lower (hn : Both (paddedPattern n) Y N c) (hc : 0 < c) (hx : 52 ≤ level c N W) (H : ℕ) :
    0.02 * (H:ℝ) ≤ ((live n N H).card + costBound Y N W)*B N := by
  have he := hn false W (by norm_num [start]; linarith) (phase n) 2 H
    (fun _ hp => prime_odd hp) H (Nat.cast_nonneg _) (by norm_num)
  rw [count_live,dir,if_neg (by decide : ¬ false = true)] at he
  have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_left (allowance_low hc hx)
    (Nat.cast_nonneg _)) le_rfl)
  rw [← div_le_iff₀ (B_pos N)]
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

end
end Linear



end A262954
