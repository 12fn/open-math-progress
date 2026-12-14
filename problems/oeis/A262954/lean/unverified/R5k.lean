import R5j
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

theorem Control.residue (hc : Control h F N r₁ E₁) (hp : p ∈ primes p)
    (hn : N < p) (hk : ∀ q ∈ insert p (primes N), q.Coprime k)
    (ht : 0 ≤ t) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) (hr : r < p) :
    dir h (removed F N p a k H r - t/(p:ℝ)/B N) ≤ t/(p:ℝ)*r₁ + E₁ := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=a) (hk p (mem_insert_self ..)) hr
  simp only [removed,he,sum_class _ _ _ _ hj]
  exact hc _ _ _ (fun q hq => Nat.coprime_mul_iff_right.mpr
    ⟨hk q (mem_insert_of_mem hq),before hp hn hq⟩) _ (by positivity) (length_round hp hh)

theorem Control.join (hp : N+1 ∈ primes (N+1)) (ha : Control h F N r₁ E₁)
    (hb : Control (!h) F N r₂ E₂) :
    Control h F (N+1) (r₁ + g (N+1)*r₂) (E₁+2*E₂) := by
  intro a k H hk t ht hh
  rw [delta_hit hp,dir_sub,dir_sum]
  rw [primes_hit hp] at hk
  have hu := ha a k H (fun q hq => hk q (mem_insert_of_mem hq)) t ht hh
  have hv := sum_le_sum (s:=range (N+1)) fun r hr =>
    mul_le_mul_of_nonneg_left
      (hb.residue hp (Nat.lt_succ_self N) hk ht hh a (mem_range.mp hr))
      (F.nn (N+1) hp r (mem_range.mp hr))
  rw [← sum_mul,F.total _ hp] at hv
  simp only [dir_weight]
  apply (add_le_add hu hv).trans
  unfold g
  exact le_of_eq (by ring)

theorem crude (h : Bool) (F : Pattern) (N : ℕ) : Control h F N 0 (2*3^N) := by
  induction N generalizing h with
  | zero => simpa using control_zero h F
  | succ N ih =>
    by_cases hp : N+1 ∈ primes (N+1)
    · apply (Control.join hp (ih h) (ih (!h))).weaken
      · simp
      exact le_of_eq (by ring)
    apply (Control.same (primes_none hp) (ih h)).weaken le_rfl
    rw [pow_succ]
    linarith [show 0 ≤ (3:ℝ)^N by positivity]


def costBound (Y N : ℕ) (W : ℝ) := 2*3^Y * Real.exp W * B N

theorem cost_pos (Y N : ℕ) (W : ℝ) : 0 < costBound Y N W :=
  mul_pos (by positivity) (B_pos _)

theorem cost_base (Y : ℕ) (hw : 0 ≤ W) :
    2*3^Y ≤ costBound Y Y W :=
  (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hw)).trans
    (le_mul_of_one_le_right (by positivity) (B_ge _))

theorem cost_step (Y : ℕ) (W : ℝ) (hp : N+1 ∈ primes (N+1)) :
    costBound Y N W + 2 * costBound Y N (W-Real.log (N+1:ℕ)) ≤ costBound Y (N+1) W := by
  have ht : (0:ℝ) < ↑(N+1) := by positivity
  rw [costBound,costBound,costBound,B_hit hp,Real.exp_sub,Real.exp_log ht]
  have he := mul_le_mul_of_nonneg_left
    ((log_odds_range hp).1.trans (log_odds_range hp).2) (cost_pos Y N W).le
  rw [g,costBound] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def level (c : ℝ) (N : ℕ) (W : ℝ) := 25*W/c/B N

def allowance (h : Bool) (c : ℝ) (N : ℕ) (W : ℝ) :=
  profile h (level c N W) * (c/W)

theorem level_pos (hc : 0 < c) (hw : 0 < W) (N : ℕ) :
    0 < level c N W := div_pos (by positivity) (B_pos N)

theorem level_forces (hc : 0 < c) (hx : start h ≤ level c N W) : 0 < W := by
  have hp : (25:ℝ) ≤ start h := by exact_mod_cast start_big h
  have ht := hp.trans hx
  rw [level,le_div_iff₀ (B_pos N),le_div_iff₀ hc] at ht
  linarith [mul_pos (B_pos N) hc]

theorem level_scaled (hc : 0 < c) (hw : 0 < W) (N : ℕ) :
    level c N W * (c/W) = 25/B N := by
  rw [level]
  field_simp

theorem charge_eq (hc : 0 < c) (hw : 0 < W) (h : Bool) (N : ℕ) :
    (profile h (level c N W) / level c N W) * (25/B N) = allowance h c N W := by
  rw [← level_scaled hc hw,← mul_assoc,div_mul_cancel₀ _ (level_pos hc hw N).ne']
  rfl

theorem pay_nn (hc : 0 < c) (hx : start h ≤ level c N W) :
    0 ≤ allowance h c N W := mul_nonneg (profile_nn hx) (div_nonneg hc.le (level_forces hc hx).le)

theorem level_drop (c W : ℝ) (hp : N+1 ∈ primes (N+1)) :
    level c N W - level c (N+1) W = level c N W * g (N+1) := by
  unfold level
  rw [div_eq_mul_inv _ (B (N+1)),invB_hit hp]
  ring

theorem level_next (hc : 0 < c) (hl : Real.log p ≤ c*B N) (W : ℝ) :
    level c N W ≤ level c N (W-Real.log p) + 25 := by
  rw [level,level,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (B_pos N),← sub_div,div_le_iff₀ hc]
  linarith only [hl]

end
end Linear



end A262954
