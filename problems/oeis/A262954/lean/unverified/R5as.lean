import R5ar
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}
open RootMoment (drift_split recips_upper worst)

open Progressions (delta)

def Trouble (n r : ℕ) := ∃ d ⊆ primes (last r), modulus d ≤ r^3605 ∧
  ∃ i < modulus d, ∃ U ∈ ({middle r,top r}:Finset ℕ),
    quota (span r) (last r) / (modulus d:ℝ) < |delta n (span r) (modulus d) i (last r) U|

theorem Strong.issue (hg : Strong Y r) (hl : bottom r ≤ n) (hu : n < bottom (r+1))
    (hq : Quiet n r) (hf : ¬GoalAt n) : Trouble n r := by
  have ht := hg.test hl hu (hq.mild hg.toSetUp) (hq.small hg.toSetUp)
  obtain ⟨d,hd,ha,he⟩ := ht.forced hf
  exact ⟨d,hd,by exact_mod_cast ha.trans hg.reach_bound,he⟩

theorem Strong.minimum (hg : Strong Y r) (hp : 0 < m) (hm : m ≤ r^3605) :
    (r:ℝ)^3 ≤ quota (span r) (last r) / (m:ℝ) := by
  have hv : (0:ℝ) < m := by exact_mod_cast hp
  have hb := B_pos (last r)
  have ha : (m:ℝ) ≤ (r:ℝ)^3605 := by exact_mod_cast hm
  rw [quota,span,Nat.cast_pow,le_div_iff₀ hv,le_div_iff₀ (by positivity)]
  have hk : (1000:ℝ) ≤ r := by exact_mod_cast hg.kilo
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul hk hg.toSetUp.B_square (sq_nonneg _) (Nat.cast_nonneg _))
    (by positivity) (by positivity)).trans
  rw [← pow_add,← mul_assoc,← pow_succ,← pow_succ]
 
theorem criterion {F : ℕ → ℕ → Prop}
    (hs : ∀ Y r n, Strong Y r → bottom r ≤ n → n < bottom (r+1) →
      Quiet n r → ¬GoalAt n → Trouble n r → F n r) :
    ∃ J, ∀ X ≥ J, (#{n ∈ Ico J X | ¬GoalAt n ∧
      ¬∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ F n r})^4 ≤ X^3 := by
  obtain ⟨Y,k,hk⟩ := strong_start
  obtain ⟨K,hK⟩ := exceptional
  refine ⟨max (bottom k) K,fun X hx => ?_⟩
  apply le_trans _ (hK X ((le_max_right ..).trans hx))
  apply Nat.pow_le_pow_left _ 4
  apply card_le_card
  intro n hn
  obtain ⟨ht,hf,hd⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨r,hr,ha,hb⟩ := greedy_step bottom bottom_ge ((le_max_left ..).trans hl)
  have hg := hk.mono hr
  refine mem_filter.mpr ⟨mem_range.mpr hu,r,ha,hb,fun hq => ?_⟩
  exact hd ⟨r,ha,hb,hs Y r n hg ha hb hq hf (hg.issue ha hb hq hf)⟩

theorem forced_or_rare :
    ∃ J, ∀ X ≥ J, (#{n ∈ Ico J X | ¬GoalAt n ∧
      ¬∃ r, bottom r ≤ n ∧ n < bottom (r+1) ∧ Trouble n r})^4 ≤ X^3 :=
  criterion (fun _ _ _ _ _ _ _ _ ht => ht)

end
end Calibrated



end A262954
