import System
namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

lemma seq_pos {i : ℕ} (hi₀ : 50 ≤ i) (hh : i ≤ 2400) (up : Bool) :
    1 ≤ seq up i := by
  rcases hh.eq_or_lt with he|he
  · subst i
    cases up <;> simp [seq,last.1,last.2.1]
  have ht := table (⟨i-50,by omega⟩ : Fin 2350)
  rw [show (⟨i-50,by omega⟩ : Fin 2350).val+50 = i by dsimp;omega] at ht
  cases up
  · change 1 ≤ lo i
    rcases ht.2.1 with h|h
    · rw [h];decide
    by_contra! hh
    have h1 := h.2
    rw [show lo i = 0 by omega,mul_zero] at h1
    omega
  · change 1 ≤ hi i
    by_contra! hh
    have h1 := ht.1
    rw [show hi i = 0 by omega,mul_zero] at h1
    omega

lemma absolute_start :
    ∀ᶠ B : ℕ in atTop, ∀ n X M a : ℕ, 0 < M → M ≤ X → (∀ p ∈ small B, M.Coprime p) →
      ∀ s : ℝ, 0 < s → s*log B ≤ log ((X:ℝ)/M) →
      ∀ up : Bool, drift up n X M a B ≤ mass n X M B * ((101/10)/s)^10 := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop (16700+100*A))]
    with B hB hh
  intro n X M a hM hX hc s hs hsize up
  have hb0 : 0 < B := lt_of_lt_of_le (by decide : 0 < 100) (hb B hB).1
  have hd := (W_bds hb0).2
  have hw := W_pos B
  have hl : 0 < log B := by linarith
  have h1 : W B ≤ 101/100 * log B := by linarith
  have h2 : W B+A ≤ 101/100 * log B := by linarith
  have err : Sift.F A (W B) (1+log ((X:ℝ)/M)) ≤ ((101/10)/s)^10 := by
    unfold Sift.F
    calc
      _ ≤ 10^10*(101/100*log B)^9*(101/100*log B)/(s*log B)^10 := by gcongr;linarith
      _ = _ := by field_simp; norm_num
  have hh' := (h n X B hB M a hM hX hc).trans (mul_le_mul_of_nonneg_left err (mass_nn ..))
  change |_-mass n X M B| ≤ _ at hh'
  cases up
  · exact (le_abs_self _).trans ((abs_sub_comm ..).le.trans hh')
  · exact (le_abs_self _).trans hh'

lemma top {c : ℝ} (hc : bot ≤ c) : ∀ᶠ B : ℕ in atTop, level c 2400 B := by
  filter_upwards [absolute_start] with B h
  intro n X M a hM hX hco hs up
  push_cast at hs
  apply (h n X M a hM hX hco 60 (by norm_num) (by linarith) up).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  cases up <;> norm_num [seq,last.1,last.2.1,bot,Sift.unit]


lemma start_large {c : ℝ} (hc : (101/10)^10 ≤ c) : holds c := by
  filter_upwards [absolute_start, eventually_ge_atTop 1] with B h hb
  intro i hi n X M a hM hX hco hs up
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have h3 : (50:ℝ) ≤ i := by exact_mod_cast h1
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  apply (h n X M a hM hX hco 1 (by norm_num) (by nlinarith) up).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  rw [div_one]
  exact hc.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ (101/10)^10).trans hc)
    (by exact_mod_cast seq_pos h1 h2 up))

lemma upgrade {c : ℝ} (hc : bot ≤ c) (h : holds (c+delta)) : holds c := by
  apply (Filter.eventually_all_finset _).mpr
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rcases h2.eq_or_lt with e|e
  · subst i;exact top hc
  · exact next_level hc h h1 e

theorem bootstrapped : holds bot := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((101/10:ℝ)^10-bot)/delta)
  have hh (m : ℕ) : holds (bot+(m:ℝ)*delta) → holds bot := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact fun h => ih (upgrade (le_add_of_nonneg_right (mul_nonneg (by positivity) delta_pos.le)) h)
  apply hh k
  apply start_large
  linarith [(div_lt_iff₀ delta_pos).mp hk]


def eps (s : ℕ) := bot * hi s
def margin (t : ℕ) := ∀ n X M a s : ℕ, 0 < M → 50 ≤ s → s ≤ 2400 → M*t^s ≤ X →
    (∀ p ∈ small (t^40), M.Coprime p) →
    (((survivors n X (small (t^40)) M a).card : ℝ) - (X:ℝ)/M * density n (small (t^40)) ≤
      (X:ℝ)/M * density n (small (t^40)) * eps s) ∧
    ((X:ℝ)/M * density n (small (t^40)) - ((survivors n X (small (t^40)) M a).card : ℝ) ≤
      (X:ℝ)/M * density n (small (t^40)) * (bot * lo s))

theorem margin_large : ∀ᶠ t : ℕ in atTop, margin t := by
  have hp : Tendsto (fun t : ℕ => t^40) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hp.eventually bootstrapped,eventually_ge_atTop 2] with t h ht
  intro n X M a s hm h1 h2 hx hc
  have h3 : M ≤ X := (Nat.le_mul_of_pos_right M (by positivity : 0 < t^s)).trans hx
  have h4 : (t:ℝ)^s ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity),mul_comm];exact_mod_cast hx
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have h6 : (s:ℝ)*log (↑(t^40:ℕ):ℝ) ≤ 40*log ((X:ℝ)/M) := by
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    linarith
  have hd := h s (mem_Icc.mpr ⟨h1,h2⟩) n X M a hm h3 hc h6
  exact ⟨hd true,hd false⟩

end
end A270706.Grid
