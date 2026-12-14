import Mathlib

/-!
# OEIS A186188: definitions and a conditional density barrier

Source: https://oeis.org/A186188
Credit: @max-otc

Claim: with a(n) the least k ≥ 1 such that the k-th iterate of A156077 at n equals 1,
a(n) = floor(log_2 n) + 0 or +1, i.e. a(n) is Nat.log 2 n or Nat.log 2 n + 1.
Conventions: offset 1, the claim is for all n ≥ 1. k ≥ 1 is required (so a(1) = 1, as in the data).
A000002 (Kolakoski) is built by run-length generation; A156077(n) counts the k in 1..n with A000002(k) = 1.
-/

namespace OMA.S_oeis_a186188

/-- One generation step: append the next run (its length is read from the list at index i,
its symbol alternates, starting with 1 at even i). -/
def kolStep (s : List ℕ × ℕ) : List ℕ × ℕ :=
  (s.1 ++ List.replicate (s.1.getD s.2 1) (if s.2 % 2 = 0 then 1 else 2), s.2 + 1)

/-- The Kolakoski list after n generation steps, started from 1,2,2 with next run index 2. -/
def kolList (n : ℕ) : List ℕ := (kolStep^[n] ([1, 2, 2], 2)).1

/-- A000002(k), 1-indexed: 1,2,2,1,1,2,1,2,2,1,... -/
def kol (k : ℕ) : ℕ := (kolList k).getD (k - 1) 0

/-- A156077(n) = #{1 ≤ k ≤ n : A000002(k) = 1}. -/
def A156077 (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => kol k = 1)).card

/-- A186188(n) = least k ≥ 1 with A156077^(k)(n) = 1. -/
noncomputable def A186188 (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ A156077^[k] n = 1}


end OMA.S_oeis_a186188

open OMA.S_oeis_a186188

namespace A186188Work

lemma kol_one : kol 1 = 1 := by decide
lemma kol_two : kol 2 = 2 := by decide
lemma count_one : A156077 1 = 1 := by decide
lemma count_zero : A156077 0 = 0 := by decide

lemma count_mono : Monotone A156077 := by
  intro m n h
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h)

lemma count_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ A156077 n := by
  simpa [count_one] using count_mono hn

lemma count_le (n : ℕ) : A156077 n ≤ n := by
  unfold A156077
  calc
    _ ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma count_lt {n : ℕ} (hn : 1 < n) : A156077 n < n := by
  unfold A156077
  have hsub : (Finset.Icc 1 n).filter (fun k => kol k = 1) ⊂ Finset.Icc 1 n := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hm : 2 ∈ (Finset.Icc 1 n).filter (fun k => kol k = 1) := by
      rw [heq]
      simp only [Finset.mem_Icc]
      omega
    simp [kol_two] at hm
  simpa using Finset.card_lt_card hsub

lemma exists_hit (n : ℕ) (hn : 1 ≤ n) : ∃ k, A156077^[k] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact ⟨0, by simpa using he⟩
    · obtain ⟨k, hk⟩ := ih (A156077 n) (count_lt (by omega)) (count_pos hn)
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

lemma exists_positive_hit (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, 0 < k ∧ A156077^[k] n = 1 := by
  obtain ⟨k, hk⟩ := exists_hit n hn
  refine ⟨k + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', hk, count_one]

lemma hit_spec (n : ℕ) (hn : 1 ≤ n) :
    0 < A186188 n ∧ A156077^[A186188 n] n = 1 := by
  exact csInf_mem (exists_positive_hit n hn)

lemma hit_le {n k : ℕ} (hk : 0 < k) (hh : A156077^[k] n = 1) :
    A186188 n ≤ k := csInf_le (OrderBot.bddBelow _) ⟨hk, hh⟩

lemma hit_one : A186188 1 = 1 := by
  apply Nat.le_antisymm
  · exact hit_le (by omega) (by simpa using count_one)
  · exact (hit_spec 1 (by omega)).1

lemma hit_count_one {n : ℕ} (hf : A156077 n = 1) : A186188 n = 1 := by
  apply Nat.le_antisymm
  · exact hit_le (by omega) (by simpa using hf)
  · have hn : 1 ≤ n := by
      by_contra hh
      have : n = 0 := by omega
      simp [this, count_zero] at hf
    exact (hit_spec n hn).1

lemma hit_recurrence {n : ℕ} (hf : 1 < A156077 n) :
    A186188 n = A186188 (A156077 n) + 1 := by
  have hn : 1 ≤ n := le_trans (by omega : 1 ≤ A156077 n) (count_le n)
  obtain ⟨hk, hh⟩ := hit_spec (A156077 n) (by omega)
  apply Nat.le_antisymm
  · apply hit_le (by omega)
    simpa [Function.iterate_succ_apply] using hh
  · obtain ⟨hj, hjh⟩ := hit_spec n hn
    obtain ⟨j, hjj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A186188 n ≠ 0)
    rw [hjj, Function.iterate_succ_apply] at hjh
    have jpos : 0 < j := by
      by_contra hz
      have : j = 0 := by omega
      simp [this] at hjh
      omega
    have := hit_le jpos hjh
    omega

lemma iterate_le (k n : ℕ) : A156077^[k] n ≤ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (count_le _).trans ih

lemma iterate_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ A156077^[k] n := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact count_pos ih

lemma hit_iterate {k n : ℕ} (hm : 1 < A156077^[k] n) :
    A186188 n = k + A186188 (A156077^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hm ⊢
    have hf : 1 < A156077 n := lt_of_lt_of_le hm (iterate_le _ _)
    rw [hit_recurrence hf, ih hm]
    omega

def Claim : Prop := ∀ n : ℕ, 1 ≤ n →
    A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1

lemma hit_pow_bounds (hc : Claim) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ A186188 n ≤ 2 * n ∧ n < 2 ^ (A186188 n + 1) := by
  have hlo : Nat.log 2 n ≤ A186188 n := by rcases hc n hn with h | h <;> omega
  have hhi : A186188 n ≤ Nat.log 2 n + 1 := by rcases hc n hn with h | h <;> omega
  constructor
  · calc
      _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by omega) hhi
      _ = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ]; omega
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  · exact (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))

lemma iterate_distortion (hc : Claim) {k n : ℕ} (hm : 1 < A156077^[k] n) :
    2 ^ k * A156077^[k] n < 4 * n ∧ n < 4 * 2 ^ k * A156077^[k] n := by
  have hn : 1 ≤ n := by have := iterate_le k n; omega
  obtain ⟨hnu, hnl⟩ := hit_pow_bounds hc hn
  obtain ⟨hmu, hml⟩ := hit_pow_bounds hc (by omega : 1 ≤ A156077^[k] n)
  have hh := hit_iterate hm
  rw [hh, pow_add] at hnu
  rw [hh, add_assoc, pow_add, pow_succ] at hnl
  rw [pow_succ] at hml
  constructor
  · have := Nat.mul_lt_mul_of_pos_left hml (by positivity : 0 < 2 ^ k)
    nlinarith
  · have := Nat.mul_le_mul_left (2 ^ k) hmu
    nlinarith

lemma iterate_gt_one (hc : Claim) {k n : ℕ} (hn : 2 ^ (k+1) ≤ n) :
    1 < A156077^[k] n := by
  have hnp : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega) : 1 ≤ 2 ^ (k+1)) hn
  have hlog : k+1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  by_cases hk : k = 0
  · subst k
    simpa using (show 1 < n by norm_num at hn; omega)
  · by_contra hh
    have hp := iterate_pos k n hnp
    have he : A156077^[k] n = 1 := by omega
    have hl := hit_le (by omega : 0 < k) he
    rcases hc n hnp with h | h <;> omega

open Filter Topology

lemma iterate_tendsto (hc : Claim) (k : ℕ) :
    Tendsto (A156077^[k]) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨max (2 ^ (k+1)) (4 * 2 ^ k * b), ?_⟩
  intro n hn
  have hlarge : 2 ^ (k+1) ≤ n := (le_max_left _ _).trans hn
  have hnb : 4 * 2 ^ k * b ≤ n := (le_max_right _ _).trans hn
  have h := (iterate_distortion hc (iterate_gt_one hc hlarge)).2
  nlinarith [show 0 < 4 * 2 ^ k by positivity]

lemma iterate_ratio_limit (hc : Claim) {d : ℝ}
    (hd : Tendsto (fun n : ℕ => (A156077 n : ℝ) / n) atTop (𝓝 d)) (k : ℕ) :
    Tendsto (fun n : ℕ => (A156077^[k] n : ℝ) / n) atTop (𝓝 (d ^ k)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm
  | succ k ih =>
    have hh := (hd.comp (iterate_tendsto hc k)).mul ih
    rw [pow_succ']
    apply Tendsto.congr' _ hh
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    have hm : (A156077^[k] n : ℝ) ≠ 0 := by
      exact_mod_cast (by have := iterate_pos k n hn; omega : A156077^[k] n ≠ 0)
    field_simp

lemma iterate_ratio_bounds (hc : Claim) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (1/4 : ℝ) ≤ 2 ^ k * ((A156077^[k] n : ℝ) / n) ∧
      2 ^ k * ((A156077^[k] n : ℝ) / n) ≤ 4 := by
  filter_upwards [eventually_ge_atTop (2 ^ (k+1))] with n hn
  have hp : 0 < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hh := iterate_distortion hc (iterate_gt_one hc hn)
  have h1 : (2 : ℝ)^k * (A156077^[k] n : ℝ) < 4 * n := by exact_mod_cast hh.1
  have h2 : (n : ℝ) < 4 * 2 ^ k * (A156077^[k] n : ℝ) := by exact_mod_cast hh.2
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith
  · apply (div_le_iff₀ hp).mpr
    linarith

lemma claim_forces_frequency_value (hc : Claim) {d : ℝ}
    (hd : Tendsto (fun n : ℕ => (A156077 n : ℝ) / n) atTop (𝓝 d)) :
    d = 1/2 := by
  have hbounds : ∀ k : ℕ, (1/4 : ℝ) ≤ (2*d)^k ∧ (2*d)^k ≤ 4 := by
    intro k
    have ht := (tendsto_const_nhds (x := (2 : ℝ)^k)).mul (iterate_ratio_limit hc hd k)
    rw [← mul_pow] at ht
    exact ⟨ge_of_tendsto ht ((iterate_ratio_bounds hc k).mono fun _ h => h.1),
      le_of_tendsto ht ((iterate_ratio_bounds hc k).mono fun _ h => h.2)⟩
  have hd0 : 0 ≤ 2*d := by have := (hbounds 1).1; norm_num at this; linarith
  have he : 2*d = 1 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with h | h
    · have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hd0 h
      have := ge_of_tendsto hz (Eventually.of_forall fun k => (hbounds k).1)
      norm_num at this
    · have ht := tendsto_pow_atTop_atTop_of_one_lt h
      have hg : ∀ᶠ k : ℕ in atTop, (5 : ℝ) ≤ (2*d)^k :=
        (tendsto_atTop.mp ht) 5
      obtain ⟨k, hk⟩ := hg.exists
      have := (hbounds k).2
      linarith
  linarith

/-- The exact proposed iteration law implies the value part of the
Oldenburger--Kolakoski frequency conjecture, conditional on existence. -/
theorem barrier :
    (∀ n : ℕ, 1 ≤ n →
      A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1) →
    ∀ d : ℝ,
      Tendsto (fun n : ℕ => (A156077 n : ℝ) / n) atTop (𝓝 d) →
      d = 1 / 2 := by
  intro hc d hd
  exact claim_forces_frequency_value hc hd

end A186188Work
