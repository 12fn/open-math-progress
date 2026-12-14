import BaseGlue
import Base
import SmallUpper
set_option maxHeartbeats 0
namespace Lower
open OMA.S_oeis_a338024

theorem path_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    (n : ℕ) {ks : List (Fin n)} (hp : Path (fun _ => 0) (fun _ => 1) ks) :
    predicted n ≤ ks.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · exact small_lower hb hn hp
    by_cases hten : n = 10
    · subst n
      exact ten_lower hb hp.solvable
    have h₂ := ih (n-2) (by omega) (hp.trim 2)
    have h₃ := ih (n-3) (by omega) (hp.trim 3)
    have h₄ := ih (n-4) (by omega) (hp.trim 4)
    change predicted (n-2) ≤ count 2 ks at h₂
    change predicted (n-3) ≤ count 3 ks at h₃
    change predicted (n-4) ≤ count 4 ks at h₄
    have hw : (ks.length : ℤ) ≥ 32 + count 2 ks + 2*count 3 ks + 2*count 4 ks := by
      obtain ⟨j, rfl⟩ : ∃ j, n = 6+(j+1) := ⟨n-7, by omega⟩
      exact weighted_lower hg (by omega) hp
    have hrec : predicted n = predicted (n-2) + 2*predicted (n-3) + 2*predicted (n-4) + 32 := by
      by_cases h9 : n = 9
      · subst n; decide
      · exact predicted_posrec n (by omega)
    omega

theorem solvable_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    {n m : ℕ} (h : Solvable n m) : predicted n ≤ m := by
  obtain ⟨ks, hlen, hp⟩ := path_of_solvable h
  simpa [hlen] using path_lower hg hb n hp

theorem attaining_budget (n : ℕ) : ∃ m ≤ predicted n, Solvable n m := by
  by_cases hn : n < 8
  · exact ⟨predicted n, le_rfl, small_solvable n hn⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  have hupper := A338024H2.proof_H2 (fun k => (predicted k : ℤ)) predicted_base predicted_tail j (by omega)
  obtain ⟨u, l, r, hclear, hl, hr, hlen⟩ := hupper
  apply OMA.R_oeis_a338024_R1.gate_iff.mpr
  refine ⟨u, l, r, hclear, hl, hr, ?_⟩
  exact le_of_eq (by exact_mod_cast hlen)

theorem actual_eq_predicted (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    (n : ℕ) : a n = predicted n := by
  obtain ⟨m, hle, hm⟩ := attaining_budget n
  have hmem : Solvable n (a n) := by
    exact Nat.sInf_mem (s := {k : ℕ | Solvable n k}) ⟨m, hm⟩
  apply Nat.le_antisymm
  · exact (Nat.sInf_le (s := {k : ℕ | Solvable n k}) hm).trans hle
  · exact solvable_lower hg hb hmem

open PowerSeries in
theorem completed (hb : ∀ s, BaseCert.good s) :
    (∀ n : ℕ, 11 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - 2 * a (n - 5)) ∧
    (PowerSeries.mk fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - X - 2 * X ^ 3)) =
      X * (1 + 5 * X + 8 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 6 - 4 * X ^ 8 + 4 * X ^ 9
        - 4 * X ^ 10) := by
  have ha := actual_eq_predicted Cert.good_all hb
  constructor
  · intro n hn
    simp only [ha]
    exact predicted_tail n hn
  · simp only [ha]
    exact OMA.R_oeis_a338024_R1.recurrence_and_initial_imply_series
      (fun n => (predicted n : ℤ)) predicted_base predicted_tail
end Lower
#print axioms Lower.completed

#check Lower.completed BaseCert.good_all
#print axioms BaseCert.good_all
theorem OMA.preview : type_of% @OMA.S_oeis_a338024.main := Lower.completed BaseCert.good_all
#print axioms OMA.preview
