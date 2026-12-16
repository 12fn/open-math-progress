import Residue
import Hyper
namespace A270706
open Finset
noncomputable section

def shortAvg (n T : ℕ) : ℝ := ∑ d ∈ Icc 1 T, (chi d:ℝ) * ((rootsAt n d).card:ℝ) / d
def shortSum (n T X : ℕ) (A : ℤ) : ℝ := ∑ d ∈ Icc 1 T, chi d * incidences n d X A

lemma short_error {T : ℕ} (ht : 2 ≤ T) (n X : ℕ) (A : ℤ) :
    |shortSum n T X A - X*shortAvg n T| ≤ T * penalty T := by
  rw [shortAvg,shortSum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (root_sum ht le_rfl n)
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [show (chi d:ℝ) * incidences n d X A - X*(chi d * ((rootsAt n d).card:ℝ)/d) =
      (chi d:ℝ)*(incidences n d X A - ((rootsAt n d).card:ℝ)*(X/d:ℝ)) by ring,abs_mul]
  exact (mul_le_mul (chi_abs d) (incidences_error hd0 n X A) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

def pointsIn (A : ℤ) (X : ℕ) : Finset ℤ := (range X).image fun i : ℕ => A+i+1

lemma pointsIn_sum {G : Type*} [AddCommMonoid G] (A : ℤ) (X : ℕ) (f : ℤ → G) :
    ∑ x ∈ pointsIn A X, f x = ∑ i ∈ range X, f (A+i+1) :=
  sum_image (by intro i _ j _ h; dsimp at h; omega)

lemma short_eq {n X : ℕ} {A : ℤ} (hp : ∀ x ∈ pointsIn A X, 0 < shift n x) (T : ℕ) :
    shortSum n T X A = ∑ x ∈ pointsIn A X, (truncSum T (shift n x).toNat:ℝ) := by
  rw [pointsIn_sum]
  unfold shortSum incidences
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hx := hp _ (mem_image.mpr ⟨i,hi,rfl⟩)
  rw [truncSum,Int.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  have he : d ∣ (shift n (A+i+1)).toNat ↔ (d:ℤ) ∣ shift n (A+i+1) := by
    rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hx.le]
  simp [he,hit]

lemma score_subset {n : ℕ} {s : Finset ℤ} (h : s ⊆ active n) :
    ∑ x ∈ s, (total (shift n x).toNat - axisCount (shift n x).toNat) ≤ score n := by
  refine sum_le_sum_of_subset_of_nonneg h ?_
  intro x hx _
  have h1 := (mem_filter.mp hx).2.2
  have h2 := shift_mod n x
  rw [← positive_card (show (shift n x).toNat % 8 = 1 by omega)]
  positivity

def longSum (n T X : ℕ) (A : ℤ) : ℝ :=
  ∑ x ∈ pointsIn A X, ((wings n T x:ℝ) - axisCount (shift n x).toNat)

lemma bounded_score {n T X : ℕ} {A : ℤ} (ha : pointsIn A X ⊆ active n)
    (ht : ∀ x ∈ pointsIn A X, T + bend x < cutoff n) :
    2*shortSum n T X A + longSum n T X A ≤ score n := by
  have hp (x : ℤ) (hx : x ∈ pointsIn A X) := (mem_filter.mp (ha hx)).2.2
  rw [short_eq hp,longSum,mul_sum,←sum_add_distrib]
  apply le_trans _ (Int.cast_le.mpr (score_subset ha))
  rw [Int.cast_sum]
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  rw [Int.cast_sub,wings_eq (hp x hx) (ht x hx)]
  push_cast
  ring

theorem pointwise_obstruction {n T X : ℕ} {A : ℤ} (ha : pointsIn A X ⊆ active n)
    (ht : ∀ x ∈ pointsIn A X, T + bend x < cutoff n) (h : 2 ≤ T)
    (hf : ¬DoubleRep n) :
    2*X*shortAvg n T + longSum n T X A ≤ 2+2*T*penalty T := by
  have hd := (score_four n).not.mpr hf
  have hh : score n ≤ 2 := by rw [score_eq] at hd ⊢; omega
  have hh' : (score n:ℝ) ≤ 2 := by exact_mod_cast hh
  linarith [bounded_score ha ht,(abs_le.mp (short_error h n X A)).1]

end
end A270706
