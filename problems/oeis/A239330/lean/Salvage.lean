import Mathlib

/-!
# Prime counts in intervals centered at half a prime multiple

Source: https://oeis.org/A239330 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239330

/-- A239330, indexed from 1. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 3 n).filter fun p =>
    p.Prime ∧ (Nat.primeCounting (n * (p + 1) / 2) -
      Nat.primeCounting (n * (p - 1) / 2)).Prime).card

end OMA.S_oeis_a239330

namespace A239330
open OMA.S_oeis_a239330
open Nat (primeCounting)

def C (j n : ℕ) := primeCounting ((j+1)*n) - primeCounting (j*n)

def hits (n : ℕ) := (Finset.Icc 3 n).filter fun p =>
  p.Prime ∧ (primeCounting (n * (p+1) / 2) - primeCounting (n * (p-1) / 2)).Prime

theorem hit_iff (n j : ℕ) : 2*j+1 ∈ hits n ↔
    1 ≤ j ∧ 2*j+1 ≤ n ∧ (2*j+1).Prime ∧ (C j n).Prime := by
  have hu : n * (2*j+1+1) / 2 = (j+1)*n := by
    rw [show n * (2*j+1+1) = (j+1)*n*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hl : n * (2*j+1-1) / 2 = j*n := by
    rw [Nat.add_sub_cancel, show n * (2*j) = j*n*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [hits, Finset.mem_filter, Finset.mem_Icc, hu, hl, C, and_assoc]
  rw [show 3 ≤ 2*j+1 ↔ 1 ≤ j by omega]

def SunOdd : Prop := ∀ n : ℕ, 3 < n → ∃ p : ℕ, Odd p ∧ p.Prime ∧ p ≤ n ∧
  (primeCounting ((p+1)/2*n) - primeCounting ((p-1)/2*n)).Prime

theorem hit_odd {p n : ℕ} (hp : p ∈ hits n) : Odd p := by
  obtain ⟨h, hprime, _⟩ := Finset.mem_filter.mp hp
  have := (Finset.mem_Icc.mp h).1
  exact hprime.odd_of_ne_two (by omega)

theorem positive_iff_sun : (∀ n : ℕ, 3 < n → 0 < a n) ↔ SunOdd := by
  constructor
  · intro h n hn
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (hits n).card from h n hn)
    have hodd := hit_odd hp
    refine ⟨p, hodd, ?_⟩
    obtain ⟨j, rfl⟩ := hodd
    obtain ⟨_, hle, hprime, hc⟩ := (hit_iff n j).mp hp
    exact ⟨hprime, hle, by
      rw [show (2*j+1+1)/2 = j+1 by omega, show (2*j+1-1)/2 = j by omega]
      exact hc⟩
  · intro h n hn
    obtain ⟨p, ⟨j, rfl⟩, hp, hle, hc⟩ := h n hn
    rw [show (2*j+1+1)/2 = j+1 by omega, show (2*j+1-1)/2 = j by omega] at hc
    have := hp.two_le
    exact Finset.card_pos.mpr (show (hits n).Nonempty from
      ⟨_, (hit_iff n j).mpr ⟨by omega, hle, hp, hc⟩⟩)

def Claim : Prop :=
    (∀ n : ℕ, 3 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([4, 5, 17] : List ℕ)))

theorem implies_sun (h : Claim) : SunOdd := positive_iff_sun.mp h.1

theorem hit_beyond_three (h : Claim) {n : ℕ} (hn : 17 < n) :
    ∃ j : ℕ, 2 ≤ j ∧ 2*j+1 ≤ n ∧ (2*j+1).Prime ∧ (C j n).Prime := by
  have hpos := h.1 n (by omega)
  have hne : a n ≠ 1 := by
    intro he
    have := (h.2 n (by omega)).mp he
    simp at this
    omega
  have htwo : 1 < a n := by omega
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (show 1 < (hits n).card from htwo)
  have h' : ∃ r ∈ hits n, r ≠ 3 := by
    by_cases he : p = 3
    · exact ⟨q, hq, by omega⟩
    · exact ⟨p, hp, he⟩
  obtain ⟨r, hr, hr3⟩ := h'
  obtain ⟨j, rfl⟩ := hit_odd hr
  obtain ⟨hj, hrest⟩ := (hit_iff n j).mp hr
  exact ⟨j, by omega, hrest⟩

theorem two_pow_bound (k : ℕ) (hk : 0 < k) :
    2^k ≤ k * primeCounting (2^k) + k + 1 := by
  have hp : (1 : ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have h := Chebyshev.pi_ge (2^k)
  push_cast at h
  replace h := (div_le_iff₀ (Real.log_pos hp)).mp h
  have hlog : Real.log (2^k + 1) ≤ Real.log ((2:ℝ)^(k+1)) :=
    Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
  rw [Real.log_pow] at h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hle : (2:ℝ)^k ≤ (k:ℝ) * (primeCounting (2^k) : ℝ) + k + 1 := by
    apply le_of_mul_le_mul_right _ h2
    linarith
  exact_mod_cast hle

theorem cube_le_exp (k : ℕ) (hk : 10 ≤ k) : k^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2]
    have h1 : (k+1)*4 ≤ k*5 := by omega
    have h2 := Nat.pow_le_pow_left h1 3
    nlinarith

theorem block_unbounded {j : ℕ} (hj : j = 1 ∨ j = 2) (B : ℕ) :
    ∃ n, B < C j n := by
  by_contra! hb
  have hstep (x : ℕ) : primeCounting (8*x) ≤ primeCounting (4*x) + 2*B := by
    rcases hj with rfl | rfl
    · have h := hb (4*x)
      unfold C at h
      rw [show (1+1)*(4*x) = 8*x by ring, one_mul] at h
      omega
    · have ha := hb (2*x)
      have hc := hb (3*x)
      have hle := Nat.monotone_primeCounting (show 8*x ≤ 9*x by omega)
      unfold C at ha hc
      rw [show (2+1)*(2*x) = 6*x by ring, show 2*(2*x) = 4*x by ring] at ha
      rw [show (2+1)*(3*x) = 9*x by ring, show 2*(3*x) = 6*x by ring] at hc
      omega
  have hbound (m : ℕ) : primeCounting (2^(m+2)) ≤ 2 + 2*B*m := by
    induction m with
    | zero => rw [mul_zero]; decide
    | succ m ih =>
      have h := hstep (2^m)
      rw [show 4*2^m = 2^(m+2) by ring, show 8*2^m = 2^(m+1+2) by ring] at h
      rw [Nat.mul_succ]
      omega
  let k := 2*B+10
  have hbk : primeCounting (2^k) ≤ 2 + 2*B*k := by
    exact (hbound (2*B+8)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [k]; omega)) _)
  have hc := (cube_le_exp k (by dsimp [k]; omega)).trans (two_pow_bound k (by dsimp [k]; omega))
  have hmul := Nat.mul_le_mul_left k hbk
  dsimp [k] at hc hmul
  nlinarith [Nat.zero_le (B^2)]

theorem pc_step (x : ℕ) :
    primeCounting (x+1) = primeCounting x + if (x+1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (x+1)

theorem pc_two (x : ℕ) (hx : 2 ≤ x) : primeCounting (x+2) ≤ primeCounting x + 1 := by
  rw [pc_step (x+1), pc_step x]
  split_ifs with hp hq
  · have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  all_goals omega

theorem block_step {j n : ℕ} (hj : j = 1 ∨ j = 2) (hn : 5 ≤ n) :
    C j (n+1) ≤ C j n + 1 := by
  have hlo := Nat.monotone_primeCounting (Nat.mul_le_mul_left j (Nat.le_succ n))
  have hhi : primeCounting ((j+1)*(n+1)) ≤ primeCounting ((j+1)*n) + 1 := by
    rw [Nat.mul_succ, ← add_assoc, pc_step ((j+1)*n + j)]
    have hnp : ¬ ((j+1)*n + j + 1).Prime := by
      rw [show (j+1)*n + j + 1 = (j+1)*(n+1) by ring]
      exact Nat.not_prime_mul (by omega) (by omega)
    rw [if_neg hnp, add_zero]
    rcases hj with rfl | rfl
    · rw [pc_step]
      split <;> omega
    · exact pc_two _ (by omega)
  unfold C
  refine (tsub_le_tsub hhi hlo).trans ?_
  generalize primeCounting ((j+1)*n) = u, primeCounting (j*n) = v
  omega

theorem block_surjective {j : ℕ} (hj : j = 1 ∨ j = 2) (q : ℕ) (hq : 2 ≤ q) :
    ∃ n, 5 ≤ n ∧ C j n = q := by
  have hex : ∃ n, 5 ≤ n ∧ q ≤ C j n := by
    obtain ⟨n, hn⟩ := block_unbounded hj (q + 16)
    have hle : C j n ≤ (j+1)*n+1 :=
      (Nat.sub_le _ _).trans (Nat.count_le Nat.Prime)
    refine ⟨n, ?_, by omega⟩
    rcases hj with rfl | rfl <;> omega
  have hmin := Nat.find_spec hex
  refine ⟨Nat.find hex, hmin.1, le_antisymm ?_ hmin.2⟩
  by_cases he : Nat.find hex = 5
  · have hc : C j 5 ≤ 2 := by rcases hj with rfl | rfl <;> decide
    rw [he]
    exact hc.trans hq
  have hprev := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  have hstep := block_step (n := Nat.find hex - 1) hj (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at hstep
  omega

theorem arbitrarily_large_hit {j : ℕ} (hj : j = 1 ∨ j = 2) (L : ℕ) :
    ∃ n, L < n ∧ 2*j+1 ∈ hits n ∧ 0 < a n := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (3*L+2)
  obtain ⟨n, hn, hc⟩ := block_surjective hj q hp.two_le
  have hle : C j n ≤ (j+1)*n+1 :=
    (Nat.sub_le _ _).trans (Nat.count_le Nat.Prime)
  have hmem : 2*j+1 ∈ hits n := by
    apply (hit_iff n j).mpr
    exact ⟨by omega, by omega, by rcases hj with rfl | rfl <;> decide, hc.symm ▸ hp⟩
  refine ⟨n, ?_, hmem, Finset.card_pos.mpr (show (hits n).Nonempty from ⟨_, hmem⟩)⟩
  rcases hj with rfl | rfl <;> omega

def closedCount (x y : ℕ) : ℕ := ((Finset.Icc x y).filter Nat.Prime).card

theorem closedCount_eq {j n : ℕ} (hj : 2 ≤ j) (hn : 17 < n) :
    closedCount (j*n) ((j+1)*n) = C j n := by
  have hlt : j*n ≤ (j+1)*n := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hnp : ¬(j*n).Prime := Nat.not_prime_mul (by omega) (by omega)
  have hs : (Finset.Icc (j*n) ((j+1)*n)).filter Nat.Prime =
      Nat.primesLE ((j+1)*n) \ Nat.primesLE (j*n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨lo, hi⟩, hp⟩
      exact ⟨⟨hi, hp⟩, fun h => hnp ((le_antisymm h.1 lo) ▸ hp)⟩
    · rintro ⟨⟨hi, hp⟩, h⟩
      have : ¬p ≤ j*n := fun hle => h ⟨hle, hp⟩
      exact ⟨⟨by omega, hi⟩, hp⟩
  rw [closedCount, hs, Finset.card_sdiff_of_subset (Nat.primesLE_mono hlt),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, C]

theorem empty_third {x n : ℕ} (h : closedCount x (x+n) = 2) :
    ∃ y : ℕ, x ≤ y ∧ y + n/3 ≤ x+n ∧
      ∀ p : ℕ, y < p → p ≤ y + n/3 → ¬p.Prime := by
  by_contra! hnone
  obtain ⟨p, hp, up, pp⟩ := hnone x (le_refl _) (by omega)
  obtain ⟨q, hq, uq, pq⟩ := hnone (x + n/3) (by omega) (by omega)
  obtain ⟨r, hr, ur, pr⟩ := hnone (x + n/3 + n/3) (by omega) (by omega)
  have hin : ({p,q,r} : Finset ℕ) ⊆ (Finset.Icc x (x+n)).filter Nat.Prime := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by assumption⟩
  have hcard : ({p,q,r} : Finset ℕ).card ≤ closedCount x (x+n) := Finset.card_le_card hin
  have hpq : p ≠ q := by omega
  have hpr : p ≠ r := by omega
  have hqr : q ≠ r := by omega
  simp [h, hpq, hpr, hqr] at hcard

theorem parity_or_gap (h : Claim) {n : ℕ} (hn : 17 < n) :
    ∃ j : ℕ, 2 ≤ j ∧ 2*j+1 ≤ n ∧ (2*j+1).Prime ∧
      (Odd (closedCount (j*n) ((j+1)*n)) ∨
        (closedCount (j*n) ((j+1)*n) = 2 ∧
          ∃ y : ℕ, j*n ≤ y ∧ y + n/3 ≤ (j+1)*n ∧
            ∀ p : ℕ, y < p → p ≤ y + n/3 → ¬p.Prime)) := by
  obtain ⟨j, hj, hle, hp, hc⟩ := hit_beyond_three h hn
  rw [← closedCount_eq hj hn] at hc
  refine ⟨j, hj, hle, hp, ?_⟩
  by_cases ht : closedCount (j*n) ((j+1)*n) = 2
  · refine Or.inr ⟨ht, ?_⟩
    rw [Nat.succ_mul] at ht ⊢
    exact empty_third ht
  · exact Or.inl (hc.odd_of_ne_two ht)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem hits_15 : hits 15 = {7, 11, 13} := by
  unfold hits
  decide +kernel

end A239330

#print axioms A239330.implies_sun
#print axioms A239330.positive_iff_sun
#print axioms A239330.arbitrarily_large_hit
#print axioms A239330.parity_or_gap
#print axioms A239330.hits_15
