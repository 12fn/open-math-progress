import Mathlib

-- The sequence definition from statements/oeis-a261303.lean.
namespace OMA.S_oeis_a261303

/-- The sequence A261303: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (3 * n + 2)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ))
end OMA.S_oeis_a261303

namespace A261303
open OMA.S_oeis_a261303

theorem decrease {n : ℕ} (hn : 0 < n) (ha : 0 < a n) :
    a (n + 1) < a n := by
  have hpos := Nat.gcd_pos_of_pos_left (3 * n + 2) ha
  have hle := Nat.gcd_le_left (3 * n + 2) ha
  rw [a, if_neg (Nat.ne_of_gt hn)]
  omega

theorem zero_within (k n : ℕ) (hn : 0 < n) (ha : a n ≤ k) :
    ∃ m, n ≤ m ∧ m ≤ n + k ∧ a m = 0 := by
  induction k generalizing n with
  | zero => exact ⟨n, le_rfl, le_rfl, by omega⟩
  | succ k ih =>
    by_cases hz : a n = 0
    · exact ⟨n, le_rfl, by omega, hz⟩
    have hd := decrease hn (by omega)
    obtain ⟨m, hm, hu, hmz⟩ := ih (n + 1) (by omega) (by omega)
    exact ⟨m, by omega, by omega, hmz⟩

theorem zeros_infinite : {n | a n = 0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨m, hm, _, hz⟩ := zero_within (a (b+1)) (b+1) (by omega) le_rfl
  exact ⟨m, hz, hm⟩

/-- Zero-based enumeration of the zero indices. -/
noncomputable def zeros := Nat.nth (fun n => a n = 0)

theorem zeros_spec (k : ℕ) : a (zeros k) = 0 :=
  Nat.nth_mem_of_infinite (p := fun n => a n = 0) zeros_infinite k

theorem zeros_first : zeros 0 = 2 := by
  have h := zeros_spec 0
  have hu : zeros 0 ≤ 2 := by
    rw [zeros, Nat.nth_zero]
    exact Nat.sInf_le (show a 2 = 0 by decide)
  interval_cases zeros 0 <;> simp [a] at h ⊢

def Target : Prop := ∀ n : ℕ, 2 < n → a n = 0 → (3 * n + 2).Prime

/-- Primality in Conjecture 2 for m=3, from the second zero on. -/
theorem cloitre_two_primality (H : Target) (k : ℕ) (hk : 1 ≤ k) :
    (3 * zeros k + 2).Prime := by
  have hmono : StrictMono zeros :=
    Nat.nth_strictMono (p := fun n => a n = 0) zeros_infinite
  apply H _ _ (zeros_spec k)
  exact zeros_first ▸ hmono (show 0 < k from hk)

/-- Pᵣ(x) = 3(x+r) − 1 for positive x. -/
def P (r x : ℕ) := 3 * (x + r) - 1

def S (r v : ℕ) : ℕ → ℕ
  | 0 => v
  | n + 1 => if n = 0 then v else
      Int.natAbs ((S r v n : ℤ) - (Nat.gcd (S r v n) (P r (n+1)) : ℤ))

theorem gcd_unit {r M n : ℕ} (hlt : n < M) (hp : (3 * (M + r) + 2).Prime) :
    Nat.gcd (M - n) (P r (n + 1)) = 1 := by
  have hle := Nat.gcd_le_left (P r (n + 1)) (show 0 < M - n by omega)
  apply (hp.eq_one_or_self_of_dvd _ _).resolve_right
  · omega
  · have he : 3 * (M + r) + 2 = 3 * (M - n) + P r (n + 1) := by
      unfold P
      omega
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem prefix_formula {r M : ℕ} (hp : (3 * (M + r) + 2).Prime)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ M) : S r (M - 1) n = M - n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [S, if_neg (by omega), ih (by omega), gcd_unit (by omega) hp]
    omega

theorem tail_formula {r M : ℕ} (hM : 1 ≤ M) (hz : a (M + r) = 0)
    (hp : (3 * (M + r) + 2).Prime) (n : ℕ) (hn : M ≤ n) :
    S r (M - 1) n = a (n + r) := by
  induction n, hn using Nat.le_induction with
  | base => rw [prefix_formula hp M hM le_rfl, Nat.sub_self, hz]
  | succ n hn ih =>
    have he : P r (n + 1) = 3 * (n + r) + 2 := by unfold P; omega
    rw [S, if_neg (by omega), Nat.add_right_comm n 1 r, a, if_neg (by omega), ih, he]

/-- The two requirements on a starting value in Cloitre's Conjecture 6. -/
def Good (r v : ℕ) : Prop :=
  {n : ℕ | 1 ≤ n ∧ S r v n = 0}.Infinite ∧
  ∀ n : ℕ, 1 ≤ n → S r v n = 0 → (P r (n + 1)).Prime

theorem good_start (H : Target) {r M : ℕ} (hM : 2 < M) (hz : a (M + r) = 0) :
    Good r (M - 1) := by
  have hp := H (M + r) (by omega) hz
  have ht := tail_formula (show 1 ≤ M by omega) hz hp
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨N, hN, hgt⟩ := zeros_infinite.exists_gt (b + M + r)
    change a N = 0 at hN
    refine ⟨N - r, ⟨by omega, ?_⟩, by omega⟩
    rw [ht _ (by omega), Nat.sub_add_cancel (by omega), hN]
  · intro n hn hs
    have hmn : M ≤ n := by
      by_contra! h
      rw [prefix_formula hp n hn h.le] at hs
      omega
    rw [ht n hmn] at hs
    rw [show P r (n + 1) = 3 * (n + r) + 2 by unfold P; omega]
    exact H _ (by omega) hs

/-- Each translated polynomial takes prime values at arbitrarily large arguments. -/
theorem prime_inputs (H : Target) (r : ℕ) : {x | (P r x).Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, hN, hgt⟩ := zeros_infinite.exists_gt (b + r + 2)
  refine ⟨N - r + 1, ?_, by omega⟩
  change (P r (N - r + 1)).Prime
  rw [show P r (N - r + 1) = 3 * N + 2 by unfold P; omega]
  exact H _ (by omega) hN

/-- Conjecture 6 with the single factor 3(X+r)−1 for every r ≥ 0.
    Benoit Cloitre, 10 conjectures in additive number theory, §5.1. -/
theorem cloitre_six_linear (H : Target) (r : ℕ) :
    {v : ℕ | 0 < v ∧ Good r v}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, hN, hgt⟩ := zeros_infinite.exists_gt (b + r + 2)
  refine ⟨N - r - 1, ⟨by omega, good_start H (by omega) ?_⟩, by omega⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact hN

/-- The proposed least-factor test on the projected value. -/
def Safe (n h : ℕ) : Prop :=
  (3 * (n + h) + 2).Prime ∨ (3 * (n + h) + 2).minFac ≤ h

theorem safe_unit {n h : ℕ} (hh : 0 < h) (hg : Nat.gcd h (3 * n + 2) = 1)
    (hs : Safe n h) : Safe (n + 1) (h - 1) := by
  unfold Safe at *
  rw [show n + 1 + (h - 1) = n + h by omega]
  refine hs.imp_right (fun hmin => ?_)
  by_contra! hbad
  have he : (3 * (n + h) + 2).minFac = h := by omega
  have hd := Nat.minFac_dvd (3 * (n + h) + 2)
  rw [he, show 3 * (n + h) + 2 = 3 * h + (3 * n + 2) by omega] at hd
  have hb := (Nat.dvd_add_right (dvd_mul_left h 3)).mp hd
  have hgd := Nat.dvd_gcd (dvd_refl h) hb
  rw [hg] at hgd
  have hm := (Nat.minFac_prime (show 3 * (n + h) + 2 ≠ 1 by omega)).two_le
  have := Nat.le_of_dvd (by decide : 0 < 1) hgd
  omega

set_option maxRecDepth 4000 in
/-- A test state for the general transition, distinct from the actual orbit. -/
theorem unsafe_jump : a 36 = 53 ∧ Nat.gcd 15 (3 * 36 + 2) = 5 ∧
    Safe 36 15 ∧ ¬ Safe 37 (15 - 5) := by
  refine ⟨by rfl, ?_⟩
  unfold Safe
  norm_num [Nat.minFac]

end A261303
