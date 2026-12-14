import Mathlib

-- A261304, with the definition from statements/oeis-a261304.lean.
namespace OMA.S_oeis_a261304

/-- The sequence A261304: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (4 * n + 3)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (4 * n + 3) : ℤ))

end OMA.S_oeis_a261304

namespace A261304
open OMA.S_oeis_a261304 (a)

def step (x v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (v.gcd x : ℤ))

lemma step_lt (x v : ℕ) (hv : 0 < v) : step x v < v := by
  unfold step
  rw [Int.natAbs_natCast_sub_natCast_of_ge (Nat.gcd_le_left x hv)]
  have := Nat.gcd_pos_of_pos_left x hv
  omega

lemma reaches_zero (i : ℕ) (hi : 1 ≤ i) :
    ∃ z, i ≤ z ∧ z ≤ i + a i ∧ a z = 0 := by
  by_cases hv : a i = 0
  · exact ⟨i, le_rfl, by omega, hv⟩
  have hlt : a (i+1) < a i := by
    rw [a, if_neg (by omega : i ≠ 0)]
    exact step_lt _ _ (by omega)
  obtain ⟨z, h₁, h₂, h₃⟩ := reaches_zero (i+1) (by omega)
  exact ⟨z, by omega, by omega, h₃⟩
termination_by a i

lemma zeros_infinite : {n : ℕ | 1 ≤ n ∧ a n = 0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨z, hz, _, ha⟩ := reaches_zero (B+1) (by omega)
  exact ⟨z, ⟨by omega, ha⟩, by omega⟩


/-- The polynomial 4X + 4h − 1 on positive arguments. -/
def P (h i : ℕ) := 4 * (i+h) - 1

/-- The recurrence in §5 of Cloître, arXiv:1101.4274, with initial value b. -/
def S (h b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => if i = 0 then b else step (P h (i+1)) (S h b i)

lemma step_one {v x : ℕ} (hv : 0 < v) (hp : (x + 4*v).Prime) :
    step x v = v - 1 := by
  have hcop := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hv (by omega))).symm
  have hg : Nat.gcd v x = 1 := by
    rw [← Nat.gcd_add_mul_right_right v x 4]
    exact hcop
  unfold step
  rw [hg, Int.natAbs_natCast_sub_natCast_of_ge hv]

lemma countdown (h t : ℕ) (hp : (4*(t+h)+3).Prime)
    (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) : S h (t-1) i = t-i := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [S, if_neg (by omega : i ≠ 0), ih (by omega)]
    have hq : (P h (i+1) + 4*(t-i)).Prime := by
      unfold P
      convert hp using 1
      omega
    rw [step_one (by omega) hq]
    omega


lemma same_tail (h t : ℕ) (ht : 1 ≤ t) (ha : a (t+h) = 0)
    (hp : (4*(t+h)+3).Prime) (i : ℕ) (hi : t ≤ i) :
    S h (t-1) i = a (i+h) := by
  induction i, hi using Nat.le_induction with
  | base => rw [countdown h t hp t ht le_rfl, ha, Nat.sub_self]
  | succ i hi ih =>
    rw [S, if_neg (by omega : i ≠ 0), ih, show P h (i+1) = 4*(i+h)+3 by unfold P; omega,
      show i+1+h = i+h+1 by omega, a, if_neg (by omega : i+h ≠ 0)]
    rfl

def Good (h b : ℕ) : Prop :=
  {i : ℕ | 1 ≤ i ∧ S h b i = 0}.Infinite ∧
  ∀ i, 1 ≤ i → S h b i = 0 → (P h (i+1)).Prime

lemma good_start (h t : ℕ) (ht : 1 ≤ t) (ha : a (t+h) = 0)
    (H : ∀ n, t+h ≤ n → a n = 0 → (4*n+3).Prime) : Good h (t-1) := by
  have hp := H (t+h) le_rfl ha
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨z, hz, _, hz0⟩ := reaches_zero (t+h+B+1) (by omega)
    refine ⟨z-h, ⟨by omega, ?_⟩, by omega⟩
    rwa [same_tail h t ht ha hp _ (by omega), Nat.sub_add_cancel (by omega : h ≤ z)]
  · intro i hi hz
    have hit : t ≤ i := by
      by_contra! hlt
      rw [countdown h t hp i hi hlt.le] at hz
      omega
    rw [same_tail h t ht ha hp i hit] at hz
    rw [show P h (i+1) = 4*(i+h)+3 by unfold P; omega]
    exact H _ (by omega) hz


/-- Even eventual primality suffices for the conclusion of Conjecture 6
for all the shifts 4X + 4h − 1. -/
theorem cloitre_six_of_eventual (N : ℕ)
    (H : ∀ n, N ≤ n → a n = 0 → (4*n+3).Prime) (h : ℕ) :
    {b : ℕ | 0 < b ∧ Good h b}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨z, hz, _, ha⟩ := reaches_zero (N+h+B+2) (by omega)
  refine ⟨z-h-1, ⟨by omega, good_start h (z-h) (by omega) ?_ ?_⟩, by omega⟩
  · rwa [Nat.sub_add_cancel (by omega : h ≤ z)]
  · intro n hn
    exact H n (by omega)

theorem cloitre_six_of_target
    (H : ∀ n : ℕ, 1 ≤ n → a n = 0 → (4 * n + 3).Prime) (h : ℕ) :
    {b : ℕ | 0 < b ∧ Good h b}.Infinite :=
  cloitre_six_of_eventual 1 H h

/-- Zero-based enumeration, so b₄(k+1) in §1.2 is zeroIndex k. -/
noncomputable def zeroIndex : ℕ → ℕ := Nat.nth (fun n => 1 ≤ n ∧ a n = 0)

lemma zeroIndex_strictMono : StrictMono zeroIndex :=
  Nat.nth_strictMono (p := fun n => 1 ≤ n ∧ a n = 0) zeros_infinite

theorem cloitre_two_primality_of_target
    (H : ∀ n : ℕ, 1 ≤ n → a n = 0 → (4 * n + 3).Prime) (k : ℕ) :
    (4 * zeroIndex k + 3).Prime := by
  have hz : 1 ≤ zeroIndex k ∧ a (zeroIndex k) = 0 :=
    Nat.nth_mem_of_infinite (p := fun n => 1 ≤ n ∧ a n = 0) zeros_infinite k
  exact H _ hz.1 hz.2

end A261304

#print axioms A261304.step_lt
#print axioms A261304.reaches_zero
#print axioms A261304.zeros_infinite
#print axioms A261304.step_one
#print axioms A261304.countdown
#print axioms A261304.same_tail
#print axioms A261304.good_start
#print axioms A261304.cloitre_six_of_eventual
#print axioms A261304.cloitre_six_of_target
#print axioms A261304.zeroIndex_strictMono
#print axioms A261304.cloitre_two_primality_of_target
