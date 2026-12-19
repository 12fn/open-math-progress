import Words
import Mathlib.Data.Nat.ModEq

namespace Subtraction

variable {n : ℕ} {P : ℕ → Prop}

theorem valueMod (hn : 0 < n) (hp : Play n P) (r : ℕ) :
    value n P r ≡ r [MOD 2^n] := by
  induction r with
  | zero => rw [firstValue]
  | succ r ih =>
    have add := nextValue hn hp r
    have drop : value n P (r+1) ≡ value n P r + 1 [MOD 2^n] := by
      rw [← add]
      exact (show value n P (r+1) + 2^n * digit (cin P (r*n) n) ≡
        value n P (r+1) [MOD 2^n] from Nat.add_mul_mod_self_left _ _ _).symm
    exact drop.trans (ih.add_right 1)

/-- Starting at heap h, a shift by d preserves the outcome. -/
def Repeats (P : ℕ → Prop) (h d : ℕ) := ∀ k ≥ h, P k ↔ P (k+d)

theorem blockShift (hn : 0 < n) (hp : Play n P) {h d : ℕ} (per : Repeats P h d) :
    200 ∣ d := by
  have h0 := (support hn hp _).1 ((per (200*h+0) (by omega)).mp (anchorZero hn hp h))
  have h1 := (support hn hp _).1 ((per (200*h+1) (by omega)).mp
    ((support hn hp _).2 (by simp [anchors])))
  rw [show (200*h+0+d)%200 = d%200 by omega] at h0
  rw [show (200*h+1+d)%200 = (d%200+1)%200 by omega] at h1
  have cert : sites.all (fun i => decide ((i+1)%200 ∈ sites → i = 0)) = true := by
    decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact Nat.dvd_of_mod_eq_zero (cert _ h0 h1)

theorem cycleShift (hn : 0 < n) (hp : Play n P) {h s : ℕ}
    (per : Repeats P h (200*s)) : n ∣ s := by
  have hle := Nat.le_mul_of_pos_right h hn
  have start : cell P 88 (h*n) := by simpa using (pulse hn hp h 0 hn).mpr rfl
  have next := (per (200*(h*n)+88) (by omega)).mp start
  have eq : 200*(h*n)+88+200*s = 200*((h+s/n)*n+s%n)+88 := by
    rw [Nat.add_mul,Nat.mul_comm (s/n),add_assoc (h*n),Nat.div_add_mod]
    omega
  rw [eq] at next
  exact Nat.dvd_of_mod_eq_zero ((pulse hn hp _ _ (Nat.mod_lt s hn)).mp next)

/-- All eventual periods of the ordinary outcome stream are multiples
of 200 n 2^n. The threshold h can be arbitrarily large. -/
theorem periodDvd (hn : 0 < n) (hp : Play n P) {h d : ℕ} (per : Repeats P h d) :
    200*n*2^n ∣ d := by
  obtain ⟨s,rfl⟩ := blockShift hn hp per
  obtain ⟨q,rfl⟩ := cycleShift hn hp per
  have hle := Nat.le_mul_of_pos_right h hn
  have val : value n P h = value n P (h+q) := by
    apply packCongr
    intro i _
    rw [← not_iff_not,← inputGate hn hp,← inputGate hn hp]
    unfold cell
    rw [Nat.add_mul h q n, Nat.mul_comm q n]
    convert per (200*(h*n+i)+132) (by omega) using 2
    omega
  have same := (valueMod hn hp h).symm
  rw [val] at same
  have he := same.trans (valueMod hn hp (h+q))
  have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right h q)).mp he
  rw [Nat.add_sub_cancel_left] at hd
  rw [← Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ hd

#print axioms periodDvd
end Subtraction
