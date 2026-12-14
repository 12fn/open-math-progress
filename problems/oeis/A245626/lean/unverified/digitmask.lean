import pairs

namespace OMA.DecimalRace
open Finset S_oeis_a245626

theorem score_concat (k h l : ℕ) (hl : l < 10^k) :
    score (h*10^k+l) = score h + score l := by
  induction k generalizing l with
  | zero =>
    have hz : l = 0 := by simpa using hl
    simp [hz, score]
  | succ k ih =>
    have hmod := Nat.mod_lt l (by decide : 0 < 10)
    have hdiv : l/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hl)
    have he : (h*10^k+l/10)*10+l%10 = h*10^(k+1)+l := by
      rw [add_mul, pow_succ, ← mul_assoc]; omega
    rw [← he, score_append _ _ hmod, ih _ hdiv, add_assoc]
    congr 1
    simpa [Nat.div_add_mod'] using (score_append (l/10) (l%10) hmod).symm

def blockMask (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => blockMask b f d ||| (f d <<< (d*b))

theorem blockMask_bit (b : ℕ) (f : ℕ → ℕ) (d i : ℕ) :
    (blockMask b f d).testBit i = true ↔ ∃ j < d, j*b ≤ i ∧ (f j).testBit (i-j*b) = true := by
  induction d with
  | zero => simp [blockMask]
  | succ d ih =>
    simp only [blockMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, ih,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨d, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl | rfl
      · exact Or.inl ⟨_, hl, h⟩
      · exact Or.inr h

def digitMask (sign : ℤ) : ℕ → ℤ → ℕ
  | 0, t => if 0 < t then 1 else 0
  | k+1, t =>
    let neutral := digitMask sign k t
    let one := digitMask sign k (t+sign)
    let three := digitMask sign k (t-sign)
    blockMask (10^k) (fun d => if d=1 then one else if d=3 then three else neutral) 10

theorem digitMask_bit (sign : ℤ) (k : ℕ) (t : ℤ) (i : ℕ) :
    (digitMask sign k t).testBit i = true ↔ i < 10^k ∧ 0 < t+sign*score i := by
  induction k generalizing t i with
  | zero =>
    cases i with
    | zero => by_cases h : 0<t <;> simp [digitMask, h, score]
    | succ i => by_cases h : 0<t <;> simp [digitMask, h, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    have step (d : ℕ) : (if d=1 then digitMask sign k (t+sign)
        else if d=3 then digitMask sign k (t-sign) else digitMask sign k t) =
        digitMask sign k (t+sign*value d) := by
      by_cases h1 : d=1 <;> by_cases h3 : d=3 <;> simp_all [value, sub_eq_add_neg]
    rw [digitMask, blockMask_bit]
    simp only [step, ih]
    have hb : 0 < 10^k := by positivity
    have hscore (d : ℕ) (hd : d<10) : score d = value d := by
      simpa [score] using score_append 0 d hd
    constructor
    · rintro ⟨d, hd, hle, hlt, hpos⟩
      have e : d*10^k+(i-d*10^k) = i := by omega
      have he := score_concat k d _ hlt
      rw [e, hscore d hd] at he
      refine ⟨?_, by rw [he, mul_add]; omega⟩
      have hd' := Nat.mul_le_mul_right (10^k) (show d+1 ≤ 10 from hd)
      rw [Nat.add_mul] at hd'
      rw [pow_succ, Nat.mul_comm]
      omega
    · rintro ⟨hi, hp⟩
      let d := i/10^k
      have hd : d < 10 := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ, Nat.mul_comm] using hi)
      have hle : d*10^k ≤ i := Nat.div_mul_le_self _ _
      have e : d*10^k+i%10^k = i := Nat.div_add_mod' _ _
      have hlt := Nat.mod_lt i hb
      have he := score_concat k d _ hlt
      rw [e, hscore d hd] at he
      rw [he, mul_add] at hp
      exact ⟨d, hd, hle, by omega, by simpa [show i-d*10^k = i%10^k by omega, add_assoc] using hp⟩

end OMA.DecimalRace
