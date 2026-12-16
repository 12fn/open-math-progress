import TargetRed
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/proofs/oeis-a366274.R1.H2.R1.H2.R1.H1.lean#L10-L60
/-! Geometric bit patterns -/

/-- bits `0, p, 2p, ..., p (k-1)` -/
def gs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * gs p k

/-- fast closed form of `gs` -/
def gsF (p k : ℕ) : ℕ := (2 ^ (p * k) - 1) / (2 ^ p - 1)

lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [Nat.mul_succ, pow_add, ← ih]
    zify [h1]
    ring

lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k := by
  have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  unfold gsF
  rw [← gs_mul p k, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k) := by
  induction k generalizing i with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hp.ne')]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hp]
      · have : ¬ p ∣ i := fun hd => absurd (Nat.le_of_dvd hi hd) (by omega)
        simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi.ne'), this]
    · rw [ih]
      have hpi : p ≤ i := by omega
      have e : i = (i - p) + p := by omega
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hl⟩
        refine ⟨?_, ?_⟩
        · rw [e]; exact dvd_add hd dvd_rfl
        · rw [Nat.mul_succ]; omega
      · rintro ⟨hd, hl⟩
        refine ⟨(Nat.dvd_sub_iff_left hpi dvd_rfl).mpr hd, ?_⟩
        rw [Nat.mul_succ] at hl; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/proofs/oeis-a366274.R1.H2.R1.H2.R1.H1.lean#L188-L285
def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + laneSum w n (x / 2 ^ w)

def mskR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * mskR w n

lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n := by
  rw [gsF_eq (by omega)]
  induction n with
  | zero => simp [gs, mskR]
  | succ n ih => simp only [gs, mskR, ← ih]; ring

def stepS (w n x : ℕ) : ℕ :=
  (x &&& (gsF (2 * w) n * (2 ^ w - 1))) + ((x >>> w) &&& (gsF (2 * w) n * (2 ^ w - 1)))

lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n) := by
  have hw1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := w); omega
  have hw2 : x % 2 ^ w < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt x (Nat.two_pow_pos w); omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, mskR, add_comm (2 ^ w - 1), Nat.testBit_two_pow_mul_add _ hw1,
    add_comm (x % 2 ^ w), Nat.testBit_two_pow_mul_add _ hw2]
  split_ifs with h
  · simp [Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction n generalizing x with
  | zero => simp [laneSum]
  | succ n ih =>
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih (x / 2 ^ (2 * w)), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring

def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => popL k (2 * w) (stepS w (2 ^ k) x)

lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x := by
  induction k with
  | zero => intro w _ x; simp [popL]
  | succ k ih =>
    intro w hw x
    simp only [popL]
    rw [show w * 2 ^ (k + 1) = (2 * w) * 2 ^ k by ring, ih (by omega), laneSum_step hw,
      pow_succ, mul_comm]

lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => intro x; simp [laneSum]
  | succ n ih =>
    intro x
    rw [laneSum, ih, Nat.count_succ']
    simp only [pow_one, Nat.testBit_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

/-- popcount of the low `2 ^ d` bits -/
def pcnt (d y : ℕ) : ℕ := popL d 1 y % 2 ^ (2 ^ d)

lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d) := by
  have h := laneSum_popL d (w := 1) one_pos y
  rw [one_mul] at h
  rw [← laneSum_one_count, ← h]
  simp [laneSum, pcnt]

