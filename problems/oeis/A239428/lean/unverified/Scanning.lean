import AvgCore
namespace A239428
open Nat Finset OMA.S_oeis_a239428
def multiples (d L : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 =>
    let v := multiples d L e
    let offset := d * 2^e
    if offset < L then v ||| (v <<< offset) else v

theorem multiples_spec {d L i : ℕ} (hi : i < L) (e : ℕ) :
    (multiples d L e).testBit i = true ↔ ∃ q < 2^e, d*q = i := by
  induction e generalizing i with
  | zero =>
    rw [multiples, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow]
    simp
  | succ e ih =>
    have hs : (multiples d L (e+1)).testBit i = true ↔
        (multiples d L e).testBit i = true ∨
        (d*2^e ≤ i ∧ (multiples d L e).testBit (i-d*2^e) = true) := by
      rw [multiples]
      split
      · simp only [testBit_or, testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, ge_iff_le]
      · simp [show ¬ d*2^e ≤ i by omega]
    rw [hs, ih hi, ih (by omega), pow_succ 2 e]
    constructor
    · rintro (⟨q,hq,he⟩ | ⟨hle,q,hq,he⟩)
      · exact ⟨q, by omega, he⟩
      · exact ⟨2^e+q, by omega, by rw [mul_add]; omega⟩
    · rintro ⟨q,hq,rfl⟩
      rcases lt_or_ge q (2^e) with h | h
      · exact Or.inl ⟨q,h,rfl⟩
      · exact Or.inr ⟨Nat.mul_le_mul_left d h, q-2^e, by omega, Nat.mul_sub ..⟩

def composites (L e : ℕ) : ℕ → ℕ
  | 0 => 3
  | r+1 => composites L e r ||| (multiples (r+2) L e <<< (2*(r+2)))

def sieve (L e r : ℕ) := (2^L - 1) ^^^ (composites L e r &&& (2^L-1))

theorem composites_spec {i L e : ℕ} (hi : i < L) (he : L ≤ 2^e) (r : ℕ) :
    (composites L e r).testBit i = true ↔
      i < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ r+1 ∧ ∃ q, 2 ≤ q ∧ i = d*q := by
  induction r with
  | zero =>
    rw [composites, show (3 : ℕ) = 2^2-1 by rfl, testBit_two_pow_sub_one]
    simp
    omega
  | succ r ih =>
    rw [composites, testBit_or, Bool.or_eq_true, ih, testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, multiples_spec (by omega)]
    constructor
    · rintro ((h | ⟨d,hd,hr,hq⟩) | ⟨hb,q,_,hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d, hd, by omega, hq⟩
      · exact Or.inr ⟨r+2, by omega, by omega, q+2, by omega,
          by rw [mul_add, mul_comm _ 2]; omega⟩
    · rintro (h | ⟨d,hd,hr,q,hq,rfl⟩)
      · exact Or.inl (Or.inl h)
      rcases lt_or_eq_of_le hr with h | h
      · exact Or.inl (Or.inr ⟨d, hd, by omega, q, hq, rfl⟩)
      · subst d
        have hle := Nat.le_mul_of_pos_left q (show 0 < r+1+1 by omega)
        right
        refine ⟨by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq, q-2, by omega, ?_⟩
        rw [Nat.mul_sub, mul_comm _ 2]

theorem sieve_spec {i L e r : ℕ} (hi : i < L) (he : L ≤ 2^e)
    (hr : L ≤ (r+2)^2) : (sieve L e r).testBit i = true ↔ i.Prime := by
  have h : (composites L e r).testBit i = true ↔ ¬ i.Prime := by
    rw [composites_spec hi he]
    constructor
    · rintro (hl | ⟨d,hd,_,q,hq,rfl⟩)
      · exact fun h => hl.not_ge h.two_le
      · exact not_prime_mul (by omega) (by omega)
    · intro hp
      by_cases h : i < 2
      · exact Or.inl h
      have hs := minFac_sq_le_self (by omega) hp
      have ht : i.minFac ≤ r+1 := by nlinarith
      have hd := (minFac_prime (show i ≠ 1 by omega)).two_le
      have hq := minFac_le_div (show 0 < i by omega) hp
      exact Or.inr ⟨i.minFac, hd, ht, i/i.minFac, hd.trans hq,
        (Nat.mul_div_cancel' (minFac_dvd i)).symm⟩
  rw [sieve, testBit_xor, testBit_and, testBit_two_pow_sub_one, decide_eq_true hi]
  cases hb : (composites L e r).testBit i <;> simp [hb] at h ⊢ <;> tauto

def scan (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | j+1, i, c, s =>
    let v := c + (p.testBit (2*i+1)).toNat - (p.testBit (i+1)).toNat
    scan p j (i+1) v (s ||| ((p.testBit v).toNat <<< (i+1)))

def row (s k : ℕ) := if s.testBit k then (s >>> k) <<< (2*k) else 0

def combine (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := combine s k
    let r := row s (k+1)
    (t.1 ||| r, t.2 ||| (t.1 &&& r))

def SoundMask (s : ℕ) := ∀ k, s.testBit k = true → (intervalCount k).Prime

theorem scan_sound {p L : ℕ} (hp : ∀ k < L, p.testBit k = true ↔ k.Prime)
    {j i s : ℕ} (hi : 1 ≤ i) (hb : 2*(i+j) < L) (hs : SoundMask s) :
    SoundMask (scan p j i (intervalCount i) s) := by
  induction j generalizing i s with
  | zero => exact hs
  | succ j ih =>
    have he := step_eq i hi
    have h₁ := hp (2*i+1) (by omega)
    have h₂ := hp (i+1) (by omega)
    have hv : intervalCount i + (p.testBit (2*i+1)).toNat -
        (p.testBit (i+1)).toNat = intervalCount (i+1) := by
      simp only [← h₁, ← h₂] at he
      cases ha : p.testBit (2*i+1) <;> cases hc : p.testBit (i+1) <;>
        simp [ha,hc] at he ⊢ <;> omega
    rw [scan, hv]
    apply ih (by omega) (by omega)
    intro k hk
    rw [testBit_or, Bool.or_eq_true] at hk
    rcases hk with h | h
    · exact hs k h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := interval_le_add 0 (i+1)
    rw [zero_add, show intervalCount 0 = 0 by decide, zero_add] at ht
    cases he' : p.testBit (intervalCount (i+1)) with
    | false => simp [he'] at h
    | true =>
      have hx := (hp (intervalCount (i+1)) (by omega)).mp he'
      rw [he', Bool.toNat_true, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow,
        decide_eq_true_eq] at h
      rwa [show k = i+1 by omega]

theorem row_sound {s : ℕ} (hs : SoundMask s) {n k : ℕ}
    (h : (row s k).testBit n = true) : k ∈ reps n := by
  unfold row at h
  split at h
  · rename_i hk
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_shiftRight] at h
    have h₁ := hs k hk
    have h₂ := hs _ h.2
    have := pos_of_good h₁
    rw [show k + (n - 2*k) = n-k by omega] at h₂
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h₁, h₂⟩
  · simp at h

theorem combine_sound {s : ℕ} (hs : SoundMask s) (n B : ℕ) :
    ((combine s B).1.testBit n = true → ∃ k ≤ B, k ∈ reps n) ∧
    ((combine s B).2.testBit n = true → 1 < a n) := by
  induction B with
  | zero => simp [combine]
  | succ b ih =>
    rw [combine]
    simp only [testBit_or, testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h | h)
      · obtain ⟨k,hk,hr⟩ := ih.1 h
        exact ⟨k, by omega, hr⟩
      · exact ⟨b+1, le_rfl, row_sound hs h⟩
    · rintro (h | ⟨h,h'⟩)
      · exact ih.2 h
      obtain ⟨k,hk,hr⟩ := ih.1 h
      exact one_lt_card.mpr ⟨k,hr,b+1,row_sound hs h',by omega⟩

end A239428
