import Scanning
namespace A239428.Seg
open OMA.S_oeis_a239428 Nat

def window (p i L : ℕ) := (p >>> i) &&& (2^L-1)

def go (a b q j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, k, c, s =>
    let v := c + (b.testBit (2*k+1)).toNat - (a.testBit (k+1)).toNat
    go a b q j r (k+1) v (s ||| ((q.testBit (v-j)).toNat <<< (k+1)))

def block (p i c B : ℕ) : ℕ × ℕ :=
  go (window p i (B+1)) (window p (2*i) (2*B+1)) (window p (c-B) (2*B+1))
    (c-B) B 0 c 0

def segments (p B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, i, c, s =>
    let t := block p i c B
    segments p B r (i+B) t.1 (s ||| (t.2 <<< i))

def small := scan (sieve 6500 13 80) 3237 1 1 0

def correct (i c d : ℕ) : Bool :=
  let p := sieve 2000003 21 1413
  let t := segments p 1000 45 i c small
  let s := segments p 1000 5 (i+45000) t.1 t.2
  t.1 == d && window (combine s.2 3237).2 (i+3238) 46763 == 2^46763-1

theorem window_spec {p i L k : ℕ} (hk : k < L) :
    (window p i L).testBit k = p.testBit (i+k) := by
  simp [window, testBit_shiftRight, hk]

def LocalSound (i s : ℕ) := ∀ k, s.testBit k = true → (intervalCount (i+k)).Prime

theorem go_spec {i a b q j : ℕ} (hi : 0 < i) {r k s : ℕ}
    (ha : ∀ l ≤ k+r, a.testBit l = true ↔ (i+l).Prime)
    (hb : ∀ l ≤ 2*(k+r), b.testBit l = true ↔ (2*i+l).Prime)
    (hq : ∀ l ≤ k+r, q.testBit (intervalCount (i+l)-j) = true ↔
      (intervalCount (i+l)).Prime)
    (hs : LocalSound i s) :
    (go a b q j r k (intervalCount (i+k)) s).1 = intervalCount (i+(k+r)) ∧
    LocalSound i (go a b q j r k (intervalCount (i+k)) s).2 := by
  induction r generalizing k s with
  | zero => exact ⟨rfl,hs⟩
  | succ r ih =>
    have he := step_eq (i+k) (by omega)
    rw [show 2*(i+k)+1 = 2*i+(2*k+1) by omega, add_assoc i k 1] at he
    simp only [← ha (k+1) (by omega),
      ← hb (2*k+1) (by omega)] at he
    have hv : intervalCount (i+k) + (b.testBit (2*k+1)).toNat -
        (a.testBit (k+1)).toNat = intervalCount (i+(k+1)) := by
      cases h₁ : b.testBit (2*k+1) <;> cases h₂ : a.testBit (k+1) <;>
        simp [h₁,h₂] at he ⊢ <;> omega
    rw [go, hv, show k+(r+1) = k+1+r by omega]
    apply ih (fun l hl => ha l (by omega)) (fun l hl => hb l (by omega))
      (fun l hl => hq l (by omega))
    intro l hl
    rw [testBit_or, Bool.or_eq_true] at hl
    rcases hl with h | h
    · exact hs l h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hl' : q.testBit (intervalCount (i+(k+1))-j) with
    | false => simp [hl'] at h
    | true =>
      rw [hl', Bool.toNat_true, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow,
        decide_eq_true_eq] at h
      rw [show l = k+1 by omega]
      exact (hq _ (by omega)).mp hl'

theorem fall_le (i : ℕ) (hi : 0 < i) (l : ℕ) :
    intervalCount i ≤ intervalCount (i+l) + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc i l 1]
    have he := step_eq (i+l) (by omega)
    split_ifs at he <;> omega

theorem block_spec {p L i B : ℕ} (hi : 0 < i) (hL : 2*(i+B) < L)
    (hp : ∀ k < L, p.testBit k = true ↔ k.Prime) :
    (block p i (intervalCount i) B).1 = intervalCount (i+B) ∧
    LocalSound i (block p i (intervalCount i) B).2 := by
  rw [block, show intervalCount (i+B) = intervalCount (i+(0+B)) by simp]
  apply go_spec (k := 0) hi
  · intro l hl
    rw [window_spec (by omega)]
    exact hp _ (by omega)
  · intro l hl
    rw [window_spec (by omega)]
    exact hp _ (by omega)
  · intro l hl
    have ha := interval_le_add i l
    have hb := fall_le i hi l
    have hc := interval_le_add 0 i
    rw [zero_add, show intervalCount 0 = 0 by decide, zero_add] at hc
    rw [window_spec (by omega), Nat.add_sub_of_le (by omega)]
    exact hp _ (by omega)
  · intro k hk
    simp at hk

theorem segments_spec {p L B i r s : ℕ} (hi : 0 < i) (hL : 2*(i+r*B) < L)
    (hp : ∀ k < L, p.testBit k = true ↔ k.Prime) (hs : SoundMask s) :
    (segments p B r i (intervalCount i) s).1 = intervalCount (i+r*B) ∧
    SoundMask (segments p B r i (intervalCount i) s).2 := by
  induction r generalizing i s with
  | zero => simp [segments, hs]
  | succ r ih =>
    rw [Nat.succ_mul r B] at hL
    have hh := block_spec (B := B) hi (by omega) hp
    rw [segments, hh.1, Nat.succ_mul r B, show i+(r*B+B) = i+B+r*B by omega]
    apply ih (by omega) (by omega)
    intro l hl
    rw [testBit_or, Bool.or_eq_true] at hl
    rcases hl with h | h
    · exact hs l h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := hh.2 _ h.2
    rwa [Nat.add_sub_of_le h.1] at h'

theorem small_sound : SoundMask small := by
  have hp : ∀ i < 6500, (sieve 6500 13 80).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have h := scan_sound (j := 3237) hp (by decide : 1 ≤ 1) (by decide)
    (show SoundMask 0 by intro k hk; simp at hk)
  rw [show intervalCount 1 = 1 by decide] at h
  exact h

def Verified (i c : ℕ) : Prop := 0 < i ∧ intervalCount i = c ∧
  ∀ n, 53 ≤ n → n ≤ i+5000 → 1 < a n

theorem from_window {v i L n : ℕ} (hl : i ≤ n) (hu : n < i+L)
    (hv : window v i L = 2^L - 1) : v.testBit n = true := by
  have hh := congrArg (fun x : ℕ => x.testBit (n-i)) hv
  simp only [window_spec (show n-i < L by omega), Nat.add_sub_of_le hl,
    testBit_two_pow_sub_one, decide_eq_true (show n-i < L by omega)] at hh
  exact hh

set_option maxRecDepth 8000 in
theorem extend {i c d : ℕ} (hv : Verified i c) (hi : i ≤ 950001)
    (ht : correct i c d = true) : Verified (i+45000) d := by
  obtain ⟨h, rfl, hc⟩ := hv
  let p := sieve 2000003 21 1413
  let t := segments p 1000 45 i (intervalCount i) small
  let s := segments p 1000 5 (i+45000) t.1 t.2
  have hp : ∀ k < 2000003, p.testBit k = true ↔ k.Prime :=
    fun _ hk => sieve_spec hk (by decide) (by decide)
  have ht' : t.1 = intervalCount (i+45000) ∧ SoundMask t.2 :=
    segments_spec (r := 45) (B := 1000) h (by omega) hp small_sound
  have hs : SoundMask s.2 := by
    unfold s
    rw [ht'.1]
    exact (segments_spec (r := 5) (B := 1000) (by omega : 0 < i+45000)
      (by omega) hp ht'.2).2
  change (t.1 == d && window (combine s.2 3237).2 (i+3238) 46763 == 2^46763-1) = true at ht
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht
  refine ⟨by omega,ht'.1.symm.trans ht.1,?_⟩
  intro n hn hu
  by_cases hlo : n ≤ i+5000
  · exact hc _ hn hlo
  apply (combine_sound hs n 3237).2
  exact from_window (i := i+3238) (L := 46763) (by omega) (by omega) ht.2
end A239428.Seg
