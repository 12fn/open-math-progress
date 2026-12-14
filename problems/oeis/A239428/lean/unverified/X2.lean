import X1
namespace A239428.Extend
open Nat OMA.S_oeis_a239428 Seg
open Batch (multiples_mod pack read_pack Events)
variable {w B C m j k i : ℕ}

def p0 := sieve 8400 14 90
def cross (A L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    let d := r+2
    let q := cross A L r
    if p0.testBit d then q ||| (multiples d (L+d) 21 >>> (A%d)) else q

def chunk (A L : ℕ) := (2^L-1) ^^^ (cross A L 8300 &&& (2^L-1))

theorem p0_spec {d : ℕ} (hd : d < 8400) : p0.testBit d = true ↔ d.Prime :=
  sieve_spec hd (by decide) (by decide)

variable {A L r : ℕ}

theorem cross_spec (hr : r ≤ 8300) (hl : L+8301 ≤ 2^21) (hk : k < L) :
    (cross A L r).testBit k = true ↔ ∃ d ≤ r+1, d.Prime ∧ d ∣ A+k := by
  induction r with
  | zero =>
    rw [cross,show (0:ℕ).testBit k=false by simp,Bool.false_eq_true,false_iff]
    rintro ⟨d,hd,hp,_⟩
    have := hp.two_le
    omega
  | succ r ih =>
    have hu : (cross A L (r+1)).testBit k = true ↔
        (cross A L r).testBit k = true ∨ (r+2).Prime ∧ r+2 ∣ A+k := by
      rw [cross]
      split
      · rename_i h
        rw [testBit_or,Bool.or_eq_true,multiples_mod (by omega) (by omega) hk,
          and_iff_right ((p0_spec (by omega : r+2 < 8400)).mp h)]
      · rename_i h
        rw [← p0_spec (by omega : r+2 < 8400)]
        simp [h]
    rw [hu,ih (by omega)]
    constructor
    · rintro (⟨d,hd,hp⟩|h)
      · exact ⟨d,by omega,hp⟩
      · exact ⟨_,le_rfl,h⟩
    · rintro ⟨d,hd,hp⟩
      rcases eq_or_lt_of_le hd with rfl|h
      · exact Or.inr hp
      · exact Or.inl ⟨d,by omega,hp⟩

theorem chunk_spec (ha : 8400 ≤ A) (hl : L+8301 ≤ 2^21) (hu : A+L ≤ 8302^2)
    (hk : k < L) :
    (chunk A L).testBit k = true ↔ (A+k).Prime := by
  have he : (cross A L 8300).testBit k = true ↔ ¬(A+k).Prime := by
    rw [cross_spec le_rfl hl hk]
    constructor
    · rintro ⟨d,hd,hp,h⟩
      exact not_prime_of_dvd_of_lt h hp.two_le (by omega)
    · intro h
      have hn := minFac_sq_le_self (show 0 < A+k by omega) h
      have hs : (A+k).minFac ≤ 8301 := by nlinarith
      exact ⟨_,hs,Nat.minFac_prime (by omega),minFac_dvd _⟩
  rw [chunk,testBit_xor,testBit_and,testBit_two_pow_sub_one,decide_eq_true hk]
  cases h : (cross A L 8300).testBit k <;> simp [h] at he ⊢ <;> tauto

def lower (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk i (B*m+1) >>> (B*j)) m

def upper (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk (2*i) (2*(B*m)+1) >>> (2*(B*j))) m

theorem events_at (hi : 8400 ≤ i) (hl : B*m ≤ 1000000)
    (hu : i+B*m ≤ 33780000) (hj : j < m) :
    Events B j (i+B*j) (lower i B m) (upper i B m) := by
  intro t ht
  have hh := Nat.mul_le_mul_left B hj
  rw [Nat.mul_succ] at hh
  constructor
  · rw [lower,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec hi (by omega) (by omega) (by omega)]
    rw [show i+(B*j+(t+1))=i+B*j+t+1 by omega]
  · rw [upper,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec (by omega) (by omega) (by omega) (by omega)]
    rw [show 2*i+(2*(B*j)+(2*t+1))=2*(i+B*j+t)+1 by omega]

def primes (c : ℕ) :=
  let A := c-2048
  if 5000 ≤ A ∧ A+16384 ≤ 4102^2 then Batch.chunk A 16384 <<< A else 0

theorem primes_sound (c : ℕ) : Batch.SoundPrime (primes c) := by
  intro k hk
  unfold primes at hk
  dsimp only at hk
  split at hk
  · rename_i h
    rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hk
    by_cases hl : k-(c-2048) < 16384
    · have he := (Batch.chunk_spec h.1 (by decide) h.2 hl).mp hk.2
      rwa [Nat.add_sub_of_le hk.1] at he
    exact (Batch.outside hl (Batch.cross (c-2048) 16384 4100) hk.2).elim
  · simp at hk

end A239428.Extend
