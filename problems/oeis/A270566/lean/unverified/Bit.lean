import Mathlib

def pool (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pool f b k ||| (b <<< f k)

def twice (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => twice f b k ||| (pool f b k &&& (b <<< f k))

def quad (c b i : ℕ) : ℕ :=
  let t : ℤ := (i : ℤ)-b
  (t*(c*t+1)/2).toNat

def fourth (x : ℕ) : ℕ := x^4

def hitsZ := pool (quad 7 535) 1 1071
def hitsY := pool (quad 3 817) hitsZ 1635
def hitsX := pool fourth hitsY 32
def doubleHits := twice fourth hitsY 32 ||| pool fourth (twice (quad 3 817) hitsZ 1635) 32

def holes := [0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
    8888, 9665].foldr (fun (n b : ℕ) => b ||| (1 <<< n)) 0

def mask : ℕ := (1 <<< 1000001) - 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma checked : hitsX &&& (doubleHits ||| holes) &&& mask = mask := by
  decide +kernel

lemma from_pool {f : ℕ → ℕ} {b k n : ℕ} (h : (pool f b k).testBit n) :
    ∃ i < k, ∃ m, b.testBit m ∧ n = f i + m := by
  induction k with
  | zero => simp [pool] at h
  | succ k ih =>
    simp only [pool,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h1,h2⟩
    · obtain ⟨i,hi,H⟩ := ih h
      exact ⟨i,by omega,H⟩
    · exact ⟨k,by omega,n-f k,h2,by omega⟩

lemma from_twice {f : ℕ → ℕ} {b k n : ℕ} (h : (twice f b k).testBit n) :
    ∃ i j m t, i ≠ j ∧ b.testBit m ∧ n = f i + m ∧ b.testBit t ∧ n = f j + t := by
  induction k with
  | zero => simp [twice] at h
  | succ k ih =>
    simp only [twice,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h1,h2,h3⟩
    · exact ih h
    · obtain ⟨i,hi,m,hb,he⟩ := from_pool h1
      exact ⟨i,k,m,n-f k,by omega,hb,he,h3,by omega⟩

lemma in_holes {n : ℕ} (h : holes.testBit n) : n ∈ exceptional := by
  simp only [holes,List.foldr,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,
    Nat.testBit_zero] at h
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton]
  omega

lemma coverage {n : ℕ} (hn : n ≤ 1000000) :
    hitsX.testBit n ∧ (doubleHits.testBit n ∨ n ∈ exceptional) := by
  have hc := congrArg (fun t : ℕ => t.testBit n) checked
  have hm : mask.testBit n := by
    rw [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,Bool.and_eq_true,
    Bool.or_eq_true] at hc
  exact ⟨hc.1,hc.2.imp_right in_holes⟩
