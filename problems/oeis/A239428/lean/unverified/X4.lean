import X3
namespace A239428.Extend
open Nat OMA.S_oeis_a239428 Seg

variable {w B C m j k i : ℕ}

def Verified (i c : ℕ) :=
  intervalCount i = c ∧ ∀ n, 53 ≤ n → n ≤ i+6144 → 1 < a n

theorem start : Verified 8258897 506210 := ⟨Batch.stage8258897.1.1,fun _ hl hu => Batch.through_pow23 hl (by omega)⟩

def certify (i B m C k c d : ℕ) : Bool :=
  let z := test B m C (primes c) (lower i B m) (upper i B m)
  seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 6000).2 6000 (B*m-6000) == 2^(B*m-6000)-1

theorem advance_many {c d : ℕ} (hi : 8400 ≤ i) (hb : 0 < B)
    (hl : B*m ≤ 1000000) (hu : i+B*m ≤ 33780000)
    (hk : B*k+6144 ≤ B*m)
    (hc : Verified i c) (ht : certify i B m C k c d = true) :
    Verified (i+B*k) d := by
  let z := test B m C (primes c) (lower i B m) (upper i B m)
  change (seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 6000).2 6000 (B*m-6000) == 2^(B*m-6000)-1) = true at ht
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨h₀,h₁⟩,hz⟩,hw⟩ := ht
  have hs := hc.1.trans h₀.symm
  have hh := test_spec (by omega : 0 < i) hb (fun _ hj => events_at hi hl hu hj) (primes_sound c) hs hz
  constructor
  · have ht' (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
      induction j with
      | zero => simpa using hs
      | succ j ih =>
        rw [mul_succ,← add_assoc]
        exact (lane (by omega) (show j < m by omega) (events_at hi hl hu (by omega))
          (primes_sound c) (ih (by omega)) hz).1
    have hm : k ≤ m := le_of_mul_le_mul_left (by omega : B*k ≤ B*m) hb
    exact (ht' _ hm).trans h₁
  intro n hn hn'
  by_cases h : n ≤ i+6144
  · exact hc.2 _ hn h
  have hr := from_window (n:=n-(i+1)) (by omega) (by omega) hw
  have ha := (rows_spec hh.2 (by omega : 6000 ≤ i) _).2 hr
  rwa [show i+(n-(i+1))+1 = n by omega] at ha

def block (i c d k C : ℕ) := certify i 128 1024 C k c d

theorem next {c d : ℕ} (hi : 8400 ≤ i) (hu : i+131072 ≤ 33780000) (hk : k ≤ 976)
    (hc : Verified i c) (ht : block i c d k C = true) :
    Verified (i+128*k) d :=
  advance_many (C:=C) hi (by decide : 0 < 128) (by decide : 128*1024 ≤ 1000000)
    hu (by omega) hc ht

end A239428.Extend
