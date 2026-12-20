import M32
import M36
import M40
import M44
import M52
import M60
import M64
import M68
import M72
import M76
import M80
import M84
import M88
import M92
import M96
import M100

namespace Seeds
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def HasSeed (n : ℕ) := ∃ a b, Seed a b n

def fromBits (u j : ℕ) : ℤ := sign (u.testBit j)
lemma fromBits_sign (u : ℕ) : Signs (fromBits u) := by
  intro j
  unfold fromBits
  cases u.testBit j <;> decide

def checkWitness (n u v : ℕ) :=
  (List.range (n-1)).all fun i =>
    decide (ac (fromBits u) (n-1) (i+1) + ac (fromBits v) (n+1) (i+1) = 0)

lemma witness {n : ℕ} (hn : 3≤n) (u v : ℕ) (h : checkWitness n u v = true) : HasSeed n := by
  refine ⟨fromBits u, fromBits v, (reduction (fromBits_sign u) (fromBits_sign v) hn).mpr ?_⟩
  rintro (_|i) hi hm
  · omega
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

theorem exists6 : HasSeed 3 := witness (by decide) 2 8 (by decide +kernel)
theorem exists8 : HasSeed 4 := witness (by decide) 6 8 (by decide +kernel)
theorem exists12 : HasSeed 6 := witness (by decide) 6 80 (by decide +kernel)
theorem exists16 : HasSeed 8 := witness (by decide) 110 176 (by decide +kernel)
theorem exists20 : HasSeed 10 := witness (by decide) 50 1376 (by decide +kernel)
theorem exists24 : HasSeed 12 := witness (by decide) 1810 2656 (by decide +kernel)
theorem exists28 : HasSeed 14 := witness (by decide) 1342 20880 (by decide +kernel)
theorem exists48 : HasSeed 24 := witness (by decide) 7877466 11416128 (by decide +kernel)
theorem exists56 : HasSeed 28 := witness (by decide) 109777886 195140112 (by decide +kernel)

theorem targets {n : ℕ} (h : n = 30 ∨ n = 33 ∨ n = 35 ∨ n = 36 ∨
    n = 38 ∨ n = 42 ∨ n = 44 ∨ n = 46) : ¬ HasSeed n := by
  rintro ⟨a,b,H⟩
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude60 a b H
  · exact no_odd_seed (by decide) (by decide) H
  · exact no_odd_seed (by decide) (by decide) H
  · exact exclude72 a b H
  · exact exclude76 a b H
  · exact exclude84 a b H
  · exact exclude88 a b H
  · exact exclude92 a b H

theorem spectrum100 (n : ℕ) (lo : 3≤n) (hi : n≤50) :
    HasSeed n ↔ n=3 ∨ n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12 ∨ n=14 ∨ n=24 ∨ n=28 := by
  constructor
  · rintro ⟨a,b,H⟩
    by_contra other
    have even : n%2=0 := by
      by_contra odd
      exact no_odd_seed (by omega) (by omega) H
    have h : n=16 ∨ n=18 ∨ n=20 ∨ n=22 ∨ n=26 ∨ n=30 ∨ n=32 ∨ n=34 ∨ n=36 ∨ n=38 ∨ n=40 ∨ n=42 ∨ n=44 ∨ n=46 ∨ n=48 ∨ n=50 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exclude32 a b H
    · exact exclude36 a b H
    · exact exclude40 a b H
    · exact exclude44 a b H
    · exact exclude52 a b H
    · exact exclude60 a b H
    · exact exclude64 a b H
    · exact exclude68 a b H
    · exact exclude72 a b H
    · exact exclude76 a b H
    · exact exclude80 a b H
    · exact exclude84 a b H
    · exact exclude88 a b H
    · exact exclude92 a b H
    · exact exclude96 a b H
    · exact exclude100 a b H
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact exists6
    · exact exists8
    · exact exists12
    · exact exists16
    · exact exists20
    · exact exists24
    · exact exists28
    · exact exists48
    · exact exists56

#print axioms targets
#print axioms spectrum100
end Seeds
