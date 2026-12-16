import D76
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def process (B m C p a b : ℕ) :=
  let q := pack (2*B+1) (fun j => p >>> (seed B C j-B)) m
  let r := pack (2*B+1) (label B C) m
  sweep B m a b B q r

def test (B m C p a b : ℕ) :=
  let result := process B m C p a b
  let s := pack B (fun j => result.2 >>> ((2*B+1)*j)) m
  (read (2*B+1) m result.1 B == units (2*B+1) m,s)

def SoundPrime (p : ℕ) := ∀ k, p.testBit k = true → k.Prime

theorem lane {p a b : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C j)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B)=seed B C (j+1) ∧
    ∀ k < B, (test B m C p a b).2.testBit (B*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  let q := pack (2*B+1) (fun l => p >>> (seed B C l-B)) m
  let r := pack (2*B+1) (label B C) m
  have hq : Tape B j 0 (intervalCount (i+0)) q Nat.Prime := by
    intro d _ hd h
    rw [add_zero,hc,show seed B C j+d-B=seed B C j-B+d by have := seed_ge B C j;omega]
    unfold q at h
    rw [read_pack _ hj (by omega),testBit_shiftRight] at h
    exact hp _ h
  have hr : Tape B j 0 (intervalCount (i+0)) r (fun z => z=seed B C (j+1)) := by
    intro d _ hd h
    unfold r at h
    rw [read_pack _ hj (by omega)] at h
    rw [add_zero,hc]
    exact label_spec h
  have hh := sweep_spec hi hj he (zero_add B) hq hr
  constructor
  · apply hh.1
    change (read (2*B+1) m (process B m C p a b).1 B == units (2*B+1) m) = true at ht
    have hb := congrArg (fun z : ℕ => z.testBit ((2*B+1)*j)) (eq_of_beq ht)
    simp only [read_bit _ _ (by omega : 0 < 2*B+1) hj,units_at (by omega : 0 < 2*B+1) hj] at hb
    exact hb
  · intro k hk h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit (B*j+k) = true at h
    rw [read_pack _ hj hk,testBit_shiftRight] at h
    exact hh.2 k hk h

end A239428.Batch
