import J45
namespace A239428.Extend
open Nat OMA.S_oeis_a239428 Seg
open Batch (pack read units sweep Events Tape SoundPrime read_pack sweep_spec read_bit units_at Valid pack_end)
variable {w B C m j k i : ℕ}

def seed (B C j : ℕ) := B + ((C &&& (2^21-1)) + (((C >>> 21) &&& (2^21-1))*j)/1024 +
  ((C >>> (42+9*j)) &&& 511))

def label (B C j : ℕ) :=
  if seed B C j - B ≤ seed B C (j+1) then 1 <<< (seed B C (j+1)-(seed B C j-B)) else 0


theorem seed_ge (B C j : ℕ) : B ≤ seed B C j := Nat.le_add_right ..

theorem label_spec {d : ℕ} (h : (label B C j).testBit d = true) :
    seed B C j+d-B = seed B C (j+1) := by
  have := seed_ge B C j
  unfold label at h
  split at h
  · rw [Nat.one_shiftLeft,testBit_two_pow,decide_eq_true_eq] at h
    omega
  · simp at h

def process (B m C p a b : ℕ) :=
  let q := pack (2*B+1) (fun j => p >>> (seed B C j-B)) m
  let r := pack (2*B+1) (label B C) m
  sweep B m a b B q r

def test (B m C p a b : ℕ) :=
  let result := process B m C p a b
  let s := pack B (fun j => result.2 >>> ((2*B+1)*j)) m
  (read (2*B+1) m result.1 B == units (2*B+1) m,s)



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

theorem test_spec {p a b : ℕ} (hi : 0 < i) (hb : 0 < B)
    (he : ∀ j < m, Events B j (i+B*j) a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C 0)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B*m) = seed B C m ∧ Valid i (test B m C p a b).2 := by
  have hj (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
    induction j with
    | zero => simpa using hc
    | succ j ih =>
      rw [mul_succ,← add_assoc]
      exact (lane (by omega) (show j < m by omega) (he j (by omega))
        hp (ih (by omega)) ht).1
  refine ⟨hj _ le_rfl,?_⟩
  intro k hk
  have hl : k < B*m := by
    by_contra! h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit k = true at hk
    rw [pack_end _ _ _ h] at hk
    contradiction
  have hkm : k/B < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  have hd := Nat.div_add_mod k B
  have ht' := (lane (by omega : 0 < i+B*(k/B)) hkm (he _ hkm) hp
    (hj _ hkm.le) ht).2 (k%B) (Nat.mod_lt k hb)
  rw [add_assoc i,hd] at ht'
  exact ht' hk

end A239428.Extend
