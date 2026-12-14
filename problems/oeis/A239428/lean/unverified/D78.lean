import D77
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def Valid (i s : ℕ) :=
  ∀ k : ℕ, s.testBit k = true → (intervalCount (i+k+1)).Prime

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

def p0 := sieve 5000 13 70
def cross (A L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    let d := r+2
    let q := cross A L r
    if p0.testBit d then q ||| (multiples d (L+d) 21 >>> (A%d)) else q

def chunk (A L : ℕ) := (2^L-1) ^^^ (cross A L 4100 &&& (2^L-1))

def p1 := p0 ||| (chunk 5000 530000 <<< 5000)


theorem p0_spec {d : ℕ} (hd : d < 5000) : p0.testBit d = true ↔ d.Prime :=
  sieve_spec hd (by decide) (by decide)

theorem multiples_mod {A L d : ℕ} (hd : 0 < d) (hl : L+d ≤ 2^21) (hk : k < L) :
    (multiples d (L+d) 21 >>> (A%d)).testBit k = true ↔ d ∣ A+k := by
  have h := Nat.mod_lt A hd
  rw [testBit_shiftRight,multiples_spec (by omega)]
  have he : d ∣ A+k ↔ d ∣ A%d+k := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
  rw [he]
  exact ⟨fun ⟨q,_,hq⟩ => ⟨q,hq.symm⟩,fun ⟨q,hq⟩ =>
    ⟨q,by have := Nat.le_mul_of_pos_left q hd;omega,hq.symm⟩⟩

end A239428.Batch
