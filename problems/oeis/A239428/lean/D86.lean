import D85
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def bits (i C : ℕ) :=
  test 128 1024 C p1 (lower i 128 1024) (upper i 128 1024)

def recordAt (i c d k C v : ℕ) : Bool :=
  block i c d k C && tally (4*k) (bits i C).2 32 == v

def Prefix (i c g : ℕ) := Verified i c ∧ g ≤ (good 0 i).card

theorem first : Prefix 50001 4459 0 := ⟨start,Nat.zero_le _⟩

theorem count_next {c d g v : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000)
    (hk : k ≤ 988) (hc : Prefix i c g) (ht : recordAt i c d k C v = true) :
    Prefix (i+128*k) d (g+v) := by
  rw [recordAt,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨next hi hu hk hc.1 ht.1,?_⟩
  rw [good_split (Nat.le_add_right i (128*k))]
  apply Nat.add_le_add hc.2
  have hh := ht.1
  change (seed 128 C 0 == c && seed 128 C k == d && (bits i C).1 &&
    window (rows (bits i C).2 4500).2 4500 (128*1024-4500) == 2^(128*1024-4500)-1) = true at hh
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  have he := test_spec (by omega : 0 < i) (by decide : 0 < 128)
    (fun _ hj => events_at hi (by decide : 128*1024 ≤ 1000000) hu hj)
    p1_sound (hc.1.1.trans hh.1.1.1.symm) hh.1.2
  rw [← ht.2,show 128*k=32*(4*k) by omega]
  exact tally_spec he.2 (4*k)

end A239428.Batch
