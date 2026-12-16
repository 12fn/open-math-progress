import pairs

namespace OMA.DecimalRace
open Finset S_oeis_a245626

/-- Put a bit at index s*i for each i in A. -/
def pack (s : ℕ) (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2^(s*i)

theorem pack_bit (s : ℕ) (hs : 0 < s) (A : Finset ℕ) (j : ℕ) :
    (pack s A).testBit j = true ↔ ∃ i ∈ A, s*i = j := by
  have hinj : Set.InjOn (fun i : ℕ => s*i) A := fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hs e
  have he : pack s A = ∑ b ∈ A.image (fun i => s*i), 2^b := (sum_image hinj).symm
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    mem_image]

/-- The first m bits spaced s positions apart, starting from zero. -/
def grid (s m : ℕ) : ℕ := (2^(s*m)-1)/(2^s-1)

theorem grid_eq_pack (s m : ℕ) (hs : 0 < s) : grid s m = pack s (range m) := by
  have htwo : 2 ≤ 2^s := by exact Nat.le_self_pow (by omega) 2
  simp only [grid, pack, pow_mul]
  exact (Nat.geomSum_eq htwo m).symm

theorem grid_bit (s m j : ℕ) (hs : 0 < s) :
    (grid s m).testBit j = true ↔ s ∣ j ∧ j < s*m := by
  rw [grid_eq_pack s m hs, pack_bit s hs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨dvd_mul_right _ _, Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hs⟩
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, mem_range.mpr ((Nat.mul_lt_mul_left hs).mp h), rfl⟩

theorem pack_mod (s : ℕ) (A : Finset ℕ) (ha : A.card < 2^s-1) :
    pack s A % (2^s-1) = A.card := by
  have hbase : 2^s ≡ 1 [MOD 2^s-1] := Nat.modEq_sub (Nat.one_le_two_pow)
  have hcong (B : Finset ℕ) : pack s B ≡ B.card [MOD 2^s-1] := by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert i B hi ih =>
      rw [pack, sum_insert hi, card_insert_of_notMem hi, add_comm B.card]
      exact (by simpa [pow_mul] using hbase.pow i : 2^(s*i) ≡ 1 [MOD 2^s-1]).add ih
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hcong A


def laneCount (x s m r : ℕ) : ℕ := ((x >>> r) &&& grid s m) % (2^s-1)

theorem laneCount_spec (x s m r : ℕ) (hs : 0 < s) (hm : m < 2^s-1) :
    laneCount x s m r = ((range m).filter (fun i => x.testBit (s*i+r))).card := by
  let A := (range m).filter (fun i => x.testBit (s*i+r))
  have eqpack : ((x >>> r) &&& grid s m) = pack s A := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
      grid_eq_pack s m hs, pack_bit s hs, mem_range, A, mem_filter]
    constructor
    · rintro ⟨hb, i, hi, rfl⟩
      exact ⟨i, ⟨hi, by simpa [Nat.add_comm] using hb⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
      exact ⟨by simpa [Nat.add_comm] using hb, i, hi, rfl⟩
  unfold laneCount
  rw [eqpack, pack_mod s A]
  exact lt_of_le_of_lt ((card_filter_le ..).trans_eq (card_range _)) hm

def popCount (x s m : ℕ) : ℕ := ∑ r ∈ range s, laneCount x s m r

theorem popCount_spec (x s m : ℕ) (hs : 0 < s) (hm : m < 2^s-1) :
    popCount x s m = ((range (m*s)).filter (fun i => x.testBit i)).card := by
  simp only [popCount, laneCount_spec _ _ _ _ hs hm, card_filter]
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih (by omega), Nat.mul_comm s m]

def withoutBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem withoutBits_bit (a b i : ℕ) :
    (withoutBits a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i ≠ true := by
  simp only [withoutBits, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def sieve (N : ℕ) : ℕ → ℕ
  | 0 => (2^(N-2)-1) <<< 2
  | k+1 =>
    let d := k+2
    let prev := sieve N k
    if prev.testBit d then withoutBits prev (grid d (N/d+1) ^^^ 2^d) else prev

theorem sieve_bit (N k i : ℕ) : (sieve N k).testBit i = true ↔
    2 ≤ i ∧ i < N ∧ (i.Prime ∨ k+1 < i.minFac) := by
  induction k generalizing i with
  | zero =>
    simp only [sieve, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, by omega, Or.inr (Nat.minFac_prime (by omega : i ≠ 1)).two_le⟩
    · omega
  | succ k ih =>
    let d := k+2
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hdpos : 0 < d := by omega
    have hfac (x : ℕ) (hx : 2 ≤ x) : x.minFac ≤ x :=
      Nat.le_of_dvd (by omega) (Nat.minFac_dvd x)
    change Nat.testBit (if (sieve N k).testBit d then withoutBits (sieve N k) (grid d (N/d+1) ^^^ 2^d) else sieve N k) i = true ↔ _
    by_cases he : (sieve N k).testBit d = true
    · rw [if_pos he, withoutBits_bit, ih]
      have hpd : d.Prime := by
        rcases (ih d).mp he with ⟨_, _, hp | h⟩
        · exact hp
        · exact Nat.prime_def_minFac.mpr ⟨hd, le_antisymm (hfac d hd) h⟩
      by_cases hi : i < N
      · have hb : (grid d (N/d+1) ^^^ 2^d).testBit i = true ↔ d ∣ i ∧ i ≠ d := by
          have hlim := hi.trans (Nat.lt_mul_div_succ N hdpos)
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hdi : i=d
          · subst i
            simp [grid_bit, hdpos, hlim]
          · simp [Ne.symm hdi, grid_bit, hdpos, hlim, hdi]
        simp only [ne_eq, hb]
        constructor
        · rintro ⟨⟨hi2, _, hp | hf⟩, hn⟩
          · exact ⟨hi2, hi, Or.inl hp⟩
          · by_cases h : i.Prime
            · exact ⟨hi2, hi, Or.inl h⟩
            · have hne : i.minFac ≠ d := by
                rintro h'
                exact hn ⟨h' ▸ Nat.minFac_dvd i, fun e => h (e ▸ hpd)⟩
              exact ⟨hi2, hi, Or.inr (by dsimp [d] at hne; omega)⟩
        · rintro ⟨hi2, _, h⟩
          refine ⟨⟨hi2, hi, h.imp_right (by omega)⟩, ?_⟩
          rintro ⟨hdiv, hne⟩
          rcases h with hp | hf
          · rcases (Nat.dvd_prime hp).mp hdiv with h1 | hh <;> omega
          · have := Nat.minFac_le_of_dvd hd hdiv
            dsimp [d] at this
            omega
      · simp [hi]
    · rw [if_neg he, ih]
      have hmiss := mt (ih d).mpr he
      constructor
      · rintro ⟨hi2, hi, h | h⟩
        · exact ⟨hi2, hi, Or.inl h⟩
        · have hne : i.minFac ≠ d := by
            intro hx
            have hle := hfac i hi2
            have hpr := Nat.minFac_prime (by omega : i ≠ 1)
            exact hmiss ⟨hd, by omega, Or.inl (hx ▸ hpr)⟩
          exact ⟨hi2, hi, Or.inr (by dsimp [d] at hne; omega)⟩
      · rintro ⟨hi2, hi, h⟩
        exact ⟨hi2, hi, h.imp_right (by omega)⟩

end OMA.DecimalRace
