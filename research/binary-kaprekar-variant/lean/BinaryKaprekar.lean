import Mathlib

/-!
# A Kaprekar routine in base 2

Source: S. Takahashi, U. Lee, H. Manabe, A. Murakami, D. Minematsu, K. Omori, R. Miyadera,
*Curious properties of iterative sequences*, Parabola 59 (2023), no. 3, Definition 7, Conjecture 8.

> **Definition 7.** We choose any natural number n in base 2. We sort the digits of n in descending
> order, and let α₂ be the second-largest number. Subsequently, we sort the digits of n in ascending
> order and let β₂ be the second-smallest number. These numbers may have leading zeros, which are
> retained. Then, we subtract α₂ − β₂ to generate the next number, K₂,₂(n).
>
> **Conjecture 8.** Let n be a natural number, such that m ≥ 3. (i) When the binary digit length of
> n is 2m, the sequence {K₂,₂^t(n) : t = 1, 2, ...} reaches the fixed point 2^(2m) − 3 × 2^m + 1.
> (ii) When the binary digit length of n is 2m + 1, the sequence {K₂,₂^t(n) : t = 1, 2, ...} enters
> a loop of the two numbers
> 2^(2m+1) − 7 × 2^m + 2^(m−2) + 1 and 2^(2m+1) − 7 × 2^m + 10 × 2^(m−2) + 1.

Reading: all numbers of the sequence are written with the same number `L` of digits, and the list of
rearrangements contains each number once. Table 1 of the paper fits only this reading: with repetitions
`α₂` would be the largest number, and `101001` would not be a fixed point.
The number `11...1` has only one rearrangement and is excluded.

## Definitions (below, before any proof)
`digitList`, `rearrangements`, `alpha2`, `beta2`, `K`. Later: `fixedPoint`, `loopA`, `loopB`.

## Main statements
* `conjecture8`: the conjecture, with the number `m - 1` of steps after which the end is reached.
* `even_length`, `odd_length`: the same for all numbers written with leading zeros.
* `row_zero`, `row_one`, `row_two`, `row_single`: the table of the proof.
* `rearrangements_all_ones`, `two_le_card`: the exception, and that there is no other one.
-/

namespace BinaryKaprekar

/-- The binary digits of `n`, lowest digit first, with leading zeros up to the length `L`. -/
def digitList (L n : ℕ) : List ℕ :=
  Nat.digits 2 n ++ List.replicate (L - (Nat.digits 2 n).length) 0

/-- All numbers that one gets by rearranging these `L` digits, each number once. -/
def rearrangements (L n : ℕ) : Finset ℕ :=
  ((digitList L n).permutations.map (Nat.ofDigits 2)).toFinset

/-- The second largest of these numbers. (The value `0` if there is only one number.) -/
def alpha2 (L n : ℕ) : ℕ := ((rearrangements L n).sort (· ≥ ·)).getD 1 0

/-- The second smallest of these numbers. (The value `0` if there is only one number.) -/
def beta2 (L n : ℕ) : ℕ := ((rearrangements L n).sort (· ≤ ·)).getD 1 0

/-- One step of the routine for numbers with `L` digits. -/
def K (L n : ℕ) : ℕ := alpha2 L n - beta2 L n

/-! ### Second entry of a sorted list -/

lemma getD_one_of_sorted {r : ℕ → ℕ → Prop} [Std.Antisymm r] {l : List ℕ} (hl : l.Pairwise r)
    (hd : l.Nodup) {a v : ℕ} (ha : a ∈ l) (hv : v ∈ l) (hva : v ≠ a) (h1 : ∀ x ∈ l, r a x)
    (h2 : ∀ x ∈ l, x ≠ a → r v x) : l.getD 1 0 = v := by
  match l with
  | [] => simp at ha
  | [x] => simp_all
  | x :: y :: t =>
    simp only [List.pairwise_cons, List.nodup_cons, List.mem_cons] at *
    have hx : x = a := by
      by_contra hne
      have : a = y ∨ a ∈ t := by tauto
      exact hne (antisymm (hl.1 a this) (h1 x (Or.inl rfl)))
    subst hx
    have hy : y = v := by
      by_contra hne
      have h3 : v ∈ t := by tauto
      exact hne (antisymm (hl.2.1 v h3) (h2 y (by tauto) (by tauto)))
    simp [hy]

/-! ### Values of 0-1 lists -/

lemma ofDigits_ones (k : ℕ) : Nat.ofDigits 2 (List.replicate k 1) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; omega

lemma ofDigits_zeros (k : ℕ) : Nat.ofDigits 2 (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

/-- A 0-1 list with `k` ones and `z` zeros has the largest value `2^(k+z) - 2^z`,
or at most `2^(k+z) - 2^z - 2^(z-1)`. -/
lemma upper (l : List ℕ) (h : ∀ x ∈ l, x < 2) :
    Nat.ofDigits 2 l + 2 ^ l.count 0 = 2 ^ (l.count 1 + l.count 0) ∨
    2 * Nat.ofDigits 2 l + 3 * 2 ^ l.count 0 ≤ 2 * 2 ^ (l.count 1 + l.count 0) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    have hz : 0 < 2 ^ l.count 0 := by positivity
    rw [Nat.ofDigits_cons]
    interval_cases b
    · simp only [List.count_cons_self, List.count_cons_of_ne (show (0 : ℕ) ≠ 1 by decide),
        ← add_assoc, pow_succ]
      omega
    · simp only [List.count_cons_self, List.count_cons_of_ne (show (1 : ℕ) ≠ 0 by decide),
        add_right_comm _ 1, pow_succ]
      rcases Nat.eq_zero_or_pos (l.count 0) with h0 | h0
      · rw [h0] at ih ⊢
        simp only [pow_zero, add_zero] at *
        omega
      · obtain ⟨z, hz⟩ : ∃ z, l.count 0 = z + 1 := ⟨l.count 0 - 1, by omega⟩
        have : 0 < 2 ^ z := by positivity
        rw [hz] at ih ⊢
        simp only [← add_assoc, pow_succ] at *
        omega

/-- The smallest value is `2^k - 1`, and all others are at least `2^k - 1 + 2^(k-1)`. -/
lemma lower (l : List ℕ) (h : ∀ x ∈ l, x < 2) :
    Nat.ofDigits 2 l + 1 = 2 ^ l.count 1 ∨ 3 * 2 ^ l.count 1 ≤ 2 * Nat.ofDigits 2 l + 2 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    rw [Nat.ofDigits_cons]
    interval_cases b
    · simp only [List.count_cons_of_ne (show (0 : ℕ) ≠ 1 by decide)]
      rcases Nat.eq_zero_or_pos (l.count 1) with h0 | h0
      · rw [h0] at ih ⊢
        simp only [pow_zero] at *
        omega
      · obtain ⟨z, hz⟩ : ∃ z, l.count 1 = z + 1 := ⟨l.count 1 - 1, by omega⟩
        have : 0 < 2 ^ z := by positivity
        rw [hz] at ih ⊢
        simp only [pow_succ] at *
        omega
    · simp only [List.count_cons_self, pow_succ]
      omega

/-! ### The digit list -/

section digitList
variable {L n : ℕ}

lemma digitList_lt (x : ℕ) (hx : x ∈ digitList L n) : x < 2 := by
  rcases List.mem_append.1 hx with h | h
  · exact Nat.digits_lt_base (by norm_num) h
  · rw [List.eq_of_mem_replicate h]; norm_num

lemma ofDigits_digitList : Nat.ofDigits 2 (digitList L n) = n := by
  rw [digitList, Nat.ofDigits_append, Nat.ofDigits_digits, ofDigits_zeros]; simp

lemma length_digitList (h : n < 2 ^ L) : (digitList L n).length = L := by
  have : (Nat.digits 2 n).length ≤ L := (Nat.digits_length_le_iff (by norm_num) n).2 h
  simp [digitList, this]

/-- A 0-1 list of length `L` is the digit list of its value. -/
lemma digitList_ofDigits {l : List ℕ} (h : ∀ x ∈ l, x < 2) (hL : l.length = L) :
    Nat.ofDigits 2 l < 2 ^ L ∧ digitList L (Nat.ofDigits 2 l) = l := by
  have h1 : Nat.ofDigits 2 l < 2 ^ L := hL ▸ Nat.ofDigits_lt_base_pow_length (by norm_num) h
  exact ⟨h1, Nat.ofDigits_inj_of_len_eq (b := 2) (by norm_num) (by rw [length_digitList h1, hL])
    (fun x hx => digitList_lt x hx) h ofDigits_digitList⟩

end digitList

lemma count_add_count {l : List ℕ} (h : ∀ x ∈ l, x < 2) : l.count 1 + l.count 0 = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    interval_cases b <;> simp <;> omega

lemma perm_of_count {l l' : List ℕ} (h : ∀ x ∈ l, x < 2) (h' : ∀ x ∈ l', x < 2)
    (h1 : l.count 1 = l'.count 1) (h0 : l.count 0 = l'.count 0) : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  rcases Nat.lt_or_ge a 2 with ha | ha
  · interval_cases a <;> assumption
  · rw [List.count_eq_zero_of_not_mem fun hm => absurd (h a hm) (by omega),
      List.count_eq_zero_of_not_mem fun hm => absurd (h' a hm) (by omega)]

/-- `n` has `L` binary digits (leading zeros allowed), `k` ones and `z` zeros. -/
def Has (L n k z : ℕ) : Prop :=
  n < 2 ^ L ∧ (digitList L n).count 1 = k ∧ (digitList L n).count 0 = z

lemma Has.add {L n k z : ℕ} (h : Has L n k z) : k + z = L := by
  rw [← h.2.1, ← h.2.2, count_add_count digitList_lt, length_digitList h.1]

lemma mem_rearrangements {L n x : ℕ} :
    x ∈ rearrangements L n ↔ ∃ l : List ℕ, l.Perm (digitList L n) ∧ Nat.ofDigits 2 l = x := by
  simp [rearrangements]

/-- The bounds for all rearrangements. -/
lemma mem_bounds {L n k z x : ℕ} (h : Has L n k z) (hx : x ∈ rearrangements L n) :
    (x + 2 ^ z = 2 ^ (k + z) ∨ 2 * x + 3 * 2 ^ z ≤ 2 * 2 ^ (k + z)) ∧
    (x + 1 = 2 ^ k ∨ 3 * 2 ^ k ≤ 2 * x + 2) := by
  obtain ⟨l, hl, rfl⟩ := mem_rearrangements.1 hx
  have hd : ∀ y ∈ l, y < 2 := fun y hy => digitList_lt y (hl.mem_iff.1 hy)
  have h1 := upper l hd
  have h2 := lower l hd
  rw [hl.count_eq, hl.count_eq, h.2.1, h.2.2] at h1
  rw [hl.count_eq, h.2.1] at h2
  exact ⟨h1, h2⟩

lemma mem_of_list {L n k z : ℕ} (h : Has L n k z) (l : List ℕ) (hd : ∀ x ∈ l, x < 2)
    (h1 : l.count 1 = k) (h0 : l.count 0 = z) : Nat.ofDigits 2 l ∈ rearrangements L n :=
  mem_rearrangements.2 ⟨l, perm_of_count hd digitList_lt (h1.trans h.2.1.symm)
    (h0.trans h.2.2.symm), rfl⟩

/-- `α₂ = 2^L - 2^z - 2^(z-1)`. -/
lemma alpha2_eq {L n k z : ℕ} (h : Has L n (k + 1) (z + 1)) :
    alpha2 L n + 3 * 2 ^ z = 2 ^ (k + z + 2) := by
  have hz : 0 < 2 ^ z := by positivity
  have hk := ofDigits_ones k
  have hk1 := ofDigits_ones (k + 1)
  have ma := mem_of_list h (List.replicate (z + 1) 0 ++ List.replicate (k + 1) 1)
    (by simp) (by simp [List.count_replicate]) (by simp [List.count_replicate])
  have mv := mem_of_list h (List.replicate z 0 ++ ([1, 0] ++ List.replicate k 1))
    (by simp; omega) (by simp [List.count_replicate]) (by simp [List.count_replicate])
  rw [Nat.ofDigits_append, ofDigits_zeros, List.length_replicate] at ma mv
  rw [Nat.ofDigits_append] at mv
  generalize Nat.ofDigits 2 (List.replicate (k + 1) 1) = x at *
  generalize Nat.ofDigits 2 (List.replicate k 1) = y at *
  have e : Nat.ofDigits 2 [1, 0] = 1 := by decide
  simp only [e, zero_add, List.length_cons, List.length_nil] at ma mv
  have ex : 2 ^ (z + 1) * x + 2 ^ (z + 1) = 2 ^ (k + z + 2) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hk1]; ring
  have ey : 2 ^ z * (1 + 2 ^ 2 * y) + 3 * 2 ^ z = 2 ^ (k + z + 2) := by
    rw [show k + z + 2 = z + 2 + k by ring, pow_add _ _ k, ← hk]; ring
  have hz1 : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
  have key : alpha2 L n = 2 ^ z * (1 + 2 ^ 2 * y) := by
    refine getD_one_of_sorted (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)
      (a := 2 ^ (z + 1) * x) ((Finset.mem_sort _).2 ma) ((Finset.mem_sort _).2 mv) (by omega) ?_ ?_
    all_goals
      intro w hw
      have hb := (mem_bounds h ((Finset.mem_sort _).1 hw)).1
      rw [show k + 1 + (z + 1) = k + z + 2 by ring] at hb
      omega
  omega

/-- `β₂ = 2^k - 1 + 2^(k-1)`. -/
lemma beta2_eq {L n k z : ℕ} (h : Has L n (k + 1) (z + 1)) :
    beta2 L n + 1 = 3 * 2 ^ k := by
  have hz : 0 < 2 ^ k := by positivity
  have hk := ofDigits_ones k
  have hk1 := ofDigits_ones (k + 1)
  have ma := mem_of_list h (List.replicate (k + 1) 1 ++ List.replicate (z + 1) 0)
    (by simp) (by simp [List.count_replicate]) (by simp [List.count_replicate])
  have mv := mem_of_list h (List.replicate k 1 ++ ([0, 1] ++ List.replicate z 0))
    (by simp; omega) (by simp [List.count_replicate]) (by simp [List.count_replicate])
  rw [Nat.ofDigits_append, ofDigits_zeros, List.length_replicate] at ma
  rw [Nat.ofDigits_append, Nat.ofDigits_append, ofDigits_zeros, List.length_replicate] at mv
  have e : Nat.ofDigits 2 [0, 1] = 2 := by decide
  simp only [e, mul_zero, add_zero] at ma mv
  have hz1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have key : beta2 L n = Nat.ofDigits 2 (List.replicate k 1) + 2 ^ k * 2 := by
    refine getD_one_of_sorted (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)
      (a := Nat.ofDigits 2 (List.replicate (k + 1) 1))
      ((Finset.mem_sort _).2 ma) ((Finset.mem_sort _).2 mv) (by omega) ?_ ?_
    all_goals
      intro w hw
      have hb := (mem_bounds h ((Finset.mem_sort _).1 hw)).2
      omega
  omega

/-- One step: `K(n) = 2^L + 1 - 3 (2^(k-1) + 2^(z-1))`. -/
lemma K_eq {L n k z : ℕ} (h : Has L n (k + 1) (z + 1)) (hL : 3 ≤ L) :
    beta2 L n ≤ alpha2 L n ∧ K L n + 3 * (2 ^ k + 2 ^ z) = 2 ^ (k + z + 2) + 1 := by
  have h1 := alpha2_eq h
  have h2 := beta2_eq h
  have h3 := h.add
  have key : 2 ^ k + 2 ^ z ≤ 2 ^ (k + z) + 1 := by
    have a : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have b : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    rw [pow_add]; nlinarith
  have h4 : 2 ^ 1 ≤ 2 ^ (k + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (k + z + 2) = 4 * 2 ^ (k + z) := by ring
  unfold K
  omega

/-! ### The table -/

/-- `n` has `L` binary digits, and the numbers of ones and zeros are `s` and `t` in some order. -/
def Pair (L n s t : ℕ) : Prop := Has L n s t ∨ Has L n t s

lemma Pair.add {L n s t : ℕ} (h : Pair L n s t) : s + t = L := by
  rcases h with h | h <;> have := h.add <;> omega

lemma Pair.K_eq {L n s t : ℕ} (h : Pair L n (s + 1) (t + 1)) (hL : 3 ≤ L) :
    K L n + 3 * (2 ^ s + 2 ^ t) = 2 ^ (s + t + 2) + 1 := by
  rcases h with h | h
  · exact (BinaryKaprekar.K_eq h hL).2
  · have := (BinaryKaprekar.K_eq h hL).2
    rw [add_comm (2 ^ s), add_comm s]
    exact this

/-- The word (highest digit first) of `K(n)`, once its value is known. -/
lemma word_of_value {L x : ℕ} (w : List ℕ) (hd : ∀ y ∈ w, y < 2) (hw : w.length = L)
    (hv : Nat.ofDigits 2 w.reverse = x) :
    (digitList L x).reverse = w ∧ Has L x (w.count 1) (w.count 0) := by
  have h := digitList_ofDigits (l := w.reverse) (L := L) (by simpa using hd) (by simpa using hw)
  rw [hv] at h
  refine ⟨by rw [h.2, List.reverse_reverse], h.1, ?_, ?_⟩ <;> rw [h.2, List.count_reverse]

/-- Row 1, `d = 0`: from `s = t = p + 2` to `1^p 010 0^p 1`. -/
theorem row_zero {L n p : ℕ} (h : Pair L n (p + 2) (p + 2)) :
    (digitList L (K L n)).reverse
      = List.replicate p 1 ++ [0, 1, 0] ++ List.replicate p 0 ++ [1] ∧
    Has L (K L n) (p + 2) (p + 2) := by
  have hs := h.add
  have hK := h.K_eq (by omega)
  have ho := ofDigits_ones p
  have := word_of_value (L := L) (x := K L n)
    (List.replicate p 1 ++ [0, 1, 0] ++ List.replicate p 0 ++ [1])
    (by simp; omega) (by simp; omega) (by
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Nat.ofDigits_append, Nat.ofDigits_cons,
        List.length_replicate, ofDigits_zeros]
      generalize Nat.ofDigits 2 (List.replicate p 1) = x at *
      have e : p + 1 + (p + 1) + 2 = p + p + 4 := by ring
      simp only [e, pow_add, ← ho] at hK ⊢
      push_cast at *
      nlinarith)
  refine ⟨this.1, ?_⟩
  convert this.2 using 1 <;> simp [List.count_replicate]

/-- Row 2, `d = 1`: from `{p + 2, p + 3}` to `1^p 0111 0^p 1`. -/
theorem row_one {L n p : ℕ} (h : Pair L n (p + 2) (p + 3)) :
    (digitList L (K L n)).reverse
      = List.replicate p 1 ++ [0, 1, 1, 1] ++ List.replicate p 0 ++ [1] ∧
    Has L (K L n) (p + 4) (p + 1) := by
  have hs := h.add
  have hK := h.K_eq (by omega)
  have ho := ofDigits_ones p
  have := word_of_value (L := L) (x := K L n)
    (List.replicate p 1 ++ [0, 1, 1, 1] ++ List.replicate p 0 ++ [1])
    (by simp; omega) (by simp; omega) (by
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Nat.ofDigits_append, Nat.ofDigits_cons,
        List.length_replicate, ofDigits_zeros]
      generalize Nat.ofDigits 2 (List.replicate p 1) = x at *
      have e : p + 1 + (p + 2) + 2 = p + p + 5 := by ring
      simp only [e, pow_add, ← ho] at hK ⊢
      push_cast at *
      nlinarith)
  refine ⟨this.1, ?_⟩
  convert this.2 using 1 <;> simp [List.count_replicate]

/-- Row 3, `d = q + 2`: from `{p + 2, p + q + 4}` to `1^(p+1) 00 1^q 01 0^p 1`. -/
theorem row_two {L n p q : ℕ} (h : Pair L n (p + 2) (p + q + 4)) :
    (digitList L (K L n)).reverse
      = List.replicate (p + 1) 1 ++ [0, 0] ++ List.replicate q 1 ++ [0, 1] ++ List.replicate p 0
        ++ [1] ∧
    Has L (K L n) (p + q + 3) (p + 3) := by
  have hs := h.add
  have hK := h.K_eq (by omega)
  have ho := ofDigits_ones (p + 1)
  have hq := ofDigits_ones q
  have := word_of_value (L := L) (x := K L n)
    (List.replicate (p + 1) 1 ++ [0, 0] ++ List.replicate q 1 ++ [0, 1] ++ List.replicate p 0
        ++ [1])
    (by simp; omega) (by simp; omega) (by
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Nat.ofDigits_append, Nat.ofDigits_cons,
        List.length_replicate, ofDigits_zeros]
      generalize Nat.ofDigits 2 (List.replicate (p + 1) 1) = x at *
      generalize Nat.ofDigits 2 (List.replicate q 1) = y at *
      have e : p + 1 + (p + q + 3) + 2 = (p + 1) + (p + q + 5) := by ring
      rw [e, pow_add 2 (p + 1) (p + q + 5), ← ho] at hK
      simp only [pow_add, ← hq] at hK ho ⊢
      push_cast at *
      nlinarith)
  refine ⟨this.1, ?_⟩
  convert this.2 using 1 <;> simp [List.count_replicate]
  omega

/-- Row 4, only one `0` or only one `1`: from `{1, q + 2}` to `00 1^q 0`. -/
theorem row_single {L n q : ℕ} (h : Pair L n 1 (q + 2)) :
    (digitList L (K L n)).reverse = [0, 0] ++ List.replicate q 1 ++ [0] ∧
    Has L (K L n) q 3 := by
  have hs := h.add
  have hK := h.K_eq (s := 0) (by omega)
  have ho := ofDigits_ones q
  have := word_of_value (L := L) (x := K L n) ([0, 0] ++ List.replicate q 1 ++ [0])
    (by simp; omega) (by simp; omega) (by
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil,
        List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      generalize Nat.ofDigits 2 (List.replicate q 1) = x at *
      have e : 0 + (q + 1) + 2 = q + 3 := by ring
      simp only [e, pow_add, ← ho] at hK ⊢
      push_cast at *
      nlinarith)
  refine ⟨this.1, ?_⟩
  have c1 : ([0, 0] ++ List.replicate q 1 ++ [0]).count 1 = q := by simp
  have c0 : ([0, 0] ++ List.replicate q 1 ++ [0]).count 0 = 3 := by simp [List.count_replicate]
  rw [c1, c0] at this
  exact this.2

/-! ### The iteration -/

/-- Every number with both digits has a state `{s, t}` with `1 ≤ s ≤ t`. -/
lemma exists_pair {L n : ℕ} (hn : n < 2 ^ L) (h0 : n ≠ 0) (h1 : n ≠ 2 ^ L - 1) :
    ∃ s t, 1 ≤ s ∧ s ≤ t ∧ Pair L n s t := by
  obtain ⟨k, z, h⟩ : ∃ k z, Has L n k z := ⟨_, _, hn, rfl, rfl⟩
  have hb := mem_bounds h (mem_rearrangements.2 ⟨_, List.Perm.refl _, ofDigits_digitList⟩)
  have hs := h.add
  have hk : k ≠ 0 := by
    rintro rfl
    have : 0 < 2 ^ z := by positivity
    rw [zero_add] at hb
    omega
  have hz : z ≠ 0 := by
    rintro rfl
    rw [add_zero] at hs
    rw [hs] at hb
    omega
  rcases le_total k z with hle | hle
  · exact ⟨k, z, by omega, hle, Or.inl h⟩
  · exact ⟨z, k, by omega, hle, Or.inr h⟩

/-- The fixed point for `2m` digits. -/
def fixedPoint (m : ℕ) : ℕ := 2 ^ (2 * m) - 3 * 2 ^ m + 1

/-- The first number of the loop for `2m + 1` digits. -/
def loopA (m : ℕ) : ℕ := 2 ^ (2 * m + 1) - 7 * 2 ^ m + 2 ^ (m - 2) + 1

/-- The second number of the loop for `2m + 1` digits. -/
def loopB (m : ℕ) : ℕ := 2 ^ (2 * m + 1) - 7 * 2 ^ m + 10 * 2 ^ (m - 2) + 1

lemma K_of_zero {m n : ℕ} (hm : 2 ≤ m) (h : Pair (2 * m) n m m) :
    K (2 * m) n = fixedPoint m ∧ Pair (2 * m) (K (2 * m) n) m m := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
  refine ⟨?_, Or.inl (row_zero h).2⟩
  have hK := h.K_eq (by omega)
  have e : 2 ^ (2 * (p + 2)) = 2 ^ (p + 1 + (p + 1) + 2) := by congr 1; ring
  have e2 : 2 ^ (p + 2) = 2 * 2 ^ (p + 1) := by ring
  have e3 : 2 ^ (p + 1 + (p + 1) + 2) = 4 * 2 ^ (p + 1) * 2 ^ (p + 1) := by ring
  have h2 : 2 ≤ 2 ^ (p + 1) := by have := Nat.one_le_two_pow (n := p); rw [pow_succ]; omega
  have h3 : 4 * 2 * 2 ^ (p + 1) ≤ 4 * 2 ^ (p + 1) * 2 ^ (p + 1) := by gcongr
  unfold fixedPoint
  omega

lemma K_of_one {m n : ℕ} (hm : 3 ≤ m) (h : Pair (2 * m + 1) n m (m + 1)) :
    K (2 * m + 1) n = loopB m ∧ Pair (2 * m + 1) (K (2 * m + 1) n) (m - 1) (m + 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
  refine ⟨?_, Or.inr (row_one (p := p + 1) h).2⟩
  have hK := h.K_eq (s := p + 2) (t := p + 3) (by omega)
  have e : 2 ^ (2 * (p + 3) + 1) = 128 * (2 ^ p * 2 ^ p) := by ring
  have e1 : 2 ^ (p + 2 + (p + 3) + 2) = 128 * (2 ^ p * 2 ^ p) := by ring
  have e2 : 2 ^ (p + 2) = 4 * 2 ^ p := by ring
  have e3 : 2 ^ (p + 3) = 8 * 2 ^ p := by ring
  have e4 : 2 ^ (p + 3 - 2) = 2 * 2 ^ p := by rw [show p + 3 - 2 = p + 1 by omega]; ring
  have h3 : 1 * 2 ^ p ≤ 2 ^ p * 2 ^ p := by gcongr; exact Nat.one_le_two_pow
  unfold loopB
  omega

lemma K_of_three {m n : ℕ} (hm : 3 ≤ m) (h : Pair (2 * m + 1) n (m - 1) (m + 2)) :
    K (2 * m + 1) n = loopA m ∧ Pair (2 * m + 1) (K (2 * m + 1) n) m (m + 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
  refine ⟨?_, Or.inr (row_two (p := p) (q := 1) h).2⟩
  have hK := h.K_eq (s := p + 1) (t := p + 4) (by omega)
  have e : 2 ^ (2 * (p + 3) + 1) = 128 * (2 ^ p * 2 ^ p) := by ring
  have e1 : 2 ^ (p + 1 + (p + 4) + 2) = 128 * (2 ^ p * 2 ^ p) := by ring
  have e2 : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have e5 : 2 ^ (p + 4) = 16 * 2 ^ p := by ring
  have e3 : 2 ^ (p + 3) = 8 * 2 ^ p := by ring
  have e4 : 2 ^ (p + 3 - 2) = 2 * 2 ^ p := by rw [show p + 3 - 2 = p + 1 by omega]; ring
  have h3 : 1 * 2 ^ p ≤ 2 ^ p * 2 ^ p := by gcongr; exact Nat.one_le_two_pow
  unfold loopA
  omega

/-- With `2m` digits and `{s, t} = {m - i, m + i}`, `i ≤ m - 2`: the fixed point is reached after
`i + 1` steps, and the sequence stays there. -/
lemma even_aux {m : ℕ} (hm : 2 ≤ m) (i : ℕ) : ∀ n, i + 2 ≤ m → Pair (2 * m) n (m - i) (m + i) →
    ∀ t, i + 1 ≤ t → (K (2 * m))^[t] n = fixedPoint m := by
  induction i with
  | zero =>
    intro n _ h t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    clear ht
    induction u generalizing n with
    | zero => exact (K_of_zero hm h).1
    | succ u ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (K_of_zero hm h).2
  | succ i ih =>
    intro n hi h t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    refine ih _ (by omega) (Or.inr ?_) u (by omega)
    obtain ⟨p, rfl⟩ : ∃ p, m = p + i + 3 := ⟨m - i - 3, by omega⟩
    have := (row_two (L := 2 * (p + i + 3)) (n := n) (p := p) (q := 2 * i) (by
      convert h using 1 <;> omega)).2
    convert this using 1 <;> omega

/-- With `2m + 1` digits and `{s, t} = {m - i, m + 1 + i}`, `i ≤ m - 2`: the loop is reached after
`max i 1` steps, and the sequence stays there. -/
lemma odd_aux {m : ℕ} (hm : 3 ≤ m) (i : ℕ) : ∀ n, i + 2 ≤ m →
    Pair (2 * m + 1) n (m - i) (m + 1 + i) → ∀ t, max i 1 ≤ t →
    (K (2 * m + 1))^[t] n = loopA m ∨ (K (2 * m + 1))^[t] n = loopB m := by
  have base : ∀ u n, (Pair (2 * m + 1) n m (m + 1) ∨ Pair (2 * m + 1) n (m - 1) (m + 2)) →
      (K (2 * m + 1))^[u + 1] n = loopA m ∨ (K (2 * m + 1))^[u + 1] n = loopB m := by
    intro u
    induction u with
    | zero =>
      rintro n (h | h)
      · exact Or.inr (K_of_one hm h).1
      · exact Or.inl (K_of_three hm h).1
    | succ u ih =>
      rintro n (h | h) <;> rw [Function.iterate_succ_apply]
      · exact ih _ (Or.inr (K_of_one hm h).2)
      · exact ih _ (Or.inl (K_of_three hm h).2)
  induction i with
  | zero =>
    intro n _ h t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact base u n (Or.inl h)
  | succ i ih =>
    intro n hi h t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact base u n (Or.inr h)
    rw [Function.iterate_succ_apply]
    refine ih _ (by omega) (Or.inr ?_) u (by omega)
    obtain ⟨p, rfl⟩ : ∃ p, m = p + i + 3 := ⟨m - i - 3, by omega⟩
    have := (row_two (L := 2 * (p + i + 3) + 1) (n := n) (p := p) (q := 2 * i + 1) (by
      convert h using 1 <;> omega)).2
    convert this using 1 <;> omega

/-! ### The theorems -/

/-- **Conjecture 8 (i)**, for every number below `2^(2m)` that has both digits when it is written
with `2m` digits: from step `m - 1` on, the sequence is at the fixed point. -/
theorem even_length {m n : ℕ} (hm : 3 ≤ m) (hn : n < 2 ^ (2 * m)) (h0 : n ≠ 0)
    (h1 : n ≠ 2 ^ (2 * m) - 1) :
    K (2 * m) (fixedPoint m) = fixedPoint m ∧
    ∀ t, m - 1 ≤ t → (K (2 * m))^[t] n = fixedPoint m := by
  have main : ∀ t, m - 1 ≤ t → (K (2 * m))^[t] n = fixedPoint m := by
    intro t ht
    obtain ⟨s, r, hs, hsr, h⟩ := exists_pair hn h0 h1
    have ha := h.add
    rcases Nat.lt_or_ge s 2 with h2 | h2
    · obtain rfl : s = 1 := by omega
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have := (row_single (L := 2 * m) (n := n) (q := 2 * m - 3) (by
        convert h using 1; omega)).2
      refine even_aux (by omega) (m - 3) _ (by omega) (Or.inr ?_) u (by omega)
      convert this using 1 <;> omega
    · refine even_aux (by omega) (m - s) _ (by omega) ?_ t (by omega)
      convert h using 1 <;> omega
  refine ⟨?_, main⟩
  have := main (m - 1 + 1) (by omega)
  rwa [Function.iterate_succ_apply', main (m - 1) le_rfl] at this

/-- **Conjecture 8 (ii)**, for every number below `2^(2m+1)` that has both digits when it is written
with `2m + 1` digits: the two numbers are different, `K` exchanges them, and from step `m - 1` on
the sequence is in this loop. -/
theorem odd_length {m n : ℕ} (hm : 3 ≤ m) (hn : n < 2 ^ (2 * m + 1)) (h0 : n ≠ 0)
    (h1 : n ≠ 2 ^ (2 * m + 1) - 1) :
    loopA m ≠ loopB m ∧ K (2 * m + 1) (loopA m) = loopB m ∧ K (2 * m + 1) (loopB m) = loopA m ∧
    ∀ t, m - 1 ≤ t →
      (K (2 * m + 1))^[t] n = loopA m ∨ (K (2 * m + 1))^[t] n = loopB m := by
  -- a number with `m` ones and `m + 1` zeros
  have hd : ∀ x ∈ List.replicate m 1 ++ List.replicate (m + 1) 0, x < 2 := by simp; omega
  have hP := (word_of_value (L := 2 * m + 1) _ hd (by simp; omega) rfl).2
  have c1 : (List.replicate m 1 ++ List.replicate (m + 1) 0).count 1 = m := by
    simp [List.count_replicate]
  have c0 : (List.replicate m 1 ++ List.replicate (m + 1) 0).count 0 = m + 1 := by
    simp [List.count_replicate]
  rw [c1, c0] at hP
  have s1 := K_of_one hm (Or.inl hP)
  have s2 := K_of_three hm s1.2
  have s3 := K_of_one hm s2.2
  rw [s1.1] at s2 s3
  rw [s2.1] at s3
  refine ⟨?_, s3.1, s2.1, ?_⟩
  · have : 0 < 2 ^ (m - 2) := by positivity
    unfold loopA loopB
    omega
  intro t ht
  obtain ⟨s, r, hs, hsr, h⟩ := exists_pair hn h0 h1
  have ha := h.add
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · obtain rfl : s = 1 := by omega
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have := (row_single (L := 2 * m + 1) (n := n) (q := 2 * m - 2) (by
      convert h using 1; omega)).2
    refine odd_aux hm (m - 3) _ (by omega) (Or.inr ?_) u (by omega)
    convert this using 1 <;> omega
  · refine odd_aux hm (m - s) _ (by omega) ?_ t (by omega)
    convert h using 1 <;> omega

/-- **Conjecture 8** as in the paper: `n` has exactly `2m` or `2m + 1` binary digits, not all `1`. -/
theorem conjecture8 {m n : ℕ} (hm : 3 ≤ m) :
    ((Nat.digits 2 n).length = 2 * m → n ≠ 2 ^ (2 * m) - 1 →
      K (2 * m) (fixedPoint m) = fixedPoint m ∧
      ∀ t, m - 1 ≤ t → (K (2 * m))^[t] n = fixedPoint m) ∧
    ((Nat.digits 2 n).length = 2 * m + 1 → n ≠ 2 ^ (2 * m + 1) - 1 →
      loopA m ≠ loopB m ∧ K (2 * m + 1) (loopA m) = loopB m ∧
      K (2 * m + 1) (loopB m) = loopA m ∧
      ∀ t, m - 1 ≤ t →
        (K (2 * m + 1))^[t] n = loopA m ∨ (K (2 * m + 1))^[t] n = loopB m) := by
  constructor <;> intro hl h1
  all_goals
    have hn := (Nat.digits_length_le_iff (by norm_num) n).1 hl.le
    have h0 : n ≠ 0 := by rintro rfl; simp at hl; try omega
  · exact even_length hm hn h0 h1
  · exact odd_length hm hn h0 h1

/-- The exception: the number `11...1` has only one rearrangement, so `α₂` does not exist. -/
theorem rearrangements_all_ones (L : ℕ) : rearrangements L (2 ^ L - 1) = {2 ^ L - 1} := by
  have ho := ofDigits_ones L
  have h := (word_of_value (L := L) (x := 2 ^ L - 1) (List.replicate L 1) (by simp) (by simp)
    (by rw [List.reverse_replicate]; omega)).2
  rw [List.count_replicate_self, show (List.replicate L 1).count 0 = 0 by
    simp [List.count_replicate]] at h
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have := mem_bounds h hx
    rw [pow_zero, add_zero] at this
    omega
  · rintro rfl
    exact mem_rearrangements.2 ⟨_, List.Perm.refl _, ofDigits_digitList⟩

/-- All other numbers (except `0`) have at least two rearrangements, so `α₂` and `β₂` exist, and
the difference `α₂ - β₂` is not negative if there are at least three digits. -/
theorem two_le_card {L n : ℕ} (hn : n < 2 ^ L) (h0 : n ≠ 0) (h1 : n ≠ 2 ^ L - 1) :
    2 ≤ (rearrangements L n).card ∧ (3 ≤ L → beta2 L n ≤ alpha2 L n) := by
  obtain ⟨s, t, hs, hst, hp⟩ := exists_pair hn h0 h1
  obtain ⟨k, z, h⟩ : ∃ k z, Has L n (k + 1) (z + 1) := by
    rcases hp with h | h
    · exact ⟨s - 1, t - 1, by convert h using 1 <;> omega⟩
    · exact ⟨t - 1, s - 1, by convert h using 1 <;> omega⟩
  refine ⟨?_, fun hL => (K_eq h hL).1⟩
  by_contra hc
  have ha := beta2_eq h
  have hl : ((rearrangements L n).sort (· ≤ ·)).length ≤ 1 := by
    rw [Finset.length_sort]; omega
  have hb : beta2 L n = 0 := List.getD_eq_default _ _ hl
  have : 0 < 2 ^ k := by positivity
  omega

end BinaryKaprekar

-- The definitions, computed for 6 digits: 32 → 14 → 41 → 41.
#eval [32, 14, 41].map fun n => (BinaryKaprekar.alpha2 6 n, BinaryKaprekar.beta2 6 n, BinaryKaprekar.K 6 n)

#print axioms BinaryKaprekar.row_zero
#print axioms BinaryKaprekar.row_one
#print axioms BinaryKaprekar.row_two
#print axioms BinaryKaprekar.row_single
#print axioms BinaryKaprekar.even_length
#print axioms BinaryKaprekar.odd_length
#print axioms BinaryKaprekar.conjecture8
#print axioms BinaryKaprekar.rearrangements_all_ones
#print axioms BinaryKaprekar.two_le_card
