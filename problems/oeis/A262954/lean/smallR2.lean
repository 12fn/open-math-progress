import Mathlib
namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace OMA.R_oeis_a262954_R2
theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/- The two bitsets track at least one and at least two distinct pairs.
The union in the innermost bitset counts a value of the square term only once. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 2000000) : ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
  let sqMask : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun z a => a ||| (2 ^ (z^2) ||| 2 ^ (8*z^2)))
  let extend (A B : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
    (A.1 ||| (B.1 <<< i), A.2 ||| (B.2 <<< i) ||| (A.1 &&& (B.1 <<< i)))
  let accumulate (f : ℕ → ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i A => extend A B (f i))
  let tMask := accumulate (fun i => (i+1)*(i+2)/2) (sqMask 1415,0) 2000
  let xMask := accumulate (fun i => i^4) tMask 38
  let singles : ℕ := 2^1 ||| 2^9 ||| 2^13 ||| 2^89 ||| 2^449 ||| 2^524 ||| 2^1049 |||
    2^2164 ||| 2^14969 ||| 2^51334
  have covered :
      ((xMask.2 ||| (xMask.1 &&& singles) ||| 2^0) &&& (2^2000001 - 1)) = 2^2000001 - 1 := by
    decide +kernel
  have sqSucc (k : ℕ) : sqMask (k+1) = sqMask k ||| (2 ^ (k^2) ||| 2 ^ (8*k^2)) := rfl
  have accSucc (f : ℕ → ℕ) (B : ℕ × ℕ) (i : ℕ) :
      accumulate f B (i+1) = extend (accumulate f B i) B (f i) := rfl
  let Hit (f : ℕ → ℕ) (A n i : ℕ) := f i ≤ n ∧ A.testBit (n - f i) = true
  have sqMask_sound (k n : ℕ) (h : (sqMask k).testBit n = true) :
      ∃ z : ℕ, z^2 = n ∨ 8*z^2 = n := by
    induction k with
    | zero => change (0:ℕ).testBit n = true at h; simp at h
    | succ k ih =>
      simp only [sqSucc, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      exact h.elim ih (fun hz => ⟨k,hz⟩)

  have first_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
      (h : (accumulate f B k).1.testBit n = true) : ∃ i < k, Hit f B.1 n i := by
    induction k with
    | zero => change (0:ℕ).testBit n = true at h; simp at h
    | succ k ih =>
      simp only [accSucc, extend, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i,hi,hh⟩ := ih h
        exact ⟨i, by omega, hh⟩
      · exact ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩

  have second_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
      (h : (accumulate f B k).2.testBit n = true) :
      (∃ i < k, Hit f B.2 n i) ∨
        ∃ i j, i < j ∧ j < k ∧ Hit f B.1 n i ∧ Hit f B.1 n j := by
    induction k with
    | zero => change (0:ℕ).testBit n = true at h; simp at h
    | succ k ih =>
      simp only [accSucc, extend, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_and, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨h₁,h₂⟩
      · rcases ih h with ⟨i,hi,hh⟩ | ⟨i,j,hij,hj,hi',hj'⟩
        · exact .inl ⟨i, by omega, hh⟩
        · exact .inr ⟨i,j,hij,by omega,hi',hj'⟩
      · exact .inl ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩
      · obtain ⟨i,hi,hh⟩ := first_hit _ _ _ _ h₁
        exact .inr ⟨i,k,hi,by omega,hh,by simpa [Hit, Nat.testBit_shiftLeft] using h₂⟩

  have pair_of_hit {n x i : ℕ} (hx : x^4 ≤ n)
      (h : Hit (fun j => (j+1)*(j+2)/2) (sqMask 1415) (n-x^4) i) : P n x (i+1) := by
    obtain ⟨hi,hz⟩ := h
    obtain ⟨z,hz⟩ := sqMask_sound 1415 (n-x^4-i.succ*(i+2)/2) hz
    refine ⟨by omega,z,?_⟩
    dsimp at hi hz
    rw [show i+1+1 = i+2 by omega]
    omega

  have pair_of_first {n x : ℕ} (h : Hit (fun j => j^4) tMask.1 n x) : ∃ y, P n x y := by
    obtain ⟨hx,ht⟩ := h
    obtain ⟨i,_,hi⟩ := first_hit (fun i => (i+1)*(i+2)/2) (sqMask 1415,0) 2000 (n-x^4) ht
    exact ⟨i+1, pair_of_hit hx hi⟩

  have goal_of_second {n : ℕ} (h : xMask.2.testBit n = true) : ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
    rcases second_hit (fun i => i^4) tMask 38 n h with ⟨x,_,hx,ht⟩ | ⟨x,u,hxu,_,hx,hu⟩
    · rcases second_hit (fun i => (i+1)*(i+2)/2) (sqMask 1415,0) 2000 (n-x^4) ht with ⟨i,_,_,hi⟩ | ⟨i,j,hij,_,hi,hj⟩
      · change (0:ℕ).testBit _ = true at hi; simp at hi
      · exact ofTwo (pair_of_hit hx hi) (pair_of_hit hx hj) (.inr (by omega))
    · obtain ⟨y,hy⟩ := pair_of_first hx
      obtain ⟨v,hv⟩ := pair_of_first hu
      exact ofTwo hy hv (.inl hxu.ne)

  have hc := congrArg (fun m : ℕ => m.testBit n) covered
  have hn' : n < 2000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    hn', decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h2 | ⟨h1,he⟩) | h0
  · exact goal_of_second h2
  · obtain ⟨x,_,hx⟩ := first_hit (fun i => i^4) tMask 38 n h1
    obtain ⟨y,hy⟩ := pair_of_first hx
    refine ⟨fun _ => (Set.ncard_pos (finitePairs n)).mpr ⟨(x,y),hy⟩, fun _ => ?_⟩
    simp only [singles, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at he
    simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm, or_assoc] using he
  · omega

end OMA.R_oeis_a262954_R2
