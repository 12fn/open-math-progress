import OMAStatements.S_oeis_a262954



namespace OMA.R_oeis_a262954_R2

open OMA.S_oeis_a262954
open Finset
open scoped Classical

/- The tag r specifies the allowed prime classes 1 and r modulo 8.
Only odd exponents matter, since square factors scale both variables of a norm.
The exclusions on n-x⁴ keep the triangular term strictly positive. -/

/-- Lower bound after sieving out the obstructing primes up to R^(1/6). -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n →
    let R : ℕ → ℕ := fun x => 8*(n-x^4)+1
    let E : ℕ × ℕ → Finset ℕ := fun t => (R t.2).primeFactors.filter fun p =>
      (R t.2).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ t.1
    let S : Finset (ℕ × ℕ) := (({3,5} : Finset ℕ) ×ˢ range n).filter fun t : ℕ × ℕ =>
      t.2^4 < n ∧ (∀ z : ℕ, n-t.2^4 ≠ z^2) ∧ (∀ z : ℕ, n-t.2^4 ≠ 8*z^2) ∧
      ∀ p ∈ E t, R t.2 < p^6
    13 ≤ S.card

/-- First moment bound for the remaining prime divisors on the sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000 < n →
    let R : ℕ → ℕ := fun x => 8*(n-x^4)+1
    let E : ℕ × ℕ → Finset ℕ := fun t => (R t.2).primeFactors.filter fun p =>
      (R t.2).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ t.1
    let S : Finset (ℕ × ℕ) := (({3,5} : Finset ℕ) ×ˢ range n).filter fun t : ℕ × ℕ =>
      t.2^4 < n ∧ (∀ z : ℕ, n-t.2^4 ≠ z^2) ∧ (∀ z : ℕ, n-t.2^4 ≠ 8*z^2) ∧
      ∀ p ∈ E t, R t.2 < p^6
    3 * (∑ t ∈ S, (E t).card) ≤ 5 * S.card

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈
        ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/- The two bitsets track at least one and at least two distinct pairs.
The union in the innermost bitset counts a value of the square term only once. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 2000000) :
      ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈
        ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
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

  have goal_of_second {n : ℕ} (h : xMask.2.testBit n = true) :
      ((0 < n → 0 < a n) ∧ (a n = 1 → n ∈
        ({1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334} : Finset ℕ))) := by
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

/- Norm representations for the classes {1,3} and {1,5} modulo 8. -/

theorem prime_sqrt_lt {p : ℕ} (hp : p.Prime) : p.sqrt ^ 2 < p := by
  have h := hp.two_le
  have hs : p.sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  rw [sq]
  refine (Nat.sqrt_le p).lt_of_ne fun he => ?_
  have hd : p ∣ p.sqrt := or_self_iff.mp (hp.dvd_mul.mp (dvd_of_eq he.symm))
  exact hs.not_ge (Nat.le_of_dvd (by nlinarith) hd)

theorem small_multiple {p : ℕ} (hp : p.Prime) (hr : IsSquare (-2 : ZMod p)) :
    ∃ u v : ℕ, 0 < u^2 + 2*v^2 ∧ u^2 + 2*v^2 < 3*p ∧ p ∣ u^2 + 2*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun t => t.1.val + r * t.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using Nat.lt_succ_sqrt p)
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ p.sqrt := by unfold x; omega
  have hy : y.natAbs ≤ p.sqrt := by unfold y; omega
  refine ⟨x.natAbs,y.natAbs,?_,?_,?_⟩
  · by_cases h : x.natAbs = 0
    · have k : y.natAbs ≠ 0 := by
        intro k
        apply hn
        unfold x at h
        unfold y at k
        have hac : a = c := Fin.ext (by omega)
        have hbd : b = d := Fin.ext (by omega)
        rw [hac,hbd]
      positivity
    · positivity
  · have ha := Nat.pow_le_pow_left hx 2
    have hb := Nat.pow_le_pow_left hy 2
    have hc := prime_sqrt_lt hp
    omega
  · have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
      dsimp [x,y]
      push_cast
      dsimp [f] at he
      linear_combination he
    apply Int.natCast_dvd_natCast.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs,
      sq_abs, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hxy]
    linear_combination -(y : ZMod p)^2 * hr

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%8 = 1 ∨ p%8 = 3) : (∃ u v : ℕ, p = u^2 + 2*v^2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hpos,hlt,k,hk⟩ := small_multiple hp
    ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr h)
  have hk' : k = 1 ∨ k = 2 := by
    have hk₁ : k ≠ 0 := by intro e; rw [e, mul_zero] at hk; omega
    have hk₂ : k < 3 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      nlinarith
    omega
  rcases hk' with rfl | rfl
  · exact ⟨u,v,by omega⟩
  · have hu : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ u^2 by omega)
    obtain ⟨w,rfl⟩ := hu
    exact ⟨v,w,by nlinarith⟩

theorem norm_mul {m n : ℕ} (hm : (∃ u v : ℕ, m = u^2 + 2*v^2))
    (hn : (∃ u v : ℕ, n = u^2 + 2*v^2)) : (∃ u v : ℕ, (m*n) = u^2 + 2*v^2) := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  refine ⟨((a : ℤ)*c - 2*b*d).natAbs, a*d+b*c, ?_⟩
  zify
  simp only [sq_abs]
  ring

theorem allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
    (hm : ∀ m n, R m → R n → R (m*n))
    (hp : ∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = r) → R p)
    {b : ℕ} (hb : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r)) : R b := by
  induction b using induction_on_primes with
  | zero => exact h₀
  | one => exact h₁
  | prime_mul p n h ih =>
    exact hm p n (hp p h (hb p h (dvd_mul_right p n)))
      (ih (fun q hq hd => hb q hq (dvd_mul_of_dvd_right hd p)))

theorem allowed_norm {b : ℕ} (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3)) : (∃ u v : ℕ, b = u^2 + 2*v^2) :=
  allowed_induction (R := fun b => ∃ u v : ℕ, b = u^2 + 2*v^2) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => norm_mul)
    (fun _ => prime_norm) h

theorem normOne_mul {m n : ℕ} (hm : (∃ u v : ℕ, m = u^2 + v^2))
    (hn : (∃ u v : ℕ, n = u^2 + v^2)) : (∃ u v : ℕ, (m*n) = u^2 + v^2) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact Nat.sq_add_sq_mul ha hc

theorem allowed_one {b : ℕ} (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)) : (∃ u v : ℕ, b = u^2 + v^2) := by
  refine allowed_induction (R := fun b => ∃ u v : ℕ, b = u^2 + v^2) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => normOne_mul) ?_ h
  intro p hp hp'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  exact ⟨u,v,e.symm⟩

theorem square_cases (a : ℕ) :
    (a^2%8 = 0 ∧ a%4 = 0) ∨ (a^2%8 = 1 ∧ a%2 = 1) ∨ (a^2%8 = 4 ∧ a%4 = 2) := by
  rw [Nat.pow_mod]
  have : a%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : a%8 <;> norm_num <;> omega

theorem five_form {m : ℕ} (h : (∃ u v : ℕ, m = u^2 + v^2)) (hm : m%8 = 5) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ m = a^2 + (2*b)^2 := by
  obtain ⟨a,b,rfl⟩ := h
  have ha := square_cases a
  have hb := square_cases b
  by_cases e : a%2 = 1
  · exact ⟨a,b/2,Nat.odd_iff.mpr e,Nat.odd_iff.mpr (by omega), by rw [show 2*(b/2)=b by omega]⟩
  · exact ⟨b,a/2,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
      by rw [show 2*(a/2)=a by omega, add_comm]⟩

theorem five_product {p q : ℕ} (hp : (∃ u v : ℕ, p = u^2 + v^2)) (hq : (∃ u v : ℕ, q = u^2 + v^2))
    (hp' : p%8 = 5) (hq' : q%8 = 5) : ∃ u z : ℕ, p*q = u^2 + 64*z^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := five_form hp hp'
  obtain ⟨c,d,hc,hd,rfl⟩ := five_form hq hq'
  have h₁ := Nat.odd_iff.mp (ha.mul hd)
  have h₂ := Nat.odd_iff.mp (hb.mul hc)
  by_cases h : 4 ∣ a*d+b*c
  · obtain ⟨z,hz⟩ := h
    refine ⟨((a : ℤ)*c-4*b*d).natAbs,z,?_⟩
    zify at hz ⊢
    rw [sq_abs]
    linear_combination 4*(a*d+b*c+4*z) * hz
  · have h' : (4 : ℤ) ∣ (a : ℤ)*d - (b : ℤ)*c := by
      have h₃ : (a : ℤ)*d = ((a*d : ℕ) : ℤ) := by norm_cast
      have h₄ : (b : ℤ)*c = ((b*c : ℕ) : ℤ) := by norm_cast
      rw [h₃,h₄]
      omega
    obtain ⟨z,hz⟩ := h'
    refine ⟨a*c+4*b*d,z.natAbs,?_⟩
    zify
    rw [sq_abs]
    linear_combination 4*(a*d-b*c+4*z) * hz

theorem norm_of_good {N : ℕ} (hn : N%8 = 1)
    (h : (∃ k b : ℕ, N = k^2*b ∧
      ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨
       (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)))) :
    (∃ u v : ℕ, N = u^2 + 2*v^2) ∨ ∃ u z : ℕ, N = u^2 + 64*z^2 := by
  obtain ⟨k,b,hk,hb⟩ := h
  by_cases h3 : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3)
  · rw [hk]
    exact .inl (norm_mul ⟨k,0,by simp⟩ (allowed_norm h3))
  have h5 := hb.resolve_left h3
  push Not at h3
  obtain ⟨p,hp,hd,hp1,_⟩ := h3
  have hp5 := (h5 p hp hd).resolve_left hp1
  obtain ⟨c,rfl⟩ := hd
  have hq : N = p*(k^2*c) := by rw [hk]; ring
  have hq5 : (k^2*c)%8 = 5 := by
    rw [hq, Nat.mul_mod, hp5] at hn
    omega
  have hnp : (∃ u v : ℕ, p = u^2 + v^2) := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
    exact ⟨a,b,e.symm⟩
  have hnc : (∃ u v : ℕ, c = u^2 + v^2) := allowed_one fun r hr he => h5 r hr (dvd_mul_of_dvd_right he p)
  rw [hq]
  exact .inr (five_product hnp (normOne_mul ⟨k,0,by simp⟩ hnc) hp5 hq5)

theorem normalized {m : ℕ}
    (h : (∃ k b : ℕ, (8*m+1) = k^2*b ∧
      ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨
       (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5)))) :
    ∃ u z : ℕ, Odd u ∧ (8*m+1 = u^2 + 8*z^2 ∨ 8*m+1 = u^2 + 64*z^2) := by
  rcases norm_of_good (by omega) h with ⟨u,v,e⟩ | ⟨u,v,e⟩
  · have hu := square_cases u
    have hv := square_cases v
    refine ⟨u,v/2,Nat.odd_iff.mpr (by omega),.inl ?_⟩
    nlinarith [show 2*(v/2) = v by omega]
  · have hu := square_cases u
    exact ⟨u,v,Nat.odd_iff.mpr (by omega),.inr e⟩

theorem usable_pair {n x : ℕ}
    (h : x^4 < n ∧ (∃ k b : ℕ, (8*(n-x^4)+1) = k^2*b ∧
      ((∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 3) ∨
       (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = 5))) ∧
      (∀ z : ℕ, n-x^4 ≠ z^2) ∧ (∀ z : ℕ, n-x^4 ≠ 8*z^2)) : ∃ y, P n x y := by
  obtain ⟨hx,hg,h₁,h₂⟩ := h
  obtain ⟨u,z,⟨y,rfl⟩,hz⟩ := normalized hg
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have h' : n-x^4 = y*(y+1)/2 + z^2 ∨ n-x^4 = y*(y+1)/2 + 8*z^2 := by
    rcases hz with hz | hz
    · left
      nlinarith
    · right
      nlinarith
  refine ⟨y,?_,z,by omega⟩
  by_contra! h0
  have : y = 0 := by omega
  subst y
  simp only [zero_mul, Nat.zero_div, zero_add] at h'
  exact h'.elim (h₁ z) (h₂ z)

theorem allowed_residue {b r : ℕ} (hr : r = 3 ∨ r = 5) (h : (∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r))
    (hb : b ≠ 0) : b%8 = 1 ∨ b%8 = r := by
  refine allowed_induction (R := fun m => m ≠ 0 → m%8 = 1 ∨ m%8 = r)
    (fun hn => (hn rfl).elim) (fun _ => .inl rfl) ?_ (fun _ _ h _ => h) h hb
  intro m n hm hn hmn
  rw [Nat.mul_mod]
  specialize hm (left_ne_zero_of_mul hmn)
  specialize hn (right_ne_zero_of_mul hmn)
  rcases hr with rfl | rfl <;> rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    rw [hm,hn] <;> decide

theorem squarefree_residue {k b m : ℕ} (he : k^2*b = 8*m+1) :
    0 < k ∧ b%8 = 1 := by
  have hk : ¬ 2 ∣ k := by
    intro h
    have h' := dvd_mul_of_dvd_left (dvd_pow h (show 2 ≠ 0 by decide)) b
    rw [he] at h'
    omega
  have h₁ : k^2%8 = 1 := by have := square_cases k; omega
  have h₂ : (k^2*b)%8 = 1 := by omega
  rw [Nat.mul_mod, h₁, one_mul] at h₂
  omega


/-- A single exceptional prime in the squarefree part is impossible.
The cofactor would have to be in the same residue class as that prime. -/
theorem few_primes {m r k b : ℕ} (hr : r = 3 ∨ r = 5)
    (he : k^2*b = 8*m+1) (hb : Squarefree b)
    (hf : ((8*m+1).primeFactors.filter fun p =>
      (8*m+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r).card < 2) :
    ∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r := by
  let E := (8*m+1).primeFactors.filter fun p =>
    (8*m+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r
  obtain ⟨hk,h8⟩ := squarefree_residue he
  have inc (p : ℕ) (hp : p.Prime) (hd : p ∣ b) (h1 : p%8 ≠ 1) (h2 : p%8 ≠ r) : p ∈ E := by
    have hd' : p ∣ 8*m+1 := he ▸ dvd_mul_of_dvd_right hd (k^2)
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩,?_,h1,h2⟩
    rw [← he, Nat.factorization_mul (by positivity) hb.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_one_of_squarefree hb hp hd]
    omega
  intro p hp hd
  by_contra! hp'
  have hpE := inc p hp hd hp'.1 hp'.2
  obtain ⟨d,hd⟩ := hd
  have hpd : p.Coprime d := (Nat.squarefree_mul_iff.mp (hd ▸ hb : Squarefree (p*d))).1
  have ha : ∀ q : ℕ, q.Prime → q ∣ d → q%8 = 1 ∨ q%8 = r := by
    intro q hq hqd
    by_contra! hq'
    have hqb : q ∣ b := by rw [hd]; exact dvd_mul_of_dvd_right hqd p
    have hqE := inc q hq hqb hq'.1 hq'.2
    have hne := (Nat.coprime_primes hp hq).mp (hpd.of_dvd_right hqd)
    have hlt : 1 < E.card := Finset.one_lt_card.mpr ⟨p,hpE,q,hqE,hne⟩
    exact (Nat.not_lt_of_ge hlt) hf
  rw [hd, Nat.mul_mod] at h8
  have hd8 := allowed_residue hr ha (by intro h; simp [h] at h8)
  rcases hr with rfl | rfl <;> rcases hd8 with h | h <;> rw [h] at h8 <;> omega

theorem sifted_pair {n x r : ℕ} (hr : r = 3 ∨ r = 5) (hx : x^4 < n)
    (h₁ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₂ : ∀ z : ℕ, n-x^4 ≠ 8*z^2)
    (hf : ((8*(n-x^4)+1).primeFactors.filter fun p =>
      (8*(n-x^4)+1).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ r).card < 2) :
    ∃ y, P n x y := by
  obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < 8*(n-x^4)+1)
  have hp := few_primes hr he hb hf
  refine usable_pair ⟨hx,⟨k,b,he.symm,?_⟩,h₁,h₂⟩
  rcases hr with rfl | rfl
  · exact .inl hp
  · exact .inr hp

/-- At most two tags have a given second coordinate. The first moment
leaves more than two tags with fewer than two exceptional primes. -/
theorem distinct_indices (S : Finset (ℕ × ℕ)) (E : ℕ × ℕ → Finset ℕ)
    (htags : ∀ t ∈ S, t.1 ∈ ({3,5} : Finset ℕ))
    (hsize : 13 ≤ S.card) (hsum : 3 * (∑ t ∈ S, (E t).card) ≤ 5 * S.card) :
    ∃ t ∈ S, ∃ u ∈ S, (E t).card < 2 ∧ (E u).card < 2 ∧ t.2 ≠ u.2 := by
  let T := S.filter fun t => (E t).card < 2
  let B := S.filter fun t => ¬ (E t).card < 2
  have hsplit : T.card + B.card = S.card :=
    S.card_filter_add_card_filter_not fun t => (E t).card < 2
  have hb : B.card * 2 ≤ ∑ t ∈ S, (E t).card := by
    calc
      _ = ∑ _t ∈ B, (2 : ℕ) := by simp
      _ ≤ ∑ t ∈ B, (E t).card := sum_le_sum fun t ht => le_of_not_gt (mem_filter.mp ht).2
      _ ≤ ∑ t ∈ S, (E t).card := sum_le_sum_of_subset (filter_subset _ _)
  have ht : 2 < T.card := by omega
  obtain ⟨t,htT⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨htS,het⟩ := mem_filter.mp htT
  by_contra h
  have hsub : T ⊆ ({3,5} : Finset ℕ) ×ˢ ({t.2} : Finset ℕ) := by
    intro u hu
    obtain ⟨huS,heu⟩ := mem_filter.mp hu
    refine mem_product.mpr ⟨htags u huS,mem_singleton.mpr ?_⟩
    exact (Classical.byContradiction fun hne => h ⟨t,htS,u,huS,het,heu,Ne.symm hne⟩)
  have hsmall := card_le_card hsub
  simp at hsmall
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262954.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 2000000 with h | h
  · exact small hn h
  specialize h₁ n h
  specialize h₂ n h
  let R : ℕ → ℕ := fun x => 8*(n-x^4)+1
  let E : ℕ × ℕ → Finset ℕ := fun t => (R t.2).primeFactors.filter fun p =>
    (R t.2).factorization p % 2 = 1 ∧ p%8 ≠ 1 ∧ p%8 ≠ t.1
  let S : Finset (ℕ × ℕ) := (({3,5} : Finset ℕ) ×ˢ range n).filter fun t : ℕ × ℕ =>
    t.2^4 < n ∧ (∀ z : ℕ, n-t.2^4 ≠ z^2) ∧ (∀ z : ℕ, n-t.2^4 ≠ 8*z^2) ∧
    ∀ p ∈ E t, R t.2 < p^6
  have tags (t : ℕ × ℕ) (ht : t ∈ S) : t.1 ∈ ({3,5} : Finset ℕ) :=
    (mem_product.mp (mem_filter.mp ht).1).1
  have pair (t : ℕ × ℕ) (ht : t ∈ S) (he : (E t).card < 2) : ∃ y, P n t.2 y := by
    obtain ⟨hx,hz,hw,_⟩ := (mem_filter.mp ht).2
    exact sifted_pair (x := t.2) (r := t.1) (by simpa using tags t ht) hx hz hw he
  obtain ⟨t,ht,u,hu,het,heu,hne⟩ := distinct_indices S E tags h₁ h₂
  obtain ⟨y,hy⟩ := pair t ht het
  obtain ⟨v,hv⟩ := pair u hu heu
  exact ofTwo hy hv (.inl hne)

end OMA.R_oeis_a262954_R2
