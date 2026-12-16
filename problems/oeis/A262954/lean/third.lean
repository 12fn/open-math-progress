import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

def sqMask : ℕ → ℕ
  | 0 => 0
  | z+1 => sqMask z ||| (2 ^ (z^2) ||| 2 ^ (8*z^2))

def extend (A B : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (A.1 ||| (B.1 <<< i), A.2 ||| (B.2 <<< i) ||| (A.1 &&& (B.1 <<< i)))

def accumulate (f : ℕ → ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => extend (accumulate f B i) B (f i)

def tMask := accumulate (fun i => (i+1)*(i+2)/2) (sqMask 1001,0) 1414
def xMask := accumulate (fun i => i^4) tMask 32
def singles : ℕ := 2^1 ||| 2^9 ||| 2^13 ||| 2^89 ||| 2^449 ||| 2^524 ||| 2^1049 |||
  2^2164 ||| 2^14969 ||| 2^51334

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem covered :
    ((xMask.2 ||| (xMask.1 &&& singles) ||| 2^0) &&& (2^1000001 - 1)) = 2^1000001 - 1 := by
  decide +kernel

theorem sqMask_sound (k n : ℕ) (h : (sqMask k).testBit n = true) :
    ∃ z : ℕ, z^2 = n ∨ 8*z^2 = n := by
  induction k with
  | zero => simp [sqMask] at h
  | succ k ih =>
    simp only [sqMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun hz => ⟨k,hz⟩)

def Hit (f : ℕ → ℕ) (A n i : ℕ) := f i ≤ n ∧ A.testBit (n - f i) = true

theorem first_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).1.testBit n = true) : ∃ i < k, Hit f B.1 n i := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    rw [accumulate, extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩

theorem second_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).2.testBit n = true) :
    (∃ i < k, Hit f B.2 n i) ∨
      ∃ i j, i < j ∧ j < k ∧ Hit f B.1 n i ∧ Hit f B.1 n j := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    simp only [accumulate, extend, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h₁,h₂⟩
    · rcases ih h with ⟨i,hi,hh⟩ | ⟨i,j,hij,hj,hi',hj'⟩
      · exact .inl ⟨i, by omega, hh⟩
      · exact .inr ⟨i,j,hij,by omega,hi',hj'⟩
    · exact .inl ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩
    · obtain ⟨i,hi,hh⟩ := first_hit _ _ _ _ h₁
      exact .inr ⟨i,k,hi,by omega,hh,by simpa [Hit, Nat.testBit_shiftLeft] using h₂⟩

theorem pair_of_hit {n x i : ℕ} (hx : x^4 ≤ n)
    (h : Hit (fun j => (j+1)*(j+2)/2) (sqMask 1001) (n-x^4) i) : P n x (i+1) := by
  obtain ⟨hi,hz⟩ := h
  obtain ⟨z,hz⟩ := sqMask_sound _ _ hz
  refine ⟨by omega,z,?_⟩
  dsimp at hi hz
  rw [show i+1+1 = i+2 by omega]
  omega

theorem pair_of_first {n x : ℕ} (h : Hit (fun j => j^4) tMask.1 n x) : ∃ y, P n x y := by
  obtain ⟨hx,ht⟩ := h
  obtain ⟨i,_,hi⟩ := first_hit _ _ _ _ ht
  exact ⟨i+1, pair_of_hit hx hi⟩

theorem goal_of_second {n : ℕ} (h : xMask.2.testBit n = true) : GoalAt n := by
  rcases second_hit _ _ _ _ h with ⟨x,_,hx,ht⟩ | ⟨x,u,hxu,_,hx,hu⟩
  · rcases second_hit _ _ _ _ ht with ⟨i,_,_,hi⟩ | ⟨i,j,hij,_,hi,hj⟩
    · simp at hi
    · exact ofTwo (pair_of_hit hx hi) (pair_of_hit hx hj) (.inr (by omega))
  · obtain ⟨y,hy⟩ := pair_of_first hx
    obtain ⟨v,hv⟩ := pair_of_first hu
    exact ofTwo hy hv (.inl hxu.ne)

theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 1000000) : GoalAt n := by
  have hc := congrArg (fun m : ℕ => m.testBit n) covered
  have hn' : n < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    hn', decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h2 | ⟨h1,he⟩) | h0
  · exact goal_of_second h2
  · obtain ⟨x,_,hx⟩ := first_hit _ _ _ _ h1
    obtain ⟨y,hy⟩ := pair_of_first hx
    refine ⟨fun _ => (Set.ncard_pos (finitePairs n)).mpr ⟨(x,y),hy⟩, fun _ => ?_⟩
    simp only [singles, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at he
    simpa only [exceptions, Finset.mem_insert, Finset.mem_singleton, eq_comm, or_assoc] using he
  · omega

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

def NormTwo (n : ℕ) := ∃ u v : ℕ, n = u^2 + 2*v^2

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%8 = 1 ∨ p%8 = 3) : NormTwo p := by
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

theorem norm_mul {m n : ℕ} (hm : NormTwo m) (hn : NormTwo n) : NormTwo (m*n) := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  refine ⟨((a : ℤ)*c - 2*b*d).natAbs, a*d+b*c, ?_⟩
  zify
  simp only [sq_abs]
  ring

def Allowed (b r : ℕ) := ∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r

theorem allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
    (hm : ∀ m n, R m → R n → R (m*n))
    (hp : ∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = r) → R p)
    {b : ℕ} (hb : Allowed b r) : R b := by
  induction b using induction_on_primes with
  | zero => exact h₀
  | one => exact h₁
  | prime_mul p n h ih =>
    exact hm p n (hp p h (hb p h (dvd_mul_right p n)))
      (ih (fun q hq hd => hb q hq (dvd_mul_of_dvd_right hd p)))

theorem allowed_norm {b : ℕ} (h : Allowed b 3) : NormTwo b :=
  allowed_induction ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => norm_mul)
    (fun _ => prime_norm) h

def NormOne (n : ℕ) := ∃ u v : ℕ, n = u^2 + v^2

theorem normOne_mul {m n : ℕ} (hm : NormOne m) (hn : NormOne n) : NormOne (m*n) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact Nat.sq_add_sq_mul ha hc

theorem allowed_one {b : ℕ} (h : Allowed b 5) : NormOne b := by
  refine allowed_induction (R := NormOne) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => normOne_mul) ?_ h
  intro p hp hp'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  exact ⟨u,v,e.symm⟩

theorem square_cases (a : ℕ) :
    (a^2%8 = 0 ∧ a%4 = 0) ∨ (a^2%8 = 1 ∧ a%2 = 1) ∨ (a^2%8 = 4 ∧ a%4 = 2) := by
  rw [Nat.pow_mod]
  have : a%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : a%8 <;> norm_num <;> omega

theorem five_form {m : ℕ} (h : NormOne m) (hm : m%8 = 5) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ m = a^2 + (2*b)^2 := by
  obtain ⟨a,b,rfl⟩ := h
  have ha := square_cases a
  have hb := square_cases b
  by_cases e : a%2 = 1
  · exact ⟨a,b/2,Nat.odd_iff.mpr e,Nat.odd_iff.mpr (by omega), by rw [show 2*(b/2)=b by omega]⟩
  · exact ⟨b,a/2,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
      by rw [show 2*(a/2)=a by omega, add_comm]⟩

theorem five_product {p q : ℕ} (hp : NormOne p) (hq : NormOne q)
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

def Good (N : ℕ) := ∃ k b : ℕ, N = k^2*b ∧ (Allowed b 3 ∨ Allowed b 5)

theorem norm_of_good {N : ℕ} (hn : N%8 = 1) (h : Good N) :
    NormTwo N ∨ ∃ u z : ℕ, N = u^2 + 64*z^2 := by
  obtain ⟨k,b,hk,hb⟩ := h
  by_cases h3 : Allowed b 3
  · rw [hk]
    exact .inl (norm_mul ⟨k,0,by simp⟩ (allowed_norm h3))
  have h5 := hb.resolve_left h3
  unfold Allowed at h3
  push Not at h3
  obtain ⟨p,hp,hd,hp1,_⟩ := h3
  have hp5 := (h5 p hp hd).resolve_left hp1
  obtain ⟨c,rfl⟩ := hd
  have hq : N = p*(k^2*c) := by rw [hk]; ring
  have hq5 : (k^2*c)%8 = 5 := by
    rw [hq, Nat.mul_mod, hp5] at hn
    omega
  have hnp : NormOne p := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
    exact ⟨a,b,e.symm⟩
  have hnc : NormOne c := allowed_one fun r hr he => h5 r hr (dvd_mul_of_dvd_right he p)
  rw [hq]
  exact .inr (five_product hnp (normOne_mul ⟨k,0,by simp⟩ hnc) hp5 hq5)

theorem normalized {m : ℕ} (h : Good (8*m+1)) :
    ∃ u z : ℕ, Odd u ∧ (8*m+1 = u^2 + 8*z^2 ∨ 8*m+1 = u^2 + 64*z^2) := by
  rcases norm_of_good (by omega) h with ⟨u,v,e⟩ | ⟨u,v,e⟩
  · have hu := square_cases u
    have hv := square_cases v
    refine ⟨u,v/2,Nat.odd_iff.mpr (by omega),.inl ?_⟩
    nlinarith [show 2*(v/2) = v by omega]
  · have hu := square_cases u
    exact ⟨u,v,Nat.odd_iff.mpr (by omega),.inr e⟩

def Usable (n x : ℕ) : Prop :=
  x^4 < n ∧ Good (8*(n-x^4)+1) ∧ (∀ z : ℕ, n-x^4 ≠ z^2) ∧ (∀ z : ℕ, n-x^4 ≠ 8*z^2)

theorem usable_pair {n x : ℕ} (h : Usable n x) : ∃ y, P n x y := by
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

theorem of_usable {n x u : ℕ} (hx : Usable n x) (hu : Usable n u) (h : x ≠ u) : GoalAt n := by
  obtain ⟨y,hy⟩ := usable_pair hx
  obtain ⟨v,hv⟩ := usable_pair hu
  exact ofTwo hy hv (.inl h)

theorem inert_dvd {p u v c : ℕ} (hp : p.Prime) (hbad : ¬ IsSquare (-(c : ZMod p)))
    (h : p ∣ u^2 + c*v^2) : p ∣ u ∧ p ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have hv : (v : ZMod p) = 0 := by
    by_contra he
    apply hbad
    refine ⟨(u : ZMod p)/v, ?_⟩
    field_simp
    linear_combination -h
  rw [hv] at h
  simp at h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h, (ZMod.natCast_eq_zero_iff _ _).mp hv⟩

theorem primitive_prime {b k c u v p : ℕ} (hb : Squarefree b) (hk : 0 < k)
    (he : k^2*b = u^2 + c*v^2) (hp : p.Prime) (hd : p ∣ b) :
    IsSquare (-(c : ZMod p)) := by
  by_contra hbad
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    obtain ⟨hu,hv⟩ := inert_dvd hp hbad (show p ∣ u^2 + c*v^2 by
      rw [← he]; exact dvd_mul_of_dvd_right hd _)
    obtain ⟨s,rfl⟩ := hu
    obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,ha⟩ := hd
    have h₁ : k^2*a = p*(s^2 + c*t^2) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [ha] at he
      linear_combination he
    have h₂ : p ∣ k := by
      rcases hp.dvd_mul.mp (show p ∣ k^2*a from ⟨_,h₁⟩) with h | h
      · exact hp.dvd_of_dvd_pow h
      · exact (hp.not_isUnit (hb p (ha ▸ mul_dvd_mul_left p h))).elim
    obtain ⟨r,hr⟩ := h₂
    have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hk : 0 < p*r)
    apply ih r (by nlinarith [hp.two_le]) hr₀ (u := s) (v := t)
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [hr] at he
    linear_combination he

theorem allowed_residue {b r : ℕ} (hr : r = 3 ∨ r = 5) (h : Allowed b r)
    (hb : b ≠ 0) : b%8 = 1 ∨ b%8 = r := by
  refine allowed_induction (R := fun m => m ≠ 0 → m%8 = 1 ∨ m%8 = r)
    (fun hn => (hn rfl).elim) (fun _ => .inl rfl) ?_ (fun _ _ h _ => h) h hb
  intro m n hm hn hmn
  rw [Nat.mul_mod]
  specialize hm (left_ne_zero_of_mul hmn)
  specialize hn (right_ne_zero_of_mul hmn)
  rcases hr with rfl | rfl <;> rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    rw [hm,hn] <;> decide

theorem no_seven_iff {b : ℕ} (hb : b%8 = 1) :
    (∀ d : ℕ, d ∣ b → d%8 ≠ 7) ↔ Allowed b 3 ∨ Allowed b 5 := by
  constructor
  · intro h
    have hodd : ∀ p : ℕ, p ∣ b → p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 := by
      intro p hd
      have ht : ¬ 2 ∣ p := fun he => by have := dvd_trans he hd; omega
      have := h p hd
      omega
    by_cases h3 : Allowed b 3
    · exact .inl h3
    unfold Allowed at h3
    push Not at h3
    obtain ⟨p,hp,hd,h1,h3⟩ := h3
    have h5 : p%8 = 5 := by have := hodd p hd; omega
    right
    intro q hq he
    have hq3 : q%8 ≠ 3 := by
      intro e
      have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
      exact h _ (hc.mul_dvd_of_dvd_of_dvd hd he) (by rw [Nat.mul_mod,h5,e])
    have := hodd q he
    omega
  · rintro (h|h) d hd h7
    · have := allowed_residue (.inl rfl) (show Allowed d 3 from
        fun p hp he => h p hp (dvd_trans he hd)) (by omega)
      omega
    · have := allowed_residue (.inr rfl) (show Allowed d 5 from
        fun p hp he => h p hp (dvd_trans he hd)) (by omega)
      omega

theorem no_seven_factor {b : ℕ} (hb : b%8 = 1) :
    (¬ ∃ s t : ℕ, b = (8*s+7)*(8*t+7)) ↔ Allowed b 3 ∨ Allowed b 5 := by
  rw [← no_seven_iff hb]
  constructor
  · rintro h d ⟨e,rfl⟩ hd
    rw [Nat.mul_mod,hd] at hb
    apply h
    refine ⟨d/8,e/8,?_⟩
    rw [show 8*(d/8)+7 = d by omega, show 8*(e/8)+7 = e by omega]
  · rintro h ⟨s,t,rfl⟩
    exact h _ (dvd_mul_right (8*s+7) (8*t+7)) (by omega)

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

theorem allowed_of_pair {n x y b k : ℕ} (h : P n x y)
    (he : k^2*b = 8*(n-x^4)+1) (hb : Squarefree b) :
    Allowed b 3 ∨ Allowed b 5 := by
  have ⟨hk,hb8⟩ := squarefree_residue he
  obtain ⟨hy,z,hz⟩ := h
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  rcases hz with hz | hz
  · left
    have e : k^2*b = (2*y+1)^2 + 2*(2*z)^2 := by
      have h₁ : n-x^4 = y*(y+1)/2+z^2 := by omega
      rw [he,h₁]
      nlinarith
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hp₂ : p ≠ 2 := by rintro rfl; omega
    exact (ZMod.exists_sq_eq_neg_two_iff hp₂).mp
      (by simpa using primitive_prime hb hk e hp hd)
  · right
    have e : k^2*b = (2*y+1)^2 + 1*(8*z)^2 := by
      have h₁ : n-x^4 = y*(y+1)/2+8*z^2 := by omega
      rw [he,h₁]
      nlinarith
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hp' : p%4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp
      (by simpa using primitive_prime hb hk e hp hd)
    have hp₂ : p ≠ 2 := by rintro rfl; omega
    have := hp.eq_two_or_odd
    omega

theorem pair_iff {n x k b : ℕ} (hx : x^4 < n)
    (he : k^2*b = 8*(n-x^4)+1) (hb : Squarefree b)
    (h₁ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₂ : ∀ z : ℕ, n-x^4 ≠ 8*z^2) :
    (∃ y, P n x y) ↔ ¬ ∃ s t : ℕ, b = (8*s+7)*(8*t+7) := by
  rw [no_seven_factor (squarefree_residue he).2]
  exact ⟨fun ⟨_,h⟩ => allowed_of_pair h he hb,
    fun h => usable_pair ⟨hx,⟨k,b,he.symm,h⟩,h₁,h₂⟩⟩

theorem inert_forces_square {p c u v : ℕ} (hp : p.Prime)
    (hbad : ¬ IsSquare (-(c : ZMod p))) (hd : p ∣ u^2+c*v^2) :
    p^2 ∣ u^2+c*v^2 := by
  obtain ⟨hu,hv⟩ := inert_dvd hp hbad hd
  exact dvd_add (pow_dvd_pow_of_dvd hu _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv _) _)

theorem no_pair_congruent {x n p : ℕ} (hp : p.Prime) (hl : 7 < p) (hp7 : p%8 = 7)
    (h : n ≡ x^4+(7*p-1)/8 [MOD p^2]) (y : ℕ) : ¬ P n x y := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨hy,z,hz⟩
  have h₁ : 8*n+1 ≡ 8*x^4 + 7*p [MOD p^2] := by
    have h' := (h.mul_left 8).add_right 1
    have he : 8*(x^4+(7*p-1)/8)+1 = 8*x^4 + 7*p := by omega
    rwa [he] at h'
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have he : ∃ u v c : ℕ, (c = 1 ∨ c = 2) ∧ 8*n+1 = 8*x^4 + (u^2+c*v^2) := by
    rcases hz with hz|hz
    · exact ⟨2*y+1,2*z,2,.inr rfl,by nlinarith⟩
    · exact ⟨2*y+1,8*z,1,.inl rfl,by nlinarith⟩
  obtain ⟨u,v,c,hc,he⟩ := he
  rw [he] at h₁
  have h₂ : u^2+c*v^2 ≡ 7*p [MOD p^2] := Nat.ModEq.add_left_cancel' _ h₁
  have hd : p ∣ u^2+c*v^2 :=
    (h₂.dvd_iff (dvd_pow_self _ (by decide))).mpr (dvd_mul_left _ _)
  have hb : ¬ IsSquare (-(c : ZMod p)) := by
    rcases hc with rfl|rfl
    · rw [Nat.cast_one, ZMod.exists_sq_eq_neg_one_iff]
      omega
    · rw [Nat.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
      omega
  have hsq := (h₂.dvd_iff (dvd_refl _)).mp (inert_forces_square hp hb hd)
  have := Nat.le_of_dvd (by omega) hsq
  nlinarith

theorem gap_progression (L : ℕ) :
    ∃ a m : ℕ, 0 < m ∧ ∀ n, n ≡ a [MOD m] → ∀ x < L, ∀ y, ¬ P n x y := by
  induction L with
  | zero => exact ⟨0,1,by decide,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ L ih =>
    obtain ⟨a,m,hm,ha⟩ := ih
    obtain ⟨p,hp',hp,hp7⟩ := Nat.forall_exists_prime_gt_and_modEq (m+7)
      (show 8 ≠ 0 by decide) (show Nat.Coprime 7 8 by decide)
    have hcop := hp.coprime_pow_of_not_dvd (m := 2) (a := m)
      (fun hd => by have := Nat.le_of_dvd hm hd; omega)
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hcop a (L^4+(7*p-1)/8)
    refine ⟨b,m*p^2,Nat.mul_pos hm (pow_pos hp.pos _),?_⟩
    intro n hn x hx y
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
    · exact ha n ((hn.of_dvd (dvd_mul_right _ _)).trans hb) x h y
    · exact no_pair_congruent hp (by omega) hp7 ((hn.of_dvd (dvd_mul_left _ _)).trans hb') y

theorem arbitrarily_large_gaps (L B : ℕ) : ∃ n > B, ∀ x < L, ∀ y, ¬ P n x y := by
  obtain ⟨a,m,hm,ha⟩ := gap_progression L
  refine ⟨a+(B+1)*m,by nlinarith,ha _ ?_⟩
  simp [Nat.ModEq]

theorem p_of_odd {n x u z : ℕ} (ho : Odd u) (hu : 3 ≤ u)
    (he : 8*n+1 = 8*x^4+u^2+8*z^2) : P n x (u/2) := by
  obtain ⟨y,rfl⟩ := ho
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  rw [show (2*y+1)/2 = y by omega]
  exact ⟨by omega,z,.inl (by nlinarith)⟩

theorem two_pair_odd {m x u v z w : ℕ}
    (hu : Odd u) (hv : Odd v) (h : 3 ≤ v) (hne : v < u)
    (he : 8*m+1 = 8*x^4+u^2+8*z^2) (hf : 8*m+1 = 8*x^4+v^2+8*w^2) : 1 < a m := by
  have hs := p_of_odd hu (by omega) he
  have ht := p_of_odd hv h hf
  rw [Nat.odd_iff] at hu hv
  exact (Set.one_lt_ncard (finitePairs m)).mpr
    ⟨(x,u/2),hs,(x,v/2),ht,by simp; omega⟩

theorem rotate_nine {m x u v : ℕ} (hu : Odd u) (hl : 101 ≤ u) (hv : 2*v^2 < u+1)
    (he : 8*m+1 = 8*x^4 + 9*(u^2 + 8*v^2)) : 1 < a m := by
  have h₁ : 8*v+3 ≤ u := by
    by_cases h : v ≤ 10
    · omega
    · nlinarith
  by_cases h : v = 0
  · exact two_pair_odd (u := 3*u) (v := u) (x := x) (z := 0) (w := u)
      ((by decide : Odd 3).mul hu) hu (by omega) (by omega) (by subst v; nlinarith)
      (by subst v; nlinarith)
  · have hs : u-8*v+8*v = u := by omega
    have ht : u-v+v = u := by omega
    rw [Nat.odd_iff] at hu
    refine two_pair_odd (u := u+8*v) (v := u-8*v) (x := x) (z := u-v) (w := u+v)
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega) ?_ ?_
    · zify at he ht ⊢
      linear_combination he - 8*((u:ℤ)-v+↑(u-v : ℕ))*ht
    · zify at he hs ⊢
      linear_combination he - ((u:ℤ)-8*v+↑(u-8*v : ℕ))*hs

theorem greedy_step (f : ℕ → ℕ) (hf : ∀ t, t ≤ f t) {b i : ℕ} (hi : f i ≤ b) :
    ∃ j ≥ i, f j ≤ b ∧ b < f (j+1) := by
  let P : ℕ → Prop := fun j => f j ≤ b
  let : DecidablePred P := fun j => inferInstanceAs (Decidable (f j ≤ b))
  have hib := (hf i).trans hi
  refine ⟨Nat.findGreatest P b, Nat.le_findGreatest (P := P) hib hi,
    Nat.findGreatest_spec (P := P) hib hi,?_⟩
  by_contra! hc
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) ((hf _).trans hc) hc

theorem greedy_odd {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ u d : ℕ, Odd u ∧ 101 ≤ u ∧ 8*n+1 = 9*u^2 + 8*d ∧ 2*d < 9*(u+1) := by
  obtain ⟨j,hj,h₁,h₂⟩ := greedy_step (fun t => 9*(2*t+1)^2)
    (fun t => by nlinarith) (b := 8*n+1) (i := 50) (by norm_num; omega)
  have he : (2*j+1)^2%8 = 1 := by have := square_cases (2*j+1); omega
  refine ⟨2*j+1,(8*n+1-9*(2*j+1)^2)/8,⟨j,rfl⟩,by omega,by omega,?_⟩
  have h₃ : 8*n+1 < 9*(2*j+1)^2 + 36*(2*j+2) := by nlinarith
  omega

theorem greedy_v {u d : ℕ} (hd : 2*d < 9*(u+1)) :
    ∃ v r : ℕ, 2*v^2 < u+1 ∧ d = 9*v^2 + r ∧ r < 18*v+9 := by
  obtain ⟨v,_,h₁,h₂⟩ := greedy_step (fun t => 9*t^2)
    (fun t => by nlinarith) (b := d) (i := 0) (by simp)
  have h₃ : d < 9*v^2+18*v+9 := by nlinarith
  exact ⟨v,d-9*v^2,by omega,by omega,by omega⟩

theorem final_gap {r H : ℕ} (hr : r < 27*H^4) :
    ∃ x : ℕ, x^4 ≤ r ∧ r < x^4 + 108*H^3 := by
  obtain ⟨x,_,h₁,h₂⟩ := greedy_step (fun t => t^4) (Nat.le_self_pow (by decide))
    (b := r) (i := 0) (by simp)
  have hx : x < 3*H := by
    by_contra! h
    have hh' := Nat.pow_le_pow_left h 4
    rw [mul_pow] at hh'
    norm_num at hh'
    omega
  refine ⟨x,h₁,lt_of_lt_of_le h₂ ?_⟩
  have hx' : x+1 ≤ 3*H := by omega
  have hp : (x+1)^4 ≤ x^4 + 4*(x+1)^3 := by nlinarith
  exact hp.trans (by nlinarith [Nat.pow_le_pow_left hx' 3])

theorem gap_bound_large {n H : ℕ} (hn : 1000000 ≤ n) (hh : n ≤ H^16) :
    ∃ m ≤ n, 1 < a m ∧ n < m + 108*H^3 := by
  obtain ⟨u,d,ho,hl,he,hd⟩ := greedy_odd hn
  obtain ⟨v,r,hv,hv',hr⟩ := greedy_v hd
  have hu : u ≤ H^8 := by
    by_contra! e
    have he' := Nat.pow_le_pow_left e.le 2
    rw [← pow_mul] at he'
    norm_num at he'
    omega
  have hv₁ : v ≤ H^4 := by
    by_contra! e
    have he' := Nat.pow_le_pow_left e.le 2
    rw [← pow_mul] at he'
    norm_num at he'
    omega
  have hh₀ : 1 ≤ H := by by_contra! h; interval_cases H; norm_num at hh; omega
  have hh₁ := Nat.le_self_pow (n := 4) (by decide) H
  obtain ⟨x,hx,hx'⟩ := final_gap (r := r) (H := H) (by omega)
  refine ⟨n-r+x^4,by omega,rotate_nine (x := x) ho hl hv ?_,by omega⟩
  omega

theorem small_two {n : ℕ} (hn : 0 < n) (h : n ≤ 1000000) (he : n ∉ exceptions) :
    1 < a n := by
  obtain ⟨h₁,h₂⟩ := small hn h
  have := h₁ hn
  by_contra! hl
  exact he (h₂ (by omega))

theorem gap_bound {n H : ℕ} (hn : 2 ≤ n) (hh : n ≤ H^16) :
    ∃ m ≤ n, 1 < a m ∧ n < m + 108*H^3 := by
  by_cases hl : 1000000 ≤ n
  · exact gap_bound_large hl hh
  have hh₀ : 1 ≤ H := by by_contra! h; interval_cases H; norm_num at hh; omega
  have hh₁ := Nat.le_self_pow (n := 3) (by decide) H
  by_cases he : n ∈ exceptions
  · refine ⟨n-1,by omega,small_two (by omega) (by omega) ?_,by omega⟩
    simp [exceptions] at he ⊢
    omega
  · exact ⟨n,by omega,small_two (by omega) (by omega) he,by omega⟩

theorem euler_nat {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (a : ZMod p)^(p/2) = (jacobiSym a p : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  simp

theorem jacobi_t {p t : ℕ} (ht : 0 < t) (he : p = 8*t^2+1) :
    jacobiSym (↑(2*t : ℕ)) p = 1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h : p % (4*(2*t)) = 1 := by
    rw [show p = 1+4*(2*t)*t by nlinarith, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [jacobiSym.mod_right' (2*t) ho, h, jacobiSym.one_right]

theorem jacobi_ab {a b p : ℕ} (hp : p.Prime) (hp4 : p%4 = 1) (ha : Odd a) (hb : 4 ∣ b)
    (he : p = a^2+b^2) : jacobiSym a p = 1 ∧ jacobiSym (↑(a+b : ℕ)) p = ZMod.χ₈ (a+b : ℕ) := by
  have hc : b.Coprime a := by
    apply Nat.coprime_of_dvd
    intro q hq hd hf
    have h₁ : q^2 ∣ p := by
      rw [he]
      exact dvd_add (pow_dvd_pow_of_dvd hf _) (pow_dvd_pow_of_dvd hd _)
    have h₂ := hp.squarefree q (by simpa [sq] using h₁)
    exact hq.not_isUnit h₂
  have hs : Odd (a+b) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ha; omega)
  constructor
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' ha hp4]
    have hm : (p : ℤ) % a = (b : ℤ)^2 % a := by
      rw [he]
      push_cast
      rw [sq (a : ℤ), Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
    rw [jacobiSym.mod_left' hm]
    exact jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hc)
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hs hp4]
    have hm : (p : ℤ) % ↑(a+b : ℕ) = (2*(b : ℤ)^2) % ↑(a+b : ℕ) := by
      rw [he]
      push_cast
      rw [show (a : ℤ)^2+b^2 = 2*b^2+(a+b)*(a-b) by ring, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hm, jacobiSym.mul_left, jacobiSym.at_two hs,
      jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact Nat.coprime_add_self_right.mpr hc),
      mul_one]

theorem quartic_id {K : Type*} [Field K] {a b t : K}
    (ha : a^2+b^2=0) (ht : 8*t^2+1=0) :
    (2*t*(a+b))^4 = -(a^4) := by
  have hh : (a+b)^2 = 2*a*b := by linear_combination ha
  have h₁ : (2*t*(a+b))^2 = -(a*b) := by
    rw [mul_pow,hh]
    linear_combination a*b * ht
  rw [show 4 = 2*2 by decide, pow_mul, h₁]
  linear_combination a^2 * ha

theorem quartic_sign {p t a b : ℕ} (hp : p.Prime) (ht : 0 < t)
    (he : p = 8*t^2+1) (ha : Odd a) (hb : 4 ∣ b) (hf : p = a^2+b^2) :
    (ZMod.χ₈ (↑(a+b : ℕ)) : ZMod p) = (-1 : ZMod p)^(p/8) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht' : (8 : ZMod p)*(t:ZMod p)^2+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (8*t^2+1) p).mpr (dvd_of_eq he)
  have ha' : (a : ZMod p)^2+b^2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a^2+b^2) p).mpr (dvd_of_eq hf)
  have h := congrArg (fun w : ZMod p => w^(p/8)) (quartic_id ha' ht')
  rw [← pow_mul, neg_eq_neg_one_mul (a^4 : ZMod p), mul_pow (-1 : ZMod p),
    ← pow_mul, show 4*(p/8) = p/2 by omega] at h
  have ⟨h₁,h₂⟩ := jacobi_ab hp (by omega) ha hb hf
  have h₃ := euler_nat (p := p) (2*t)
  have h₄ := euler_nat (p := p) (a+b)
  rw [jacobi_t ht he] at h₃
  rw [h₂] at h₄
  push_cast at h₃ h₄
  rw [mul_pow, h₃, h₄, euler_nat, h₁] at h
  simpa using h

theorem odd_square_sixteen {a : ℕ} (ha : Odd a) :
    (a^2 % 16 = 1 ∧ (a%8 = 1 ∨ a%8 = 7)) ∨
    (a^2 % 16 = 9 ∧ (a%8 = 3 ∨ a%8 = 5)) := by
  rw [Nat.odd_iff] at ha
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 16)
  interval_cases e : a%16 <;> norm_num <;> omega

theorem eight_dvd {p t a b : ℕ} (hp : p.Prime) (ht : 0 < t)
    (he : p = 8*t^2+1) (ha : Odd a) (hb : 4 ∣ b) (hf : p = a^2+b^2) : 8 ∣ b := by
  have h := quartic_sign hp ht he ha hb hf
  have : Fact (2 < p) := ⟨by nlinarith⟩
  have hb2 : 16 ∣ b^2 := pow_dvd_pow_of_dvd hb 2
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (show (a+b)%2 ≠ 0 by
    rw [Nat.odd_iff] at ha; omega)] at h
  have h₁ := odd_square_sixteen ha
  split at h
  · rw [Int.cast_one] at h
    have he' := (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp h.symm
    rw [Nat.even_iff] at he'
    omega
  · rw [Int.cast_neg, Int.cast_one] at h
    have he' := (neg_one_pow_eq_neg_one_iff_odd ZMod.neg_one_ne_one).mp h.symm
    rw [Nat.odd_iff] at he'
    omega

theorem sq_ne_eight {t : ℕ} (ht : 0 < t) (z : ℕ) : t^2 ≠ 8*z^2 := by
  intro h
  have h₀ : z ≠ 0 := by intro he; subst z; nlinarith
  have ha := congrArg (padicValNat 2) h
  rw [padicValNat.mul (by decide) (pow_ne_zero _ h₀), padicValNat.pow t 2,
    padicValNat.pow z 2, show padicValNat 2 8 = 3 from padicValNat.prime_pow 3] at ha
  omega

theorem square_prime_form {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (he : p = 8*t^2+1) :
    ∃ u z : ℕ, Odd u ∧ 3 ≤ u ∧ p = u^2+64*z^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  have hex : ∃ a b : ℕ, Odd a ∧ 4 ∣ b ∧ p = a^2+b^2 := by
    have ha := square_cases a
    have hb := square_cases b
    by_cases e : a%2 = 1
    · exact ⟨a,b,Nat.odd_iff.mpr e,by omega,h.symm⟩
    · exact ⟨b,a,Nat.odd_iff.mpr (by omega),by omega,by omega⟩
  obtain ⟨u,v,hu,hv,eq⟩ := hex
  obtain ⟨z,rfl⟩ := eight_dvd hp ht he hu hv eq
  refine ⟨u,z,hu,?_,by nlinarith⟩
  by_contra! h₁
  rw [Nat.odd_iff] at hu
  have : u = 1 := by omega
  subst u
  exact sq_ne_eight ht z (by nlinarith)

theorem split_of_square {t : ℕ} : Allowed (8*t^2+1) 3 := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  rw [← ZMod.exists_sq_eq_neg_two_iff hp2]
  by_contra hn
  have h : p ∣ 1^2 + 2*(2*t)^2 := by rw [show 1^2+2*(2*t)^2 = 8*t^2+1 by ring]; exact hd
  exact hp.not_dvd_one (inert_dvd hp (by simpa using hn) h).1

theorem norm_cross {p q a b c d : ℕ} (hp : p = a^2+2*b^2) (hq : q = c^2+2*d^2) :
    p*q = (a*c+2*b*d)^2 + 2*((a:ℤ)*d-b*c).natAbs^2 := by
  rw [hp,hq]
  zify
  rw [sq_abs]
  ring

theorem square_composite_form {m : ℕ} (hm : 1 < m) (h8 : m%8 = 1)
    (h : Allowed m 3) (hc : ¬m.Prime) :
    ∃ u z : ℕ, Odd u ∧ 3 ≤ u ∧ m = u^2+8*z^2 := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hm.ne'
  have h₃ := h p hp hp'
  obtain ⟨q,rfl⟩ := hp'
  have hq : 1 < q := by
    by_contra! hn
    interval_cases q <;> simp_all
  obtain ⟨a,b,ha⟩ := prime_norm hp h₃
  obtain ⟨c,d,hd⟩ := allowed_norm (show Allowed q 3 from
    fun r hr he => h r hr (dvd_mul_of_dvd_right he p))
  have hb : 0 < b := by
    by_contra! h0
    have hb0 : b = 0 := by omega
    rw [hb0] at ha
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at ha
    have hx : a ∣ p := ⟨a,by rw [ha,sq]⟩
    rcases (Nat.dvd_prime hp).mp hx with e | e
    · nlinarith [hp.two_le]
    · nlinarith [hp.two_le]
  let u := a*c+2*b*d
  let v := ((a:ℤ)*d-b*c).natAbs
  have he : p*q = u^2+2*v^2 := norm_cross ha hd
  have hu := square_cases u
  have hv := square_cases v
  have ho : u%2 = 1 := by omega
  refine ⟨u,v/2,Nat.odd_iff.mpr ho,?_,by nlinarith [show 2*(v/2) = v by omega]⟩
  by_contra! hl
  have h₁ : a*c+2*b*d = 1 := show u = 1 by omega
  rw [mul_assoc 2] at h₁
  have h₂ : b*d = 0 := by omega
  have h₄ := (mul_eq_zero.mp h₂).resolve_left hb.ne'
  have ha' : c = 1 := Nat.eq_one_of_dvd_one ⟨a, by rw [mul_comm]; omega⟩
  nlinarith

theorem square_pair {n x t : ℕ} (ht : 0 < t) (he : n = x^4+t^2) : ∃ y, P n x y := by
  by_cases hp : (8*t^2+1).Prime
  · obtain ⟨u,z,⟨y,rfl⟩,hu,hz⟩ := square_prime_form hp ht rfl
    have hy := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
    exact ⟨y,by omega,z,.inr (by nlinarith)⟩
  · obtain ⟨u,z,⟨y,rfl⟩,hu,hz⟩ := square_composite_form (by nlinarith) (by omega)
      (split_of_square (t := t)) hp
    have hy := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
    exact ⟨y,by omega,z,.inl (by nlinarith)⟩

theorem small_gauss {D R : ℕ} (hl : 1 < D) (ho : D%8 = 1) (hd : D ∣ 1+R^2) :
    ∃ u v : ℤ, u^2+v^2 = (D:ℤ) ∧ (D:ℤ) ∣ u+R*v ∧ (D:ℤ) ∣ R*u-v := by
  have : NeZero D := ⟨by omega⟩
  let f : Fin (D.sqrt+1) × Fin (D.sqrt+1) → ZMod D :=
    fun p => p.1.val + (R:ZMod D) * p.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using Nat.lt_succ_sqrt D)
  let u : ℤ := (a.val : ℤ) - c.val
  let v : ℤ := (b.val : ℤ) - d.val
  have hu : u.natAbs ≤ D.sqrt := by unfold u; omega
  have hv : v.natAbs ≤ D.sqrt := by unfold v; omega
  have h₁ : (D:ℤ) ∣ u+R*v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [u,v]
    push_cast
    dsimp [f] at he
    linear_combination he
  have h₂ : (D:ℤ) ∣ R*u-v := by
    have hr : (D:ℤ) ∣ 1+(R:ℤ)^2 := by exact_mod_cast hd
    rw [show (R:ℤ)*u-v = R*(u+R*v)-(1+(R:ℤ)^2)*v by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ (R:ℤ)) (dvd_mul_of_dvd_left hr v)
  have h₃ : (D:ℤ) ∣ u^2+v^2 := by
    rw [show u^2+v^2 = u*(u+R*v)-v*(R*u-v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ u) (dvd_mul_of_dvd_right h₂ v)
  have hpos : 0 < u^2+v^2 := by
    by_contra! e
    have x : u = 0 := by nlinarith
    have y : v = 0 := by nlinarith
    apply hn
    unfold u at x
    unfold v at y
    have hac : a = c := Fin.ext (by omega)
    have hbd : b = d := Fin.ext (by omega)
    rw [hac,hbd]
  have hu' : u^2 ≤ (D:ℤ) := by
    have h := (Nat.mul_self_le_mul_self hu).trans (Nat.sqrt_le D)
    rw [← sq] at h
    zify at h
    rwa [sq_abs] at h
  have hv' : v^2 ≤ (D:ℤ) := by
    have h := (Nat.mul_self_le_mul_self hv).trans (Nat.sqrt_le D)
    rw [← sq] at h
    zify at h
    rwa [sq_abs] at h
  refine ⟨u,v,?_,h₁,h₂⟩
  obtain ⟨j,hj⟩ := h₃
  have hj₀ : 0 < j := by nlinarith
  have hj₂ : j ≤ 2 := by nlinarith
  by_contra hne
  have hj' : j = 2 := by interval_cases j <;> simp_all
  rw [hj'] at hj
  have hs : u^2 = (D:ℤ) := by omega
  have huv : u = v ∨ u = -v := sq_eq_sq_iff_eq_or_eq_neg.mp (by omega)
  have hd₂ : (D:ℤ) ∣ 2*u := by
    rcases huv with e|e
    · rw [show 2*u = (u+R*v) - (R*u-v) by rw [e]; ring]
      exact dvd_sub h₁ h₂
    · rw [show 2*u = (u+R*v) + (R*u-v) by rw [e]; ring]
      exact dvd_add h₁ h₂
  have hdu : (D:ℤ) ∣ u := by
    obtain ⟨w,hw⟩ := hd₂
    have hD : (D:ℤ) = 2*(D/2:ℕ)+1 := by omega
    exact ⟨u-(D/2:ℕ)*w,by linear_combination -(D/2:ℕ)*hw - u*hD⟩
  obtain ⟨r,hr⟩ := hdu
  have hr' : r ≠ 0 := by intro h; rw [h,mul_zero] at hr; nlinarith
  have hl' : 1 ≤ r^2 := by rcases lt_or_gt_of_ne hr' with e|e <;> nlinarith
  rw [hr,mul_pow] at hs
  nlinarith [mul_le_mul_of_nonneg_left hl' (sq_nonneg (D:ℤ))]

theorem gaussian_turn {D t : ℕ} (hd : D ∣ 1+(8*t)^2) (hl : 1 < D)
    (hh : D < 1+(8*t)^2) (ho : D%8 = 1) :
    ∃ a z : ℕ, 3 ≤ a ∧ 1+(8*t)^2 = a^2+64*z^2 := by
  obtain ⟨u,v,huv,⟨c,hc⟩,⟨e,he⟩⟩ := small_gauss hl ho hd
  push_cast at hc he
  have hd₀ : (D:ℤ) ≠ 0 := by omega
  have h₁ : u*c-v*e = 1 := by
    apply mul_left_cancel₀ hd₀
    linear_combination -u*hc+v*he+huv
  have h₂ : v*c+u*e = 8*t := by
    apply mul_left_cancel₀ hd₀
    linear_combination -v*hc-u*he+8*t*huv
  have h₃ : (D:ℤ)*(c^2+e^2) = 1+(8*(t:ℤ))^2 := by
    rw [← h₂,← huv]
    linear_combination (u*c-v*e+1)*h₁
  have hc₁ : 1 < c^2+e^2 := by
    have hhh : (D:ℤ) < 1+(8*(t:ℤ))^2 := by exact_mod_cast hh
    nlinarith
  have h₄ : (4:ℤ) ∣ u ∨ (4:ℤ) ∣ v := by
    have hnat : u.natAbs^2+v.natAbs^2 = D := by
      zify
      rw [sq_abs,sq_abs,huv]
    have h := square_cases u.natAbs
    have k := square_cases v.natAbs
    have h' : 4 ∣ u.natAbs ∨ 4 ∣ v.natAbs := by omega
    simpa only [Int.dvd_natAbs] using
      (show (4:ℤ) ∣ (u.natAbs : ℤ) ∨ (4:ℤ) ∣ (v.natAbs : ℤ) by exact_mod_cast h')
  have h₅ : (8:ℤ) ∣ v*c-u*e := by
    rcases h₄ with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨t-i*e, by linear_combination h₂-2*e*hi⟩
    · exact ⟨i*c-t, by linear_combination 2*c*hi-h₂⟩
  obtain ⟨z,hz⟩ := h₅
  refine ⟨(u*c+v*e).natAbs,z.natAbs,?_,?_⟩
  · by_contra! h
    have hv : u*c = 0 ∨ v*e = 0 := by omega
    rcases hv with h | h
    · have he' : v^2*e^2 = 1 := by rw [← mul_pow, show v*e = -1 by omega]; norm_num
      rcases mul_eq_zero.mp h with h|h
      · have hh' : 1 < v^2 := by nlinarith
        rcases eq_or_ne e 0 with h0|h0
        · simp [h0] at he'
        · have : 1 ≤ e^2 := by rcases lt_or_gt_of_ne h0 with e|e <;> nlinarith
          nlinarith
      · have hh' : 1 < e^2 := by nlinarith
        rcases eq_or_ne v 0 with h0|h0
        · simp [h0] at he'
        · have : 1 ≤ v^2 := by rcases lt_or_gt_of_ne h0 with e|e <;> nlinarith
          nlinarith
    · have he' : u^2*c^2 = 1 := by rw [← mul_pow, show u*c = 1 by omega]; norm_num
      rcases mul_eq_zero.mp h with h|h
      · have hh' : 1 < u^2 := by nlinarith
        rcases eq_or_ne c 0 with h0|h0
        · simp [h0] at he'
        · have : 1 ≤ c^2 := by rcases lt_or_gt_of_ne h0 with e|e <;> nlinarith
          nlinarith
      · have hh' : 1 < c^2 := by nlinarith
        rcases eq_or_ne u 0 with h0|h0
        · simp [h0] at he'
        · have : 1 ≤ u^2 := by rcases lt_or_gt_of_ne h0 with e|e <;> nlinarith
          nlinarith
  · zify
    rw [sq_abs,sq_abs,← h₃,← huv]
    linear_combination (v*c-u*e+8*z)*hz

def SemiFive (m : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%8 = 5 ∧ q%8 = 5 ∧ m = p*q

theorem split_of_eight {t : ℕ} : Allowed (1+(8*t)^2) 5 := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [mul_pow] at hd
    norm_num at hd
    omega
  have h1 : p%4 ≠ 3 := by
    rw [← ZMod.exists_sq_eq_neg_one_iff]
    rw [← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    exact ⟨8*t, by linear_combination -hd⟩
  have := hp.eq_two_or_odd
  omega

theorem five_or_divisor {m : ℕ} (h : Allowed m 5) (h8 : m%8 = 1) (hl : 1 < m)
    (hpr : ¬m.Prime) (hsemi : ¬ SemiFive m) :
    ∃ D : ℕ, D ∣ m ∧ 1 < D ∧ D < m ∧ D%8 = 1 := by
  by_contra! he
  have h5 : ∀ p, Nat.Prime p → p ∣ m → p%8 = 5 := by
    intro p hp hd
    have hle := Nat.le_of_dvd (by omega : 0 < m) hd
    have hne : p ≠ m := by rintro rfl; contradiction
    exact (h p hp hd).resolve_left (he p hd hp.one_lt (by omega))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hl.ne'
  have hp5 := h5 p hp hd
  obtain ⟨a,rfl⟩ := hd
  have ha : a ≠ 1 := by intro e; rw [e,mul_one] at hpr; contradiction
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd ha
  have hq5 := h5 q hq (dvd_mul_of_dvd_right hq' p)
  have hneq : p*q ≠ p*a := fun e => hsemi ⟨p,q,hp,hq,hp5,hq5,e.symm⟩
  have hdiv := mul_dvd_mul_left p hq'
  have hle := Nat.le_of_dvd (by omega : 0 < p*a) hdiv
  exact he (p*q) hdiv (by nlinarith [hp.two_le,hq.two_le]) (by omega)
    (by rw [Nat.mul_mod,hp5,hq5])

theorem no_leg {q A B : ℕ} (hp : q.Prime) (h5 : q%8 = 5)
    (h : q^2 = A^2+64*B^2) : B = 0 := by
  by_contra hb
  have ha : A < q := by nlinarith [Nat.pos_of_ne_zero hb]
  have hodd : A%2 = 1 := by
    have hq := square_cases q
    have hA := square_cases A
    omega
  let s := (q-A)/2
  let t := (q+A)/2
  have hs : 2*s + A = q := by unfold s; omega
  have ht : 2*t = q + A := by unfold t; omega
  have hst : s+t = q := by omega
  have hv : s*t = (4*B)^2 := by
    zify at hs ht h ⊢
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination (2*(t:ℤ))*hs + (q-A:ℤ)*ht + h
  have hc : s.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hpp hps hpt
    have hd := dvd_add hps hpt
    rw [hst] at hd
    have he := (Nat.dvd_prime hp).mp hd |>.resolve_left hpp.ne_one
    have hts := Nat.le_of_dvd (by omega : 0 < t) hpt
    omega
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd s t) from
    Nat.isUnit_iff.mpr hc.gcd_eq_one) hv
  obtain ⟨v,hh⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd t s) from
    Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) ((mul_comm t s).trans hv)
  have hdiv : 16 ∣ s*t := ⟨B^2,by rw [hv];ring⟩
  have hsu := square_cases u
  have htv := square_cases v
  have hmod : (s%8)*(t%8)%8 = 0 := by
    rw [← Nat.mul_mod]
    omega
  have hst' : (s%8 = 1 ∧ t%8 = 4) ∨ (s%8 = 4 ∧ t%8 = 1) := by omega
  rcases hst' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hmod <;> contradiction

theorem same_leg {p q : ℕ} {a z t : ℤ} (hp : p.Prime) (hq : q.Prime) (h5 : q%8 = 5)
    (ha : (p:ℤ)*q = a^2+64*z^2) (ht : (p:ℤ)*q = 1+64*t^2)
    (hd : (p:ℤ) ∣ z-a*t) : a^2 = 1 := by
  have h₁ : (p:ℤ) ∣ a+64*z*t := by
    obtain ⟨b,hb⟩ := hd
    exact ⟨a*q+64*t*b,by linear_combination -a*ht+64*t*hb⟩
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := hd
  have he : (q:ℤ)^2 = u^2+64*v^2 := by
    have hp₀ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero 2 hp₀)
    linear_combination (p*q:ℤ)*ha + (a^2+64*z^2)*ht + (a+64*z*t+p*u)*hu + 64*(z-a*t+p*v)*hv
  have hb := no_leg (A := u.natAbs) (B := v.natAbs) hq h5 (by zify; rwa [sq_abs,sq_abs])
  rw [Int.natAbs_eq_zero] at hb
  have hz : z = a*t := by rw [hb,mul_zero] at hv; omega
  apply mul_left_cancel₀ (show (1+64*t^2:ℤ) ≠ 0 by positivity)
  rw [hz] at ha
  linear_combination ht-ha

theorem semi_obstructs {p q a z t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p%8 = 5) (hq5 : q%8 = 5) (ha : p*q = a^2+64*z^2) (ht : p*q = 1+64*t^2) :
    a = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp₂ : (2 : ZMod p) ≠ 0 := by
    have := mt (ZMod.natCast_eq_zero_iff 2 p).mp (show ¬ p ∣ 2 by
      intro e; have := Nat.le_of_dvd (by decide : 0 < 2) e; omega)
    simpa using this
  have hz : (z : ZMod p)^2 = ((a:ZMod p)*t)^2 := by
    have h₁ : (0:ZMod p) = a^2 + 64*(z:ZMod p)^2 := by
      have eq := congrArg (Nat.cast : ℕ → ZMod p) ha
      simpa using eq
    have h₂ : (0:ZMod p) = 1 + 64*(t:ZMod p)^2 := by
      have eq := congrArg (Nat.cast : ℕ → ZMod p) ht
      simpa using eq
    apply mul_left_cancel₀ (pow_ne_zero 6 hp₂)
    linear_combination -h₁+(a:ZMod p)^2*h₂
  zify at ha ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hz | hz
  · have hd : (p:ℤ) ∣ (z:ℤ)-a*t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hz,sub_self]
    have eq := same_leg hp hq hq5 ha ht hd
    nlinarith
  · have hd : (p:ℤ) ∣ (z:ℤ)-(-(a:ℤ))*t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hz,neg_mul,sub_self]
    have eq := same_leg (a := -(a:ℤ)) hp hq hq5 (by rw [neg_sq]; exact ha) ht hd
    nlinarith

theorem eight_form {t : ℕ} (ht : 0 < t) (h : ¬SemiFive (1+(8*t)^2)) :
    ∃ u z : ℕ, Odd u ∧ 3 ≤ u ∧
      (1+(8*t)^2 = u^2+8*z^2 ∨ 1+(8*t)^2 = u^2+64*z^2) := by
  have h8 : (1+(8*t)^2)%8 = 1 := by rw [mul_pow]; norm_num; omega
  by_cases hp : (1+(8*t)^2).Prime
  · obtain ⟨u,v,e⟩ := prime_norm hp (.inl h8)
    have hu := square_cases u
    have hv := square_cases v
    have ho : u%2 = 1 := by omega
    have e' : 1+(8*t)^2 = u^2+8*(v/2)^2 := by nlinarith [show 2*(v/2)=v by omega]
    refine ⟨u,v/2,Nat.odd_iff.mpr ho,?_,.inl e'⟩
    by_contra! hlow
    have he : (v/2)^2 = 8*t^2 := by rw [show u=1 by omega] at e'; nlinarith
    exact sq_ne_eight (t := v/2) (by by_contra! h0; rw [show v/2 = 0 by omega] at he; nlinarith) t he
  · obtain ⟨D,hd,hl,hh,ho⟩ := five_or_divisor split_of_eight h8 (by nlinarith) hp h
    obtain ⟨u,z,hu,e⟩ := gaussian_turn hd hl hh ho
    have := square_cases u
    exact ⟨u,z,Nat.odd_iff.mpr (by omega),hu,.inr e⟩

theorem eight_iff {n x t : ℕ} (ht : 0 < t) (hn : n = x^4 + 8*t^2) :
    (∃ y, P n x y) ↔ ¬SemiFive (1+(8*t)^2) := by
  constructor
  · rintro ⟨y,hy,z,hz⟩ ⟨p,q,hp,hq,hp5,hq5,he⟩
    have htri := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
    rcases hz with hz|hz
    · have e : p*q = (2*y+1)^2 + 2*(2*z)^2 := by nlinarith
      have : Fact p.Prime := ⟨hp⟩
      have hb : ¬IsSquare (-(↑(2:ℕ) : ZMod p)) := by
        rw [Nat.cast_ofNat,ZMod.exists_sq_eq_neg_two_iff (by omega)]
        omega
      have hd := inert_forces_square hp hb (show p ∣ (2*y+1)^2 + 2*(2*z)^2 by
        rw [← e]; exact dvd_mul_right _ _)
      rw [← e,sq] at hd
      have hq' := (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
      have heq := hq'.resolve_left hp.ne_one
      subst q
      rcases lt_or_ge p (8*t+1) with h|h <;> nlinarith
    · have e : p*q = (2*y+1)^2 + 64*z^2 := by nlinarith
      have := semi_obstructs hp hq hp5 hq5 e (show p*q = 1+64*t^2 by nlinarith)
      omega
  · intro h
    obtain ⟨u,z,⟨y,rfl⟩,hu,hz⟩ := eight_form ht h
    have htri := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
    refine ⟨y,by omega,z,?_⟩
    rcases hz with hz | hz
    · left; nlinarith
    · right; nlinarith

def Clear (m : ℕ) : Prop :=
  (∃ k b : ℕ, k^2*b = 8*m+1 ∧ Squarefree b ∧ ¬ ∃ s t : ℕ, b = (8*s+7)*(8*t+7)) ∧
    (∀ t : ℕ, m = 8*t^2 → ¬SemiFive (8*m+1))

theorem classify {n x : ℕ} : (∃ y, P n x y) ↔ x^4 < n ∧ Clear (n-x^4) := by
  constructor
  · rintro ⟨y,h⟩
    have hx : x^4 < n := by
      obtain ⟨hy,z,hz⟩ := h
      have : 2 ≤ y*(y+1) := by nlinarith
      omega
    obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < 8*(n-x^4)+1)
    refine ⟨hx,⟨k,b,he,hb,(no_seven_factor (squarefree_residue he).2).mpr
      (allowed_of_pair h he hb)⟩,?_⟩
    intro t ht
    have ht' : 0 < t := by by_contra! h0; rw [show t=0 by omega] at ht; norm_num at ht; omega
    rw [ht,show 8*(8*t^2)+1 = 1+(8*t)^2 by ring]
    exact (eight_iff ht' (show n = x^4+8*t^2 by omega)).mp ⟨y,h⟩
  · rintro ⟨hx,⟨k,b,he,hb,h⟩,h₀⟩
    by_cases h₁ : ∃ t : ℕ, n-x^4 = t^2
    · obtain ⟨t,ht⟩ := h₁
      have ht' : 0 < t := by by_contra! h0; rw [show t=0 by omega] at ht; norm_num at ht; omega
      exact square_pair ht' (by omega)
    by_cases h₂ : ∃ t : ℕ, n-x^4 = 8*t^2
    · obtain ⟨t,ht⟩ := h₂
      specialize h₀ t ht
      rw [ht,show 8*(8*t^2)+1 = 1+(8*t)^2 by ring] at h₀
      have ht' : 0 < t := by by_contra! h0; rw [show t=0 by omega] at ht; norm_num at ht; omega
      exact (eight_iff ht' (by omega)).mpr h₀
    push Not at h₁ h₂
    exact (pair_iff hx he hb h₁ h₂).mpr h

theorem of_clear {n x u : ℕ} (hx : x^4 < n ∧ Clear (n-x^4))
    (hu : u^4 < n ∧ Clear (n-u^4)) (hne : x ≠ u) : GoalAt n := by
  obtain ⟨y,hy⟩ := classify.mpr hx
  obtain ⟨v,hv⟩ := classify.mpr hu
  exact ofTwo hy hv (.inl hne)

theorem main_of_tail (h : ∀ n : ℕ, 1000000 < n →
    ∃ x u : ℕ, x ≠ u ∧ (x^4 < n ∧ Clear (n-x^4)) ∧ (u^4 < n ∧ Clear (n-u^4))) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with hs | hl
  · exact small hn hs
  · obtain ⟨x,u,hne,hx,hu⟩ := h n hl
    exact of_clear hx hu hne

def Two (n : ℕ) := ∃ x y u v, P n x y ∧ P n u v ∧ (x ≠ u ∨ y ≠ v)

theorem two_iff (n : ℕ) : Two n ↔ 1 < a n := by
  rw [a, Set.one_lt_ncard (finitePairs n)]
  constructor
  · rintro ⟨x,y,u,v,h,g,d⟩
    exact ⟨(x,y),h,(u,v),g,by simp; tauto⟩
  · rintro ⟨⟨x,y⟩,h,⟨u,v⟩,g,d⟩
    exact ⟨x,y,u,v,h,g,by simp at d; tauto⟩

def scaled (k y : ℕ) := k^2*y + k^2/2

theorem lift_pair {m n x y k : ℕ} (ho : Odd k) (he : 8*m+1 = k^4*(8*n+1))
    (hy : 0 < y ∨ 1 < k)
    (h : ∃ z : ℕ, x^4+y*(y+1)/2+z^2 = n ∨ x^4+y*(y+1)/2+8*z^2 = n) :
    P m (k*x) (scaled k y) := by
  have ho' := Nat.odd_iff.mp (ho.pow (n := 2))
  have h₁ : 2*scaled k y+1 = k^2*(2*y+1) := by
    unfold scaled
    rw [mul_add (k^2),mul_one,← mul_assoc,mul_comm (k^2) 2,mul_assoc]
    omega
  have h₂ := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have h₃ := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (scaled k y))
  have h₄ : 8*(scaled k y*((scaled k y)+1)/2)+1 = k^4*(8*(y*(y+1)/2)+1) := by
    have ha : 8*(scaled k y*((scaled k y)+1)/2)+1 = (2*scaled k y+1)^2 := by nlinarith
    have hb : 8*(y*(y+1)/2)+1 = (2*y+1)^2 := by nlinarith
    rw [ha,hb,h₁]
    ring
  obtain ⟨z,hz⟩ := h
  refine ⟨?_,k^2*z,?_⟩
  · unfold scaled
    rcases hy with hy|hy
    · have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
      positivity
    · have : 4 ≤ k^2 := by nlinarith
      omega
  · rcases hz with hz|hz
    · left
      rw [← hz] at he
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      linear_combination h₄-he
    · right
      rw [← hz] at he
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      linear_combination h₄-he

theorem lift_two {m n k : ℕ} (ho : Odd k) (he : 8*m+1 = k^4*(8*n+1))
    (h : 1 < a n) : 1 < a m := by
  obtain ⟨x,y,u,v,hp,hq,d⟩ := (two_iff n).mpr h
  have hk : 0 < k := by rw [Nat.odd_iff] at ho; omega
  refine (two_iff m).mp ⟨_,_,_,_,lift_pair ho he (.inl hp.1) hp.2,
    lift_pair ho he (.inl hq.1) hq.2,?_⟩
  rcases d with d|d
  · exact .inl fun e => d (Nat.eq_of_mul_eq_mul_left hk e)
  · exact .inr fun e => d (Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) (Nat.add_right_cancel e))

def special : Finset ℕ := {0,13,449,524,2164,14969,51334}

theorem lift_boundary {n m k : ℕ} (ho : Odd k) (hk : 1 < k)
    (he : 8*m+1 = k^4*(8*n+1)) (h : n ∈ exceptions) (hbad : n ∉ special) :
    1 < a m := by
  have h₀ : ∃ x u v, 0 < v ∧ (∃ z : ℕ, x^4+0*(0+1)/2+z^2 = n ∨
      x^4+0*(0+1)/2+8*z^2 = n) ∧ P n u v := by
    simp [exceptions] at h
    simp [special] at hbad
    have hh : n = 1 ∨ n = 9 ∨ n = 89 ∨ n = 1049 := by omega
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨1,0,1,by decide,⟨0,.inl rfl⟩,by decide,0,.inl rfl⟩
    · exact ⟨0,0,1,by decide,⟨3,.inl rfl⟩,by decide,1,.inr rfl⟩
    · exact ⟨3,2,1,by decide,⟨1,.inr rfl⟩,by decide,3,.inr rfl⟩
    · exact ⟨3,5,16,by decide,⟨11,.inr rfl⟩,by decide,6,.inr rfl⟩
  obtain ⟨x,u,v,hv,hx,hu⟩ := h₀
  refine (two_iff m).mp ⟨_,_,_,_,lift_pair ho he (.inr hk) hx, lift_pair ho he (.inl hv) hu.2, .inr ?_⟩
  intro h'
  have h'' := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k) 2) (Nat.add_right_cancel h')
  omega

theorem split_fourth {m k : ℕ} (hk : 1 < k) (hd : k^4 ∣ 8*m+1) :
    Odd k ∧ ∃ n < m, 8*m+1 = k^4*(8*n+1) := by
  obtain ⟨r,hr⟩ := hd
  have he : ¬2 ∣ k := by
    intro h
    have := dvd_mul_of_dvd_left (dvd_pow h (show 4 ≠ 0 by decide)) r
    omega
  have h₁ := square_cases k
  have h₂ : k^4%8 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,Nat.pow_mod]; simp [show k^2%8=1 by omega]
  have h₃ : (k^4*r)%8 = 1 := by omega
  rw [Nat.mul_mod,h₂,one_mul] at h₃
  have h₄ : 1 < k^4 := lt_of_lt_of_le hk (Nat.le_self_pow (by decide) _)
  have h₅ : r < k^4*r := by nlinarith [show 0 < r by omega]
  refine ⟨Nat.odd_iff.mpr (by omega),r/8,by omega,?_⟩
  rw [show 8*(r/8)+1 = r by omega,hr]

def FourthFree (m : ℕ) := ∀ k : ℕ, 1 < k → ¬ k^4 ∣ m

theorem fourth_check {d : ℕ} (h : d ∈ special) : FourthFree (8*d+1) := by
  have test : ∀ n : Fin 7, ∀ k : Fin 26, 1 < k.val →
      ¬ k.val^4 ∣ 8*([0,13,449,524,2164,14969,51334] : List ℕ)[n.val]!+1 := by
    decide +kernel
  intro k hk hd
  simp only [special,Finset.mem_insert,Finset.mem_singleton] at h
  have hk' : k < 26 := by
    by_contra! hh
    have h₁ := Nat.pow_le_pow_left hh 4
    have h₂ := Nat.le_of_dvd (by omega : 0 < 8*d+1) hd
    omega
  let j : Fin 26 := ⟨k,hk'⟩
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test 0 j hk hd
  · exact test 1 j hk hd
  · exact test 2 j hk hd
  · exact test 3 j hk hd
  · exact test 4 j hk hd
  · exact test 5 j hk hd
  · exact test 6 j hk hd

theorem least_failure {m : ℕ} (hm : ¬ GoalAt m)
    (ih : ∀ n < m, 0 < n → GoalAt n) :
    FourthFree (8*m+1) ∨ ∃ p d : ℕ, p.Prime ∧ Odd p ∧ d ∈ special ∧
      8*m+1 = p^4*(8*d+1) := by
  by_cases h : FourthFree (8*m+1)
  · exact .inl h
  unfold FourthFree at h
  push Not at h
  obtain ⟨k,hk,hd⟩ := h
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hpd := dvd_trans (pow_dvd_pow_of_dvd hpk 4) hd
  obtain ⟨ho,n,hn,he⟩ := split_fourth hp.one_lt hpd
  refine .inr ⟨p,n,hp,ho,?_,he⟩
  by_contra hbad
  have hn₀ : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this,special] at hbad
  obtain ⟨hn₁,hn₂⟩ := ih n hn hn₀
  have ha : 1 < a m := by
    by_cases e : a n = 1
    · exact lift_boundary ho hp.one_lt he (hn₂ e) hbad
    exact lift_two ho he (by have := hn₁ hn₀; omega)
  exact hm ⟨fun _ => by omega, fun _ => by omega⟩

def denom (t : ℕ) : ℕ := 1+8*t^2

def realPart (a b t : ℕ) := (8*t^2-1)*a-16*t*b

def imagPart (a b t : ℕ) := (8*t^2-1)*b+2*t*a

theorem real_pos {a b t : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) :
    3 ≤ realPart a b t ∧ realPart a b t + 16*t*b + a = 8*t^2*a := by
  have ht' : 1 ≤ 8*t^2 := by nlinarith
  have hx : 3 + 16*t*b ≤ (8*t^2-1)*a := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ ha)
    have : 4 + 16*t*b ≤ 8*t^2 := by nlinarith
    omega
  have h : (8*t^2-1)*a+a = 8*t^2*a := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel ht']
  unfold realPart
  omega

theorem rotate_eq {a b t : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) :
    realPart a b t ^ 2 + 8*imagPart a b t ^ 2 = denom t ^ 2 * (a^2+8*b^2) := by
  have hu := (real_pos ha ht).2
  have hv : imagPart a b t + b = 8*t^2*b + 2*t*a := by
    unfold imagPart
    rw [add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by nlinarith : 1 ≤ 8*t^2)]
  unfold denom
  zify at hu hv ⊢
  linear_combination (realPart a b t + 8*t^2*a-16*t*b-a)*hu +
    8*(imagPart a b t + 8*t^2*b + 2*t*a - b)*hv

theorem rotate_lt {a b t s : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) (hs : t < s) :
    realPart a b t * denom s < realPart a b s * denom t := by
  have hu := (real_pos ha ht).2
  have hv := (real_pos (a := a) (b := b) (t := s) ha (by omega)).2
  have eq : realPart a b s * denom t + 16*s*b + 16*t*(a*(s+t)+8*b*s*t) =
      realPart a b t * denom s + 16*t*b + 16*s*(a*(s+t)+8*b*s*t) := by
    unfold denom
    linear_combination (1+8*t^2)*hv - (1+8*s^2)*hu
  have h : b < a*(s+t)+8*b*s*t := by
    have := Nat.le_mul_of_pos_left (s+t) ha
    omega
  nlinarith only [eq, mul_lt_mul_of_pos_left h (Nat.sub_pos_of_lt hs),
    Nat.sub_add_cancel hs.le, show s*b = (s-t)*b + t*b by rw [← add_mul,Nat.sub_add_cancel hs.le],
    show s*(a*(s+t)+8*b*s*t) = (s-t)*(a*(s+t)+8*b*s*t)+t*(a*(s+t)+8*b*s*t) by
      rw [← add_mul,Nat.sub_add_cancel hs.le]]

theorem wheel_family {J a b : ℕ} (hJ : 0 < J) (ha : 0 < a) (L : ℕ) :
    ∃ K : ℕ, K ≡ 1 [MOD 8*J] ∧ ∃ U V : Fin L → ℕ, StrictMono U ∧
      ∀ i, 3 ≤ U i ∧ U i ^ 2 + 8*V i ^ 2 = K^2*(a^2+8*b^2) := by
  let t : Fin L → ℕ := fun i => J*(4*b+4+i.val)
  have ht (i : Fin L) : 4*b+3 < t i := by
    unfold t
    have := Nat.le_mul_of_pos_left (4*b+4+i.val) hJ
    omega
  let K := ∏ i : Fin L, denom (t i)
  have hk : 0 < K := Finset.prod_pos fun i _ => by unfold denom; omega
  have hd (i : Fin L) : denom (t i) ∣ K :=
    Finset.dvd_prod_of_mem (fun j => denom (t j)) (Finset.mem_univ i)
  let c (i : Fin L) := K / denom (t i)
  have hc (i : Fin L) : c i * denom (t i) = K := Nat.div_mul_cancel (hd i)
  have hc' (i : Fin L) : 0 < c i := Nat.pos_of_mul_pos_right ((hc i).symm ▸ hk : 0 < c i * denom (t i))
  refine ⟨K,?_,fun i => c i * realPart a b (t i),fun i => c i * imagPart a b (t i),?_,?_⟩
  · have h : ∀ i ∈ (Finset.univ : Finset (Fin L)), denom (t i) ≡ 1 [MOD 8*J] := by
      intro i _
      symm
      apply (Nat.modEq_iff_dvd' (show 1 ≤ denom (t i) by unfold denom; omega)).mpr
      rw [denom,Nat.add_sub_cancel_left]
      exact mul_dvd_mul_left 8 (dvd_pow (show J ∣ t i from dvd_mul_right _ _) (by decide))
    simpa only [Finset.prod_const_one] using Nat.ModEq.prod h
  · intro i j hij
    have hs : t i < t j := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hij _) hJ
    have e := Nat.mul_lt_mul_of_pos_left (rotate_lt ha (ht i) hs) hk
    apply Nat.lt_of_mul_lt_mul_right (a := denom (t i)*denom (t j))
    dsimp only
    calc
      _ = K * (realPart a b (t i)*denom (t j)) := by rw [← hc i]; ring
      _ < K * (realPart a b (t j)*denom (t i)) := e
      _ = _ := by rw [← hc j]; ring
  · intro i
    dsimp only
    refine ⟨le_trans (real_pos ha (ht i)).1 (Nat.le_mul_of_pos_left _ (hc' i)),?_⟩
    rw [← hc i,mul_pow,mul_pow,mul_pow]
    linear_combination (c i)^2 * rotate_eq ha (ht i)

theorem choose_residue (J r : ℕ) (hJ : 0 < J) :
    ∃ x w : ℕ, w.Coprime (8*J) ∧ 8*x^4+w ≡ 8*r+1 [MOD 8*J] := by
  let A := ((8*J).primeFactors.filter fun p => ¬p ∣ 8*r+1)
  let x := ∏ p ∈ A, p
  let w := 8*(J-1)*x^4+(8*r+1)
  have he : 8*x^4+w = 8*r+1+(8*J)*x^4 := by
    have h : 8*(J-1)+8 = 8*J := by omega
    unfold w
    linear_combination (x^4)*h
  have he' : 8*x^4+w ≡ 8*r+1 [MOD 8*J] := by rw [he]; simp [Nat.ModEq]
  refine ⟨x,w,?_,he'⟩
  apply Nat.coprime_of_dvd
  intro p hp hd hd'
  have hf : p ∈ (8*J).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩
  by_cases h₁ : p ∣ 8*r+1
  · have h₂ := (he'.dvd_iff hd').mpr h₁
    have h₃ := (Nat.dvd_add_left hd).mp h₂
    have hxp : p ∣ x := by
      rcases hp.dvd_mul.mp h₃ with h|h
      · have := h₁
        exact False.elim (hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h r)).mp this))
      · exact hp.dvd_of_dvd_pow h
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (S := A) (fun q => q)).mp hxp
    obtain ⟨hq',hq''⟩ := Finset.mem_filter.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq')).mp hpq
    exact hq'' (heq ▸ h₁)
  · have hxp : p ∣ x := Finset.dvd_prod_of_mem (fun i => i) (Finset.mem_filter.mpr ⟨hf,h₁⟩)
    exact h₁ ((he'.dvd_iff hd').mp (dvd_add (dvd_mul_of_dvd_right (dvd_pow hxp (by decide)) _) hd))

theorem prime_base (J r : ℕ) (hJ : 0 < J) :
    ∃ x u v : ℕ, 0 < u ∧ 8*x^4+(u^2+8*v^2) ≡ 8*r+1 [MOD 8*J] := by
  obtain ⟨x,w,hc,he⟩ := choose_residue J r hJ
  obtain ⟨p,_,hp,hp'⟩ := Nat.forall_exists_prime_gt_and_modEq 1 (by omega : 8*J ≠ 0) hc
  have h : 8*x^4+p ≡ 8*r+1 [MOD 8*J] := (hp'.add_left _).trans he
  have h8 : p%8 = 1 := by
    have hh := h.of_dvd (dvd_mul_right 8 J)
    unfold Nat.ModEq at hh
    omega
  obtain ⟨u,b,hb⟩ := prime_norm hp (.inl h8)
  have h₁ := square_cases u
  have h₂ := square_cases b
  have h₃ : p = u^2+8*(b/2)^2 := by nlinarith [show 2*(b/2) = b by omega]
  exact ⟨x,u,b/2,by omega,by rwa [← h₃]⟩

theorem unbounded_progression (J r L : ℕ) (hJ : 0 < J) :
    ∃ n : ℕ, n ≡ r [MOD J] ∧ L ≤ a n := by
  obtain ⟨x,u,v,hu,he⟩ := prime_base J r hJ
  obtain ⟨K,hk,U,V,hmono,hf⟩ := wheel_family hJ hu L
  let M := 8*x^4 + K^2*(u^2+8*v^2)
  have hm : M ≡ 8*r+1 [MOD 8*J] := by
    have h := ((hk.pow 2).mul_right (u^2+8*v^2)).add_left (8*x^4)
    simp only [one_pow,one_mul] at h
    exact h.trans he
  have h₈ : M%8 = 1 := by
    have h := hm.of_dvd (dvd_mul_right 8 J)
    unfold Nat.ModEq at h
    omega
  let n := M/8
  have hn : 8*n+1 = M := by unfold n; omega
  refine ⟨n,?_,?_⟩
  · rw [← hn] at hm
    exact Nat.ModEq.mul_left_cancel' (by decide : 8 ≠ 0) (Nat.ModEq.add_right_cancel' _ hm)
  have hp (i : Fin L) : 8*n+1 = 8*x^4+(U i)^2+8*(V i)^2 := by
    rw [hn,add_assoc,(hf i).2]
  have hodd (i : Fin L) : Odd (U i) := by
    have := hp i
    have := square_cases (U i)
    rw [Nat.odd_iff]
    omega
  let f : Fin L → ℕ × ℕ := fun i => (x,U i/2)
  have hi : Function.Injective f := by
    intro i j hij
    have h : U i/2 = U j/2 := congrArg Prod.snd hij
    have := Nat.odd_iff.mp (hodd i)
    have := Nat.odd_iff.mp (hodd j)
    exact hmono.injective (by omega)
  have hs : Set.range f ⊆ {p : ℕ × ℕ | P n p.1 p.2} := by
    rintro _ ⟨i,rfl⟩
    exact p_of_odd (hodd i) (hf i).1 (hp i)
  simpa only [Set.ncard_range_of_injective hi,Nat.card_fin,a] using
    Set.ncard_le_ncard hs (finitePairs n)

namespace Count
open Finset Matrix

theorem det_dvd {d c : ℕ} (v : Fin 5 → ℕ) (hv : ∀ i, v i ^ 4 ≡ c [MOD d]) :
    (d:ℤ) ∣ (vandermonde (fun i => (v i : ℤ))).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let M := vandermonde (fun i => (v i : ZMod d))
  have h₁ : M.det = 0 := by
    rw [← det_updateCol_add_smul_self M (show (4 : Fin 5) ≠ 0 by decide) (1-(c:ZMod d))]
    apply det_zero_of_column_eq (show (4 : Fin 5) ≠ 0 by decide)
    intro i
    have h : (v i : ZMod d)^4 = c := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv i)
    simp [M,vandermonde_apply,h]
  rw [det_vandermonde]
  unfold M at h₁
  rw [det_vandermonde] at h₁
  simpa only [Int.cast_prod,Int.cast_sub,Int.cast_natCast] using h₁

theorem det_lt {L k : ℕ} (hl : 0 < L) (v : Fin 5 → ℕ) (hv : ∀ i, v i / L = k) :
    |(vandermonde (fun i => (v i : ℤ))).det| < (L:ℤ)^10 := by
  have hr (i : Fin 5) : k*L ≤ v i ∧ v i < k*L+L := by
    have h := Nat.mod_add_div (v i) L
    have hh := Nat.mod_lt (v i) hl
    rw [hv,mul_comm] at h
    omega
  rw [det_vandermonde,abs_prod]
  have h₁ (i j : Fin 5) : |(v j:ℤ)-v i| ≤ (L:ℤ)-1 := by
    have := hr i
    have := hr j
    rw [abs_le]
    omega
  calc
    _ ≤ ∏ i : Fin 5, ((L:ℤ)-1)^(Ioi i).card := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_prod,← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => h₁ i j)
    _ = ((L:ℤ)-1)^10 := by
      rw [prod_pow_eq_pow_sum, show (∑ i : Fin 5, (Ioi i).card) = 10 by decide]
    _ < _ := by gcongr <;> omega

theorem root_block {L d c k : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x/L = k ∧ x^4 ≡ c [MOD d]) : s.card ≤ 4 := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  let v : Fin 5 ↪o ℕ := t.orderEmbOfFin ht'
  have hv (i : Fin 5) := hs (v i) (ht (orderEmbOfFin_mem t ht' i))
  have h₁ := det_dvd (c := c) (d := d) v (fun i => (hv i).2)
  have h₂ := det_lt (k := k) hl v (fun i => (hv i).1)
  have h₃ : (vandermonde (fun i => (v i : ℤ))).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (fun i j he => v.injective (by exact_mod_cast he))
  have h₄ := Int.le_of_dvd (abs_pos.mpr h₃) ((dvd_abs _ _).mpr h₁)
  exact (not_lt_of_ge h₄) (lt_of_lt_of_le h₂ (by exact_mod_cast hd))

theorem roots {L R d c : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) :
    #{x ∈ range (R*L) | x^4 ≡ c [MOD d]} ≤ 4*R := by
  let s := {x ∈ range (R*L) | x^4 ≡ c [MOD d]}
  have h : ∀ x ∈ s, x/L ∈ range R :=
    fun _ hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr (mem_range.mp (mem_filter.mp hx).1))
  conv_rhs => rw [← card_range R]
  apply card_le_mul_card_image_of_maps_to (f := fun x => x/L) (s := s) h
  intro k _
  exact root_block (k := k) (c := c) hl hd (fun x hx =>
    ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩)

abbrev Pt := ℕ × ℕ × ℕ
abbrev Collision := Pt × Pt

def X (p : Pt) := p.1
def Y (p : Pt) := p.2.1
def Z (p : Pt) := p.2.2

def F (Q : ℕ) (p : Pt) :=
  (X p)^4 + 1 + 9*(2*(3*Q+Y p)^2+(3*Q+Y p)+(Z p+1)^2)

def dy (c : Collision) : ℤ := Y c.1 - (Y c.2:ℤ)
def dz (c : Collision) : ℤ := Z c.1 - (Z c.2:ℤ)
def g (c : Collision) : ℕ := (dy c).natAbs.gcd (dz c).natAbs

def box (H Q : ℕ) : Finset Pt := range H ×ˢ range Q ×ˢ range Q
def collisions (H Q : ℕ) : Finset Collision :=
  ((box H Q) ×ˢ (box H Q)).filter fun c => F Q c.1 = F Q c.2

theorem mem_box {H Q : ℕ} {p : Pt} : p ∈ box H Q ↔ X p < H ∧ Y p < Q ∧ Z p < Q := by
  simp [box,X,Y,Z]

theorem col_mem {c : Collision} {H Q : ℕ} (h : c ∈ collisions H Q) :
    (X c.1 < H ∧ Y c.1 < Q ∧ Z c.1 < Q) ∧
    (X c.2 < H ∧ Y c.2 < Q ∧ Z c.2 < Q) ∧ F Q c.1 = F Q c.2 := by
  simpa only [collisions,mem_filter,mem_product,mem_box,and_assoc] using h

theorem col_eq {c : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) :
    (X c.2 : ℤ)^4 - (X c.1 : ℤ)^4 =
      9*(dy c*(12*Q+2*(Y c.1:ℤ)+2*Y c.2+1) + dz c*((Z c.1:ℤ)+Z c.2+2)) := by
  unfold F at he
  unfold dy dz
  zify at he
  linear_combination -he

theorem col_residue {c : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) :
    (X c.1)^4 ≡ (X c.2)^4 [MOD g c] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [col_eq he]
  exact dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_left (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))) _)
    (dvd_mul_of_dvd_left (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))) _)) _

theorem parallel {c b : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) (hf : F Q b.1 = F Q b.2)
    (hx : X c.1 = X b.1) (hx' : X c.2 = X b.2) (hy : dy c = dy b) (hz : dz c = dz b) :
    dy c * (2*(Y c.1:ℤ) - 2*Y b.1) = -dz c * ((Z c.1:ℤ)-Z b.1) := by
  have e := col_eq he
  have f := col_eq hf
  rw [← hx,← hx',← hy,← hz] at f
  apply mul_left_cancel₀ (by decide : (18:ℤ) ≠ 0)
  unfold dy at hy
  unfold dz at hz
  linear_combination f - e + 18*dy c*hy + 9*dz c*hz

def U (c : Collision) := (dy c).natAbs / g c
def V (c : Collision) := (dz c).natAbs / g c

theorem gu (c : Collision) : g c * U c = (dy c).natAbs :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
theorem gv (c : Collision) : g c * V c = (dz c).natAbs :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem line_step {c b : Collision} (hg : 0 < g c)
    (e : dy c * (2*(Y c.1:ℤ) - 2*Y b.1) = -dz c * ((Z c.1:ℤ)-Z b.1)) :
    U c ∣ ((Z c.1:ℤ)-Z b.1).natAbs ∧ V c ∣ (2*(Y c.1:ℤ)-2*Y b.1).natAbs := by
  have hd := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_neg,← gu,← gv,mul_assoc,mul_assoc] at hd
  have h := Nat.eq_of_mul_eq_mul_left hg hd
  have hc : (U c).Coprime (V c) := Nat.coprime_div_gcd_div_gcd hg
  exact ⟨hc.dvd_of_dvd_mul_left ⟨_,h.symm⟩,hc.symm.dvd_of_dvd_mul_left ⟨_,h⟩⟩

theorem equal_of_steps {p i j : ℕ} (hp : 0 < p) (h : i/p = j/p)
    (hd : p ∣ ((i:ℤ)-j).natAbs) : i = j := by
  have h₁ := Nat.div_mul_le_self i p
  have h₂ := Nat.div_mul_le_self j p
  have h₃ := Nat.lt_div_mul_add (a := i) hp
  have h₄ := Nat.lt_div_mul_add (a := j) hp
  rw [h] at h₁ h₃
  by_contra he
  have := Nat.le_of_dvd (by omega : 0 < ((i:ℤ)-j).natAbs) hd
  omega

def pack (u v z : ℕ) := v + (z/u)*(u+1)

theorem unpack {u v w i j : ℕ} (hv : v ≤ u) (hw : w ≤ u)
    (h : pack u v i = pack u w j) : v = w ∧ i/u = j/u := by
  have h₁ := congrArg (fun z => z%(u+1)) h
  simp only [pack,Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)] at h₁
  subst w
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_left_cancel h)⟩

theorem pack_bound {u v z Q : ℕ} (hv : v < Q) (hz : z < 2*Q) : pack u v z < 5*Q := by
  unfold pack
  rw [Nat.mul_succ]
  have := Nat.div_mul_le_self z u
  have := Nat.div_le_self z u
  omega

def lineCode (c : Collision) : Bool × Bool × Bool × ℕ × ℕ :=
  (decide (0 ≤ dy c), decide (0 ≤ dz c), decide (V c ≤ U c),
    if V c ≤ U c then (U c,pack (U c) (V c) (Z c.1))
    else (V c,pack (V c) (U c) (2*Y c.1)))

def lineSpace (T Q : ℕ) :=
  (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range T ×ˢ range (5*Q)

theorem diff_lt {H Q : ℕ} {c : Collision} (h : c ∈ collisions H Q) :
    (dy c).natAbs < Q ∧ (dz c).natAbs < Q := by
  obtain ⟨⟨_,h₁,h₂⟩,⟨_,h₃,h₄⟩,_⟩ := col_mem h
  unfold dy dz
  omega

theorem g_lt {H Q : ℕ} {c : Collision} (h : c ∈ collisions H Q) : g c < Q := by
  obtain ⟨h₁,h₂⟩ := diff_lt h
  by_cases hy : (dy c).natAbs = 0
  · simpa [g,hy] using h₂
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.gcd_dvd_left ..)) h₁

theorem line_mem {H Q T D : ℕ} {c : Collision} (h : c ∈ collisions H Q)
    (hd : D ≤ g c) (he : D*T = Q) : lineCode c ∈ lineSpace T Q := by
  obtain ⟨h₁,h₂⟩ := diff_lt h
  have hu : U c < T := by
    by_contra! hh
    have := Nat.mul_le_mul hd hh
    rw [gu,he] at this
    omega
  have hv : V c < T := by
    by_contra! hh
    have := Nat.mul_le_mul hd hh
    rw [gv,he] at this
    omega
  have hu' : U c < Q := lt_of_le_of_lt (Nat.div_le_self ..) h₁
  have hv' : V c < Q := lt_of_le_of_lt (Nat.div_le_self ..) h₂
  obtain ⟨⟨_,hy,hz⟩,_⟩ := col_mem h
  simp only [lineCode,lineSpace,mem_product,mem_univ,true_and]
  split
  · exact ⟨mem_range.mpr hu,mem_range.mpr (pack_bound hv' (by omega))⟩
  · exact ⟨mem_range.mpr hv,mem_range.mpr (pack_bound hu' (by omega))⟩

theorem decode {c b : Collision} (he : lineCode c = lineCode b) (hg : g c = g b)
    (hp : 0 < g c) :
    dy c = dy b ∧ dz c = dz b ∧
    ((0 < U c ∧ Z c.1/U c = Z b.1/U c) ∨
     (0 < V c ∧ 2*Y c.1/V c = 2*Y b.1/V c)) := by
  simp only [lineCode,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hy,hz,ht,he⟩ := he
  have sign : ∀ i j : ℤ, (0 ≤ i ↔ 0 ≤ j) → i.natAbs = j.natAbs → i = j :=
    fun i j h e => by omega
  have hd (hu : U c = U b) (hv : V c = V b) : dy c = dy b ∧ dz c = dz b :=
    ⟨sign _ _ hy (by rw [← gu,← gu,hg,hu]),sign _ _ hz (by rw [← gv,← gv,hg,hv])⟩
  by_cases h : V c ≤ U c
  · rw [if_pos h,if_pos (ht.mp h),Prod.mk.injEq] at he
    have hu := he.1
    have he' := he.2
    rw [← hu] at he'
    obtain ⟨hv,hz'⟩ := unpack h (hu.symm ▸ ht.mp h) he'
    have h0 : 0 < U c := by
      by_contra! h₀
      have h1 := gu c
      have h2 := gv c
      rw [show U c = 0 by omega,mul_zero] at h1
      rw [show V c = 0 by omega,mul_zero] at h2
      simp [g,← h1,← h2] at hp
    exact ⟨(hd hu hv).1,(hd hu hv).2,.inl ⟨h0,hz'⟩⟩
  · have h' : ¬ V b ≤ U b := mt ht.mpr h
    rw [if_neg h,if_neg h',Prod.mk.injEq] at he
    have hv := he.1
    have he' := he.2
    rw [← hv] at he'
    obtain ⟨hu,hy'⟩ := unpack (by omega : U c ≤ V c) (by omega : U b ≤ V c) he'
    exact ⟨(hd hu hv).1,(hd hu hv).2,.inr ⟨by omega,hy'⟩⟩

theorem line_injective {c b : Collision} {Q : ℕ}
    (he : F Q c.1 = F Q c.2) (hf : F Q b.1 = F Q b.2)
    (hx : X c.1 = X b.1) (hx' : X c.2 = X b.2)
    (hg : g c = g b) (hp : 0 < g c) (h : lineCode c = lineCode b) : c = b := by
  obtain ⟨hy,hz,ht⟩ := decode h hg hp
  have e := parallel he hf hx hx' hy hz
  obtain ⟨h₁,h₂⟩ := line_step hp e
  have eq : Y c.1 = Y b.1 ∧ Z c.1 = Z b.1 := by
    rcases ht with ⟨hu,ht⟩ | ⟨hv,ht⟩
    · have hz' := equal_of_steps hu ht h₁
      have hy' : dy c ≠ 0 := Int.natAbs_pos.mp (by rw [← gu]; exact Nat.mul_pos hp hu)
      rw [hz',sub_self,mul_zero,mul_eq_zero] at e
      have := e.resolve_left hy'
      omega
    · have hy' := equal_of_steps hv ht (by push_cast; exact h₂)
      have hz' : -dz c ≠ 0 := neg_ne_zero.mpr (Int.natAbs_pos.mp
        (by rw [← gv]; exact Nat.mul_pos hp hv))
      rw [show Y c.1 = Y b.1 by omega,sub_self,mul_zero,eq_comm,mul_eq_zero] at e
      have := e.resolve_left hz'
      omega
  unfold dy at hy
  unfold dz at hz
  exact Prod.ext (Prod.ext hx (Prod.ext eq.1 eq.2)) (Prod.ext hx'
    (Prod.ext (show Y c.2 = Y b.2 by omega) (show Z c.2 = Z b.2 by omega)))

theorem count_one {H Q T D d R L : ℕ} (hD : 0 < D) (hd : D ≤ d) (hL : 0 < L)
    (he : D*T = Q) (hh : R*L = H) (hpow : L^10 ≤ D)
    {s : Finset Collision} (hs : ∀ c ∈ s, c ∈ collisions H Q ∧ g c = d) :
    s.card ≤ (40*T*Q)*(4*R)*H := by
  rw [← card_range H]
  apply card_le_mul_card_image_of_maps_to (f := fun c => X c.2)
  · intro c hc
    exact mem_range.mpr (col_mem (hs c hc).1).2.1.1
  intro x' _
  have hr := roots (R := R) (c := x'^4) hL (hpow.trans hd)
  apply le_trans _ (Nat.mul_le_mul_left (40*T*Q) hr)
  apply card_le_mul_card_image_of_maps_to (f := fun c => X c.1)
  · intro c hc
    obtain ⟨hc,hx⟩ := mem_filter.mp hc
    obtain ⟨hm,hg⟩ := hs c hc
    have h := col_mem hm
    exact mem_filter.mpr ⟨mem_range.mpr (hh.symm ▸ h.1.1),by
      rw [← hx,← hg]; exact col_residue h.2.2⟩
  intro x _
  have hcard : (lineSpace T Q).card = 40*T*Q := by
    simp [lineSpace]
    ring
  rw [← hcard]
  apply card_le_card_of_injOn lineCode
  · intro c hc
    have h := hs c (mem_filter.mp (mem_filter.mp hc).1).1
    exact line_mem h.1 (h.2.symm ▸ hd) he
  · intro c hc b hb e
    obtain ⟨hc,hx⟩ := mem_filter.mp hc
    obtain ⟨hc,hx'⟩ := mem_filter.mp hc
    obtain ⟨hb,hz⟩ := mem_filter.mp hb
    obtain ⟨hb,hz'⟩ := mem_filter.mp hb
    obtain ⟨hm,hg⟩ := hs c hc
    obtain ⟨hn,hg'⟩ := hs b hb
    exact line_injective (col_mem hm).2.2 (col_mem hn).2.2 (hx.trans hz.symm)
      (hx'.trans hz'.symm) (hg.trans hg'.symm) (by omega) e

def block (H Q D : ℕ) := {c ∈ collisions H Q | D ≤ g c ∧ g c < D*1024}

theorem block_card {H Q T D R L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (he : D*T = Q) (hh : R*L = H) (hpow : L^10 ≤ D) :
    (block H Q D).card ≤ 163840 * R * Q^2 * H := by
  have h : (block H Q D).card ≤ ((40*T*Q)*(4*R)*H) * (range (D*1024)).card := by
    apply card_le_mul_card_image_of_maps_to (f := g)
    · exact fun c hc => mem_range.mpr (mem_filter.mp hc).2.2
    intro d _
    by_cases hd : D ≤ d
    · apply count_one hD hd hL he hh hpow
      intro c hc
      exact ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
    · have hem : {c ∈ block H Q D | g c = d} = ∅ := by
        ext c
        simp [block]
        omega
      simp [hem]
  rw [card_range] at h
  rw [← he] at h ⊢
  convert h using 1
  ring

theorem count_scale {h j : ℕ} (hj : j ≤ h) :
    (block (2^h) (2^(2*h)) (1024^j)).card ≤
      163840 * 2^(h-j) * (2^(2*h))^2 * 2^h := by
  have h₁ : (1024:ℕ)^j = 2^(10*j) := by rw [pow_mul]; rfl
  by_cases hj' : 10*j ≤ 2*h
  · refine block_card (T := 2^(2*h-10*j)) (L := 2^j) (by positivity) (by positivity) ?_
      (Nat.pow_sub_mul_pow 2 hj) ?_
    · rw [h₁,mul_comm,Nat.pow_sub_mul_pow _ hj']
    · rw [h₁,mul_comm 10,pow_mul]
  · have hem : block (2^h) (2^(2*h)) (1024^j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨h,hg,_⟩ := mem_filter.mp hc
      exact (g_lt h).not_ge (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (le_of_lt (lt_of_not_ge hj'))) (h₁ ▸ hg))
    simp [hem]

theorem sum_scale (h : ℕ) : (∑ j ∈ range (h+1), 2^(h-j) : ℕ) ≤ 2*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ]
    omega

theorem collision_bound (h : ℕ) :
    (collisions (2^h) (2^(2*h))).card ≤ 327681*(2^h)^6 := by
  let H : ℕ := 2^h
  let Q : ℕ := 2^(2*h)
  let b (j : ℕ) := block H Q (1024^j)
  have hq : Q = H^2 := by unfold Q H; rw [mul_comm,pow_mul]
  have hc : collisions H Q ⊆ ((box H Q).image (fun p => (p,p))) ∪
      ((range (h+1)).biUnion b) := by
    intro c hc
    rw [mem_union]
    by_cases hz : g c = 0
    · left
      obtain ⟨hy,hz⟩ := Nat.gcd_eq_zero_iff.mp hz
      rw [Int.natAbs_eq_zero] at hy hz
      have he := col_eq (col_mem hc).2.2
      rw [hy,hz,zero_mul,zero_mul,add_zero,mul_zero,sub_eq_zero] at he
      have hx : X c.2 = X c.1 := Nat.pow_left_injective (by decide : 4 ≠ 0) (by exact_mod_cast he)
      unfold dy at hy
      unfold dz at hz
      have h : c.1 = c.2 := Prod.ext hx.symm (Prod.ext (show Y c.1 = Y c.2 by omega)
        (show Z c.1 = Z c.2 by omega))
      exact mem_image.mpr ⟨c.1,(mem_product.mp (mem_filter.mp hc).1).1,Prod.ext rfl h⟩
    · right
      have hsm : Q ≤ 1024^(h+1) := by
        change 2^(2*h) ≤ _
        rw [pow_mul]
        exact le_trans (Nat.pow_le_pow_left (by decide : 2^2 ≤ 1024) h)
          (Nat.pow_le_pow_right (by decide) (by omega))
      refine mem_biUnion.mpr ⟨Nat.log 1024 (g c),
        mem_range.mpr (Nat.log_lt_of_lt_pow hz (lt_of_lt_of_le (g_lt hc) hsm)),?_⟩
      exact mem_filter.mpr ⟨hc,Nat.pow_log_le_self _ hz,by
        simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 1024) (g c)⟩
  have hdiag : ((box H Q).image (fun p => (p,p))).card ≤ H*Q^2 :=
    le_trans card_image_le (by simp [box,sq])
  have hb : ((range (h+1)).biUnion b).card ≤ 163840*(2*H)*Q^2*H := by
    apply le_trans card_biUnion_le
    apply le_trans (Finset.sum_le_sum (fun j hj => count_scale (Nat.le_of_lt_succ (mem_range.mp hj))))
    rw [← sum_mul,← sum_mul,← Finset.mul_sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_scale h)))
  apply le_trans (card_le_card hc)
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add hdiag hb)
  change H*Q^2 + 163840*(2*H)*Q^2*H ≤ 327681*H^6
  rw [hq]
  have hH : 1 ≤ H := by unfold H; exact Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.pow_le_pow_right hH (show 5 ≤ 6 by decide)]

def mass (H Q n : ℕ) := #{p ∈ box H Q | F Q p = n}

theorem mass_sum (H Q : ℕ) (A : Finset ℕ) (ha : ∀ p ∈ box H Q, F Q p ∈ A) :
    ∑ n ∈ A, mass H Q n = H*Q^2 := by
  unfold mass
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem ha]
  simp [box,sq]

theorem mass_sq (H Q : ℕ) (A : Finset ℕ) :
    ∑ n ∈ A, (mass H Q n)^2 ≤ (collisions H Q).card := by
  have h (n : ℕ) : (mass H Q n)^2 = #{c ∈ collisions H Q | F Q c.1 = n} := by
    rw [mass,sq,← card_product]
    congr 1
    ext c
    simp only [mem_product,mem_filter,collisions]
    grind
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem mass_le (H Q n : ℕ) : mass H Q n ≤ a n := by
  let s := {p ∈ box H Q | F Q p = n}
  let f (p : Pt) := (X p,6*(3*Q+Y p)+1)
  have hi : Set.InjOn f s := by
    intro p hp r hr e
    have hx : X p = X r := (Prod.mk.inj e).1
    have hy : 6*(3*Q+Y p)+1 = 6*(3*Q+Y r)+1 := (Prod.mk.inj e).2
    have hy' : Y p = Y r := by omega
    have eq := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
    unfold F at eq
    rw [hx,hy'] at eq
    have hz : (Z p+1)^2 = (Z r+1)^2 := by omega
    have hz' := Nat.pow_left_injective (by decide : 2 ≠ 0) hz
    exact Prod.ext hx (Prod.ext hy' (show Z p = Z r by omega))
  have hs : ↑(s.image f) ⊆ {p : ℕ × ℕ | P n p.1 p.2} := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    have he := (mem_filter.mp hr).2
    change P n (X r) (6*(3*Q+Y r)+1)
    refine ⟨by omega,3*(Z r+1),.inl ?_⟩
    have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (6*(3*Q+Y r)+1))
    unfold F at he
    nlinarith
  have h := Set.ncard_le_ncard hs (finitePairs n)
  rw [Set.ncard_coe_finset,card_image_of_injOn hi] at h
  exact h

theorem box_bound {H Q : ℕ} (hq : Q = H^2) {p : Pt} (hp : p ∈ box H Q) :
    H^4 ≤ F Q p ∧ F Q p < 400*H^4 := by
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hp
  have h₁ : (3*Q)^2 ≤ (3*Q+Y p)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : (3*Q+Y p)^2 ≤ (4*Q)^2 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (Z p+1)^2 ≤ Q^2 := Nat.pow_le_pow_left (by omega) _
  have h₄ : (X p)^4 ≤ H^4 := Nat.pow_le_pow_left hx.le _
  have h₅ : H^4 = Q^2 := by rw [hq];ring
  have h₆ := Nat.le_self_pow (n := 2) (by decide) Q
  unfold F
  constructor <;> nlinarith [Nat.zero_le ((X p)^4),Nat.zero_le (Y p),Nat.zero_le ((Z p+1)^2)]

theorem density (h : ℕ) :
    (2^h)^4 ≤ 1310724 * #{n ∈ Ico ((2^h)^4) (400*(2^h)^4) | 2^h ≤ 800*a n} := by
  let H : ℕ := 2^h
  let Q : ℕ := 2^(2*h)
  let I := Ico (H^4) (400*H^4)
  let A := {n ∈ I | H ≤ 800*a n}
  let B := {n ∈ I | ¬H ≤ 800*a n}
  have hq : Q = H^2 := by unfold Q H; rw [mul_comm,pow_mul]
  have ht : ∑ n ∈ I, mass H Q n = H^5 := by
    rw [mass_sum H Q I (fun _ hp => mem_Ico.mpr (box_bound hq hp)),hq]
    ring
  have hb : 800*(∑ n ∈ B, mass H Q n) ≤ 400*H^5 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ B.card • H := sum_le_card_nsmul _ _ H fun n hn => by
        have := (mem_filter.mp hn).2
        have := mass_le H Q n
        omega
      _ = B.card * H := by simp
      _ ≤ 400*H^4*H := Nat.mul_le_mul_right _ (by
        apply (card_filter_le _ _).trans
        unfold I
        rw [Nat.card_Ico]
        omega)
      _ = _ := by ring
  have ha : H^5 ≤ 2*(∑ n ∈ A, mass H Q n) := by
    have he : (∑ n ∈ A, mass H Q n) + (∑ n ∈ B, mass H Q n) = H^5 :=
      (sum_filter_add_sum_filter_not I (fun n => H ≤ 800*a n) (mass H Q)).trans ht
    omega
  have hc : (∑ n ∈ A, mass H Q n)^2 ≤ A.card * (327681*H^6) := by
    refine le_trans ?_ (Nat.mul_le_mul_left A.card ((mass_sq H Q A).trans (collision_bound h)))
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (mass H Q)
  change H^4 ≤ 1310724 * A.card
  have hH : 0 < H := by unfold H; positivity
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hH 6)
  calc
    _ = (H^5)^2 := by ring
    _ ≤ (2*(∑ n ∈ A, mass H Q n))^2 := Nat.pow_le_pow_left ha _
    _ = 4*(∑ n ∈ A, mass H Q n)^2 := by ring
    _ ≤ 4*(A.card * (327681*H^6)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end Count

namespace Sift
open Finset

def len (p H r : ℕ) := H/p + if r < H%p then 1 else 0

theorem len_spec {p H r i : ℕ} (hr : r < p) : i < len p H r ↔ r+p*i < H := by
  have h₁ := Nat.mod_add_div H p
  have h₂ := Nat.mod_lt H (by omega : 0 < p)
  have big (h : H/p < i) : H ≤ r+p*i := by nlinarith
  have small (h : i < H/p) : r+p*i < H := by nlinarith [Nat.mul_le_mul_left p (show i+1 ≤ H/p from h), Nat.zero_le (H%p)]
  unfold len
  rcases lt_trichotomy i (H/p) with h|h|h
  · exact iff_of_true (by omega) (small h)
  · rw [h]; split <;> omega
  · exact iff_of_false (by split <;> omega) (not_lt.mpr (big h))

theorem len_error {p H r : ℕ} (hp : 0 < p) : |(len p H r:ℚ) - H/(p:ℚ)| ≤ 1 := by
  have h₁ := Nat.mod_add_div H p
  have h₂ := Nat.mod_lt H hp
  have h₃ : len p H r ≤ H/p+1 := by unfold len; split <;> omega
  have h₄ : H/p ≤ len p H r := by unfold len; omega
  have hl : p * len p H r ≤ H+p := by nlinarith [Nat.zero_le (H%p), Nat.mul_le_mul_left p h₃]
  have hh : H ≤ p * len p H r+p := by nlinarith
  have h : (0:ℚ) < p := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith [(by exact_mod_cast hl : (p:ℚ)*len p H r ≤ H+p),
    (by exact_mod_cast hh : (H:ℚ) ≤ p*len p H r+p)]

def survivors (f : ℕ → Finset ℕ) (S : Finset ℕ) (a m H : ℕ) :=
  {i ∈ range H | ∀ p ∈ S, (a+m*i)%p ∉ f p}

def density (f : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 - ((f p).card:ℚ)/p)

theorem index_residue {a m p r : ℕ} (h : p.Coprime m) (hr : r < p) :
    ∃ j < p, ∀ i : ℕ, (a+m*i)%p = r ↔ i%p = j := by
  let F : Fin p → Fin p := fun i => ⟨(a+m*i.val)%p,Nat.mod_lt _ (by omega)⟩
  have hi : Function.Injective F := by
    intro i j he
    have h₁ : a+m*i.val ≡ a+m*j.val [MOD p] := congrArg Fin.val he
    have h₂ := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' a h₁)
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h₂)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi (⟨r,hr⟩ : Fin p)
  have h₁ : (a+m*j.val)%p = r := congrArg Fin.val hj
  refine ⟨j.val,j.isLt,fun i => ?_⟩
  rw [← h₁]
  constructor
  · intro he
    have h₂ := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' a he)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt j.isLt] using h₂
  · intro he
    have h₂ : i ≡ j.val [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt j.isLt] using he
    exact (h₂.mul_left m).add_left a

theorem filter_class {f : ℕ → Finset ℕ} {S : Finset ℕ} {a m p H j : ℕ} (hj : j < p) :
    #{i ∈ survivors f S a m H | i%p = j} =
      (survivors f S (a+m*j) (m*p) (len p H j)).card := by
  symm
  apply card_bij (fun i _ => j+p*i)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((len_spec hj).mp (mem_range.mp hi)),?_⟩,?_⟩
    · rw [show a+m*(j+p*i)=a+m*j+m*p*i by ring]
      exact hr
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  · intro i _ i' _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel e)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    have he : j+p*(i/p) = i := by rw [← hr,Nat.mod_add_div]
    refine ⟨i/p,mem_filter.mpr ⟨mem_range.mpr ((len_spec hj).mpr ?_),?_⟩,he⟩
    · rwa [he,← mem_range]
    · rw [show a+m*j+m*p*(i/p) = a+m*(j+p*(i/p)) by ring,he]
      exact hs

theorem insert_count (f : ℕ → Finset ℕ) (S : Finset ℕ) (a m p H : ℕ) :
    (survivors f (insert p S) a m H).card +
      (∑ r ∈ f p, #{i ∈ survivors f S a m H | (a+m*i)%p = r}) =
    (survivors f S a m H).card := by
  rw [sum_card_fiberwise_eq_card_filter,add_comm]
  have he : survivors f (insert p S) a m H =
      {i ∈ survivors f S a m H | ¬ (a+m*i)%p ∈ f p} := by
    ext i
    simp [survivors,and_comm,and_left_comm]
  rw [he]
  exact card_filter_add_card_filter_not _

def Valid (f : ℕ → Finset ℕ) (p : ℕ) :=
  p.Prime ∧ (f p).card ≤ 4 ∧ (f p).card < p ∧ ∀ r ∈ f p, r < p

theorem density_range {f : ℕ → Finset ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, Valid f p) :
    (1/5 : ℚ)^S.card ≤ density f S ∧ density f S ≤ 1 := by
  have hr (p : ℕ) (hp : p ∈ S) : (1/5:ℚ) ≤ 1 - ((f p).card:ℚ)/p := by
    obtain ⟨hp,h₁,h₂,_⟩ := h p hp
    have h₃ : 5*(f p).card ≤ 4*p := by omega
    have h₄ : (0:ℚ) < p := by exact_mod_cast hp.pos
    have h₅ : 5*((f p).card:ℚ) ≤ 4*p := by exact_mod_cast h₃
    field_simp
    linarith
  constructor
  · rw [← prod_const]
    exact prod_le_prod (by intros; norm_num) hr
  · exact prod_le_one (fun p hp => le_trans (by norm_num) (hr p hp))
      (fun _ _ => sub_le_self _ (by positivity))

theorem sift_error {f : ℕ → Finset ℕ} {S : Finset ℕ} {a m H : ℕ}
    (hs : ∀ p ∈ S, Valid f p) (hm : ∀ p ∈ S, p.Coprime m) :
    |((survivors f S a m H).card:ℚ) - H*density f S| ≤ (5:ℚ)^S.card - 1 := by
  induction S using Finset.induction_on generalizing a m H with
  | empty => simp [survivors,density]
  | @insert p S hp ih =>
    obtain ⟨hpr,h4,hlt,hr⟩ := hs p (mem_insert_self ..)
    have hpm := hm p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
    have hm' := fun q (hq : q ∈ S) => hm q (mem_insert_of_mem hq)
    have hmp : ∀ q ∈ S, q.Coprime (m*p) := by
      intro q hq
      exact (hm' q hq).mul_right ((Nat.coprime_primes (hs' q hq).1 hpr).mpr
        (by rintro rfl; contradiction))
    let A := survivors f S a m H
    let B (r : ℕ) := #{i ∈ A | (a+m*i)%p = r}
    let ρ := density f S
    have hρ : |ρ| ≤ 1 := by
      obtain ⟨h₀,h₁⟩ := density_range hs'
      exact (abs_le.mpr ⟨le_trans (by norm_num : (-1:ℚ) ≤ 0)
        (le_trans (by positivity) h₀),h₁⟩)
    have hv (r : ℕ) (h : r ∈ f p) : |(B r:ℚ) - H/(p:ℚ)*ρ| ≤ (5:ℚ)^S.card := by
      obtain ⟨j,hj,he⟩ := index_residue (a := a) hpm (hr r h)
      have hb : B r = (survivors f S (a+m*j) (m*p) (len p H j)).card := by
        unfold B A
        simp_rw [he]
        exact filter_class hj
      have h₁ := ih (a := a+m*j) (H := len p H j) hs' hmp
      have h₂ := mul_le_mul (len_error (r := j) (H := H) hpr.pos) hρ
        (abs_nonneg _) (by norm_num)
      rw [← abs_mul,one_mul] at h₂
      rw [hb]
      unfold ρ at *
      apply le_trans (abs_sub_le _ ((len p H j:ℚ)*density f S) _)
      rw [← sub_mul]
      linarith
    have hw : |∑ r ∈ f p, ((B r:ℚ) - H/(p:ℚ)*ρ)| ≤ 4*(5:ℚ)^S.card := by
      refine le_trans (abs_sum_le_sum_abs ..) (le_trans (sum_le_sum hv) ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)
    have he : ((survivors f (insert p S) a m H).card:ℚ) + ∑ r ∈ f p, (B r:ℚ) = A.card := by
      exact_mod_cast insert_count f S a m p H
    have hd : density f (insert p S) = (1-((f p).card:ℚ)/p)*ρ := prod_insert hp
    rw [card_insert_of_notMem hp,pow_succ,hd]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hw
    have hA : |(A.card:ℚ) - H*ρ| ≤ (5:ℚ)^S.card-1 := ih hs' hm'
    rw [abs_le] at hw hA ⊢
    simp only [div_eq_mul_inv] at hw ⊢
    constructor <;> linarith

def blocked (n p : ℕ) := {r ∈ range p | 8*r^4 ≡ 8*n+1 [MOD p]}

theorem block_valid {n p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Valid (blocked n) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp₀ : (8:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
    have h' := mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hv := pow_ne_zero 3 h'
    norm_num at hv
    exact hv
  refine ⟨hp,?_,?_,fun _ h => mem_range.mp (mem_filter.mp h).1⟩
  · let t : ZMod p := (8*n+1)/8
    have hm : Set.MapsTo (Nat.cast : ℕ → ZMod p) (blocked n p)
        (Polynomial.nthRootsFinset 4 t) := by
      intro r hr
      have e := (ZMod.natCast_eq_natCast_iff ..).mpr (mem_filter.mp hr).2
      push_cast at e
      exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) t).mpr
        (by rw [show t = (8*n+1)/8 from rfl,eq_div_iff hp₀,mul_comm]; exact e)
    have hi : Set.InjOn (Nat.cast : ℕ → ZMod p) (blocked n p) := by
      intro r hr s hs e
      have h := (ZMod.natCast_eq_natCast_iff ..).mp e
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1)] using h
    apply le_trans (card_le_card_of_injOn _ hm hi)
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  · conv_rhs => rw [← card_range p]
    apply card_lt_card
    refine ⟨filter_subset ..,fun h => ?_⟩
    have h₀ := (mem_filter.mp (h (mem_range.mpr hp.pos))).2
    have h₁ := (mem_filter.mp (h (mem_range.mpr hp.one_lt))).2
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr (h₁.trans h₀.symm)
    norm_num at he
    exact hp₀ he

def phase (n : ℕ) := if n%8 = 0 then 1 else 0

theorem fourth_mod_eight (i : ℕ) :
    (2*i)^4%8 = 0 ∧ (1+2*i)^4%8 = 1 := by
  have h := square_cases (1+2*i)
  have h₁ : (1+2*i)^2%8 = 1 := by omega
  constructor
  · rw [mul_pow]; norm_num; omega
  · rw [show 4 = 2*2 by decide,pow_mul,Nat.pow_mod,h₁]

theorem phase_spec {n H : ℕ} (hn : (2*H)^4 ≤ n) {i : ℕ} (hi : i < H) :
    (phase n + 2*i)^4 < n ∧ ∀ t : ℕ, n-(phase n+2*i)^4 ≠ 8*t^2 := by
  have hl : phase n + 2*i < 2*H := by unfold phase; split <;> omega
  have hx := lt_of_lt_of_le (Nat.pow_lt_pow_left hl (by decide : 4 ≠ 0)) hn
  refine ⟨hx,fun t he => ?_⟩
  have h := fourth_mod_eight i
  unfold phase at hx he
  by_cases e : n%8 = 0 <;> simp [e] at he hx <;> omega

theorem residue_divides {n p x : ℕ} (hp : p.Prime) (hx : x^4 < n) :
    x%p ∈ blocked n p ↔ p ∣ 8*(n-x^4)+1 := by
  have h : x%p ≡ x [MOD p] := Nat.mod_mod _ _
  have he := (h.pow 4).mul_left 8
  rw [blocked,mem_filter,mem_range,and_iff_right (Nat.mod_lt x hp.pos),
    show 8*(n-x^4)+1 = 8*n+1-8*x^4 by omega, ← Nat.modEq_iff_dvd' (by omega)]
  exact ⟨he.symm.trans, he.trans⟩

theorem obstruction {n x : ℕ} (hx : x^4 < n)
    (h₀ : ∀ t : ℕ, n-x^4 ≠ 8*t^2) (h : ¬ ∃ y, P n x y) :
    ∃ d : ℕ, d%8 = 7 ∧ d ∣ 8*(n-x^4)+1 ∧ d^2 ≤ 8*(n-x^4)+1 := by
  by_cases h₁ : ∃ t : ℕ, n-x^4 = t^2
  · obtain ⟨t,ht⟩ := h₁
    have ht' : 0 < t := by by_contra! h0; rw [show t=0 by omega] at ht; norm_num at ht; omega
    exact (h (square_pair ht' (by omega))).elim
  push Not at h₁
  have h₂ : ¬ (Allowed (8*(n-x^4)+1) 3 ∨ Allowed (8*(n-x^4)+1) 5) := by
    intro he
    exact h (usable_pair ⟨hx,⟨1,_,by simp,he⟩,h₁,h₀⟩)
  rw [← no_seven_factor (by omega)] at h₂
  obtain ⟨s,t,he⟩ := not_not.mp h₂
  rcases le_total s t with hv | hv
  · exact ⟨8*s+7,by omega,⟨8*t+7,he⟩,by nlinarith⟩
  · exact ⟨8*t+7,by omega,⟨8*s+7,by rw [he,mul_comm]⟩,by nlinarith⟩

def candidates (n H : ℕ) (S : Finset ℕ) :=
  survivors (blocked n) S (phase n) 2 H

def residual (n i : ℕ) := 8*(n-(phase n+2*i)^4)+1

def moduli (n : ℕ) (S : Finset ℕ) :=
  {d ∈ range ((8*n+1).sqrt+1) | d%8 = 7 ∧ ∀ p ∈ S, ¬p ∣ d}

def hits (n H : ℕ) (S : Finset ℕ) (d : ℕ) :=
  {i ∈ candidates n H S | d ∣ residual n i}

def tail (n H : ℕ) (S : Finset ℕ) :=
  (moduli n S).biUnion (hits n H S)

theorem free_pair {n H i : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hs : ∀ p ∈ S, p.Prime) (hi : i ∈ candidates n H S) (ht : i ∉ tail n H S) :
    ∃ y, P n (phase n+2*i) y := by
  obtain ⟨hx,h₀⟩ := phase_spec hn (mem_range.mp (mem_filter.mp hi).1)
  by_contra h
  obtain ⟨d,hd,h₁,h₂⟩ := obstruction hx h₀ h
  have hm : d ∈ moduli n S := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)),hd,?_⟩
    · rw [← sq]; omega
    · intro p hp he
      exact (mem_filter.mp hi).2 p hp ((residue_divides (hs p hp) hx).mpr (dvd_trans he h₁))
  exact ht (mem_biUnion.mpr ⟨d,hm,mem_filter.mpr ⟨hi,h₁⟩⟩)

theorem of_tail_bound {n H : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hs : ∀ p ∈ S, p.Prime) (ht : (tail n H S).card + 1 < (candidates n H S).card) :
    GoalAt n := by
  have hl : 1 < ((candidates n H S) \ (tail n H S)).card := by
    have h := le_card_sdiff (tail n H S) (candidates n H S)
    omega
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hl
  obtain ⟨u,hu⟩ := free_pair hn hs (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  obtain ⟨v,hv⟩ := free_pair hn hs (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  exact ofTwo hu hv (.inl (by omega))

theorem candidate_error {n H : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    |((candidates n H S).card:ℚ) - H * density (blocked n) S| ≤ (5:ℚ)^S.card-1 := by
  exact sift_error (fun p hp => block_valid (hs p hp).1 (hs p hp).2)
    (fun p hp => (Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr (hs p hp).2)

theorem tail_required {n H : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (h : ¬GoalAt n) :
    H * density (blocked n) S ≤ ((tail n H S).card:ℚ)+5^S.card := by
  have hd : (candidates n H S).card ≤ (tail n H S).card+1 :=
    le_of_not_gt (fun ht => h (of_tail_bound hn (fun p hp => (hs p hp).1) ht))
  have hc : ((candidates n H S).card:ℚ) ≤ (tail n H S).card+1 := by exact_mod_cast hd
  have hh := abs_le.mp (candidate_error (H := H) (n := n) hs)
  linarith

theorem many_candidates {n H : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    H + 5^S.card ≤ 5^S.card * (candidates n H S).card + 25^S.card := by
  have hd := (density_range (f := blocked n)
    (fun p hp => block_valid (hs p hp).1 (hs p hp).2)).1
  have he := (abs_le.mp (candidate_error (H := H) (n := n) hs)).1
  have hl : (H:ℚ)*(1/5)^S.card ≤ (candidates n H S).card + 5^S.card-1 := by
    apply le_trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    linarith
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hl
  have heq : (25:ℚ)^S.card = 5^S.card * 5^S.card := by rw [← mul_pow]; norm_num
  have ht : (H:ℚ)+5^S.card ≤ 5^S.card * (candidates n H S).card + 25^S.card := by
    rw [heq]; linarith
  exact_mod_cast ht

theorem no_small_cover {n H : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (h : ¬ GoalAt n) :
    H ≤ 25^S.card + 5^S.card*(tail n H S).card := by
  have hd : (candidates n H S).card ≤ (tail n H S).card+1 :=
    le_of_not_gt (fun ht => h (of_tail_bound hn (fun p hp => (hs p hp).1) ht))
  have hh := many_candidates (H := H) (n := n) hs
  have he := Nat.mul_le_mul_left (5^S.card) hd
  rw [mul_add,mul_one] at he
  omega

theorem raw_obstruction_example :
    (∀ x : ℕ, x^4 < 1403459 → ∃ d : ℕ, d%8 = 7 ∧ d ∣ 8*(1403459-x^4)+1 ∧
      d^2 ≤ 8*(1403459-x^4)+1) ∧ 1 < a 1403459 := by
  constructor
  · intro x hx
    have h : x < 35 := by
      by_contra! e
      have := Nat.pow_le_pow_left e 4
      omega
    let D : Fin 35 → ℕ := ![31,15,7,239,15,7,55,15,15,7,303,15,7,15,15,23,7,15,415,7,519,
      263,15,7,95,167,7,55,15,15,7,15,15,7,15]
    have hd : ∀ i : Fin 35, D i%8 = 7 ∧ D i ∣ 8*(1403459-i.val^4)+1 ∧
        D i ^2 ≤ 8*(1403459-i.val^4)+1 := by unfold D; decide +kernel
    exact ⟨_,hd ⟨x,h⟩⟩
  · exact (two_iff _).mp ⟨4,212,4,1637,⟨by decide,1175,.inl rfl⟩,⟨by decide,250,.inl rfl⟩,
      .inr (by decide)⟩
end Sift

namespace Sift
open Finset

def Reject (r p : ℕ) : Prop := p.Prime ∧ p%8 ≠ 1 ∧ p%8 ≠ r

theorem small_reject {b r : ℕ} (hb : b%8 = 1) (hr : r = 3 ∨ r = 5) :
    ¬ Allowed b r ↔ ∃ p, Reject r p ∧ p ∣ b ∧ p^2 ≤ b := by
  constructor
  · intro h
    unfold Allowed at h
    push Not at h
    obtain ⟨p,hp,⟨d,rfl⟩,h₁,h₂⟩ := h
    have hd : d%8 = p%8 := by
      rw [Nat.mul_mod] at hb
      have : ∀ s t : Fin 8, (s.val*t.val)%8 = 1 → t.val = s.val := by decide
      exact this ⟨p%8,by omega⟩ ⟨d%8,by omega⟩ hb
    have hd₀ : d ≠ 0 := by intro h; simp [h] at hb
    by_cases hl : p ≤ d
    · exact ⟨p,⟨hp,h₁,h₂⟩,dvd_mul_right ..,by nlinarith⟩
    have hn : ¬ Allowed d r := by
      intro ha
      have e := allowed_residue hr ha (by omega)
      omega
    unfold Allowed at hn
    push Not at hn
    obtain ⟨q,hq,hqd,hq₁,hq₂⟩ := hn
    have hh := Nat.le_of_dvd (by omega : 0 < d) hqd
    exact ⟨q,⟨hq,hq₁,hq₂⟩,dvd_mul_of_dvd_right hqd p,by nlinarith⟩
  · rintro ⟨p,⟨hp,h₁,h₂⟩,hd,_⟩ h
    exact (h p hp hd).elim h₁ h₂

def Obstruct (m r p : ℕ) : Prop :=
  Reject r p ∧ ∃ k b : ℕ, k^2*b = 8*m+1 ∧ Squarefree b ∧ p ∣ b ∧ p^2 ≤ b

theorem obstruct_bound {m r p : ℕ} (h : Obstruct m r p) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ 8*m+1 ∧ p^2 ≤ 8*m+1 := by
  obtain ⟨⟨hp,_,_⟩,k,b,he,hb,hd,hl⟩ := h
  have hh : b ∣ 8*m+1 := he ▸ dvd_mul_left .. 
  have he' := Nat.le_of_dvd (by omega : 0 < 8*m+1) hh
  have h' := dvd_trans hd hh
  exact ⟨hp,by rintro rfl; omega,h',by omega⟩

theorem odd_exponent {k b m : ℕ} (he : k^2*b = 8*m+1) (hb : Squarefree b) (p : ℕ) :
    (8*m+1).factorization p % 2 = b.factorization p := by
  have hk := (squarefree_residue he).1
  have h₀ := (Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p
  rw [← he,Nat.factorization_mul (by positivity) hb.ne_zero,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem sqfree_unique {k b l c m : ℕ} (he : k^2*b = 8*m+1) (hf : l^2*c = 8*m+1)
    (hb : Squarefree b) (hc : Squarefree c) : b = c :=
  Nat.eq_of_factorization_eq hb.ne_zero hc.ne_zero fun p =>
    (odd_exponent he hb p).symm.trans (odd_exponent hf hc p)

theorem obstruction_iff {n x : ℕ} (hx : x^4 < n) (h₀ : ∀ t : ℕ, n-x^4 ≠ 8*t^2) :
    (¬ ∃ y, P n x y) ↔ (∃ p, Obstruct (n-x^4) 3 p) ∧ (∃ q, Obstruct (n-x^4) 5 q) := by
  constructor
  · intro h
    obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < 8*(n-x^4)+1)
    have hr := (squarefree_residue he).2
    have hh (r : ℕ) (h₁ : r = 3 ∨ r = 5) : ∃ p, Obstruct (n-x^4) r p := by
      have hn : ¬ Allowed b r := by
        intro ha
        apply h
        apply classify.mpr
        refine ⟨hx,⟨k,b,he,hb,(no_seven_factor hr).mpr ?_⟩,fun t ht => (h₀ t ht).elim⟩
        rcases h₁ with rfl | rfl
        · exact .inl ha
        · exact .inr ha
      obtain ⟨p,hp,hd,hl⟩ := (small_reject hr h₁).mp hn
      exact ⟨p,hp,k,b,he,hb,hd,hl⟩
    exact ⟨hh 3 (.inl rfl),hh 5 (.inr rfl)⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩ ⟨y,hy⟩
    obtain ⟨⟨h₁,h₂,h₃⟩,k,b,he,hb,hd,_⟩ := hp
    obtain ⟨⟨h₄,h₅,h₆⟩,l,c,hf,hc,hg,_⟩ := hq
    have ha := allowed_of_pair hy he hb
    have hz : Allowed b 5 := ha.resolve_left fun h => (h p h₁ hd).elim h₂ h₃
    have ha' := allowed_of_pair hy hf hc
    have hz' : Allowed c 3 := ha'.resolve_right fun h => (h q h₄ hg).elim h₅ h₆
    have eq : b = c := by
      exact sqfree_unique he hf hb hc
    subst c
    exact (hz q h₄ hg).elim h₅ h₆

open Classical in
noncomputable def misses (n H : ℕ) (S : Finset ℕ) :=
  {i ∈ candidates n H S | ¬∃ y, P n (phase n+2*i) y}

open Classical in
noncomputable def primeSet (n H : ℕ) (S : Finset ℕ) (r : ℕ) :=
  {p ∈ range ((8*n+1).sqrt+1) |
    ∃ i ∈ misses n H S, Obstruct (n-(phase n+2*i)^4) r p}

open Classical in
noncomputable def caught (n H : ℕ) (S : Finset ℕ) (r p : ℕ) :=
  {i ∈ misses n H S | Obstruct (n-(phase n+2*i)^4) r p}

open Classical
theorem primeSet_spec {n H p r : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hp : p ∈ primeSet n H S r) : Reject r p ∧ p ≠ 2 ∧ p ∉ S ∧ p^2 ≤ 8*n+1 := by
  obtain ⟨hl,i,hi,hp⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := obstruct_bound hp
  obtain ⟨hi,hs⟩ := mem_filter.mp (mem_filter.mp hi).1
  have hx := (phase_spec hn (mem_range.mp hi)).1
  exact ⟨hp.1,h₂,fun h => hs p h ((residue_divides h₁ hx).mpr h₃),by omega⟩

theorem primeSet_covers {n H r : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hr : r = 3 ∨ r = 5) :
    (primeSet n H S r).biUnion (caught n H S r) = misses n H S := by
  ext i
  constructor
  · intro hi
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp he).1
  · intro hi
    obtain ⟨he,hf⟩ := mem_filter.mp hi
    obtain ⟨hx,h₀⟩ := phase_spec hn (mem_range.mp (mem_filter.mp he).1)
    have hh := (obstruction_iff hx h₀).mp hf
    have he' : ∃ p, Obstruct (n-(phase n+2*i)^4) r p := by
      rcases hr with rfl | rfl
      · exact hh.1
      · exact hh.2
    obtain ⟨p,hp⟩ := he'
    have hl := (obstruct_bound hp).2.2.2
    have hl' : p < (8*n+1).sqrt+1 := Nat.lt_succ_of_le
      (Nat.le_sqrt.mpr (by rw [← sq]; omega))
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hl',i,hi,hp⟩,mem_filter.mpr ⟨hi,hp⟩⟩

theorem misses_large {n H : ℕ} {S : Finset ℕ} (h : ¬GoalAt n) :
    (candidates n H S).card ≤ (misses n H S).card+1 := by
  classical
  by_contra! e
  have hl := le_card_sdiff (misses n H S) (candidates n H S)
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp
    (show 1 < ((candidates n H S) \ misses n H S).card by omega)
  have hh (t : ℕ) (ht : t ∈ candidates n H S \ misses n H S) :
      ∃ y, P n (phase n+2*t) y := by
    by_contra hf
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hf⟩)
  obtain ⟨u,hu⟩ := hh i hi
  obtain ⟨v,hv⟩ := hh j hj
  exact h (ofTwo hu hv (.inl (by omega)))

def capacity (p H : ℕ) := len p H 0

theorem caught_le {n H p r : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hp : p ∈ primeSet n H S r) :
    (caught n H S r p).card ≤ (blocked n p).card * capacity p H := by
  obtain ⟨⟨hpr,_,_⟩,h₂,_⟩ := primeSet_spec hn hp
  have hpm : p.Coprime 2 := (Nat.coprime_primes hpr Nat.prime_two).mpr h₂
  let A := survivors (blocked n) ∅ (phase n) 2 H
  have hs : caught n H S r p ⊆ {i ∈ A | (phase n+2*i)%p ∈ blocked n p} := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by simp⟩,
      (residue_divides hpr (phase_spec hn (mem_range.mp hl)).1).mpr
      (obstruct_bound hp).2.2.1⟩
  apply le_trans (card_le_card hs)
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_le_card_nsmul _ _ _ ?_
  intro t ht
  obtain ⟨j,hj,he⟩ := index_residue (a := phase n) hpm (mem_range.mp (mem_filter.mp ht).1)
  simp_rw [he]
  unfold A
  rw [filter_class hj]
  apply le_trans (card_filter_le ..)
  rw [card_range]
  unfold capacity len
  split_ifs <;> omega

theorem prime_cover {n H r : ℕ} {S : Finset ℕ} (hn : (2*H)^4 ≤ n)
    (hr : r = 3 ∨ r = 5) (h : ¬GoalAt n) :
    (candidates n H S).card ≤ 1 + ∑ p ∈ primeSet n H S r, (blocked n p).card * capacity p H := by
  have hc := misses_large (n := n) (H := H) (S := S) h
  rw [← primeSet_covers hn hr,add_comm] at hc
  exact hc.trans (Nat.add_le_add_left (le_trans card_biUnion_le
    (sum_le_sum fun p hp => caught_le hn hp)) _)
end Sift

theorem nonsquare_factor {b d : ℕ} (hb : Squarefree b) (hd : d ∣ b)
    (hl : 1 < d) (t : ℕ) : d ≠ t^2 := by
  rintro rfl
  have h := hb t (by rwa [← sq])
  have : t = 1 := Nat.isUnit_iff.mp h
  subst t
  simp at hl

theorem pair_of_norm {n x u v w : ℕ} (hx : x^4 < n)
    (he : 8*(n-x^4)+1 = u^2+w*v^2) (hw : w = 8 ∨ w = 64)
    (h₀ : ∀ t : ℕ, n-x^4 ≠ t^2) (h₁ : ∀ t : ℕ, n-x^4 ≠ 8*t^2) :
    P n x (u/2) ∧ u%2 = 1 := by
  have hu := square_cases u
  have ho : u%2 = 1 := by rcases hw with rfl|rfl <;> omega
  have hv : 2*(u/2)+1 = u := by omega
  have hl : 3 ≤ u := by
    by_contra! h
    have h' : u = 1 := by omega
    rw [h'] at he
    rcases hw with rfl|rfl
    · exact h₀ v (by omega)
    · exact h₁ v (by omega)
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (u/2))
  have he' : 8*((u/2)*(u/2+1)/2)+1 = u^2 := by nlinarith
  refine ⟨⟨by omega,v,?_⟩,ho⟩
  rcases hw with rfl|rfl <;> omega

theorem pair_of_branch {n x u v w : ℕ} (hx : x^4 < n)
    (he : 8*(n-x^4)+1 = u^2+w*v^2) (hw : w = 2 ∨ (w = 1 ∧ 8 ∣ v))
    (h₀ : ∀ t : ℕ, n-x^4 ≠ t^2) (h₁ : ∀ t : ℕ, n-x^4 ≠ 8*t^2) :
    P n x (u/2) ∧ u%2 = 1 := by
  rcases hw with rfl | ⟨rfl,z,rfl⟩
  · have hu := square_cases u
    have hv := square_cases v
    have h : 2*(v/2) = v := by omega
    exact pair_of_norm (v := v/2) hx (by nlinarith) (.inl rfl) h₀ h₁
  · exact pair_of_norm (v := z) hx (by nlinarith) (.inr rfl) h₀ h₁

theorem two_of_norms {n x k D E a s c t w : ℕ}
    (hx : x^4 < n) (he : k^2*(D*E) = 8*(n-x^4)+1)
    (ha : D = a^2+w*s^2) (hc : E = c^2+w*t^2)
    (hp : 0 < a ∧ 0 < s ∧ 0 < c ∧ 0 < t)
    (hw : w = 2 ∨ (w = 1 ∧ 8 ∣ a*t+s*c ∧ 8 ∣ ((a:ℤ)*t-s*c).natAbs))
    (h₀ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₁ : ∀ z : ℕ, n-x^4 ≠ 8*z^2) :
    GoalAt n := by
  let u := k*(a*c+w*s*t)
  let v := k*((a:ℤ)*c-w*s*t).natAbs
  have h : 8*(n-x^4)+1 = u^2 + w*(k*((a:ℤ)*t-s*c).natAbs)^2 := by
    unfold u
    rw [← he,ha,hc]
    zify
    simp only [mul_pow,sq_abs]
    ring
  have h' : 8*(n-x^4)+1 = v^2 + w*(k*(a*t+s*c))^2 := by
    unfold v
    rw [← he,ha,hc]
    zify
    simp only [mul_pow,sq_abs]
    ring
  have hh := pair_of_branch hx h (hw.imp_right fun e => ⟨e.1,dvd_mul_of_dvd_right e.2.2 _⟩) h₀ h₁
  have hh' := pair_of_branch hx h' (hw.imp_right fun e => ⟨e.1,dvd_mul_of_dvd_right e.2.1 _⟩) h₀ h₁
  have hk := (squarefree_residue he).1
  have hv : v < u := by
    apply Nat.mul_lt_mul_of_pos_left _ hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
    have hw' : 0 < w := by omega
    zify
    rw [abs_lt]
    constructor <;> linarith [show 0 < (a:ℤ)*c by positivity,show 0 < (w:ℤ)*s*t by positivity]
  exact ofTwo hh.1 hh'.1 (.inr (by omega))

theorem one_gauss {E : ℕ} (he : NormOne E) (h₈ : E%8 = 1) :
    ∃ c t : ℕ, E = c^2+t^2 ∧ Odd c ∧ 4 ∣ t := by
  obtain ⟨c,t,rfl⟩ := he
  have := square_cases c
  have := square_cases t
  by_cases h : c%2 = 1
  · exact ⟨c,t,rfl,Nat.odd_iff.mpr h,by omega⟩
  · exact ⟨t,c,add_comm ..,Nat.odd_iff.mpr (by omega),by omega⟩

theorem choose_gauss {p q t : ℕ} (hp : NormOne p) (hq : NormOne q)
    (hp' : p%8 = 5) (hq' : q%8 = 5) (ht : 4 ∣ t) :
    ∃ a s : ℕ, p*q = a^2+s^2 ∧ Odd a ∧ s%8 = t%8 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := five_form hp hp'
  obtain ⟨y,z,hy,hz,rfl⟩ := five_form hq hq'
  have h₁ := Nat.odd_iff.mp (hu.mul hz)
  have h₂ := Nat.odd_iff.mp (hv.mul hy)
  have h₃ := Nat.odd_iff.mp (hu.mul hy)
  by_cases h : (2*(u*z+v*y))%8 = t%8
  · refine ⟨((u:ℤ)*y-4*(v*z)).natAbs,2*(u*z+v*y),?_,Nat.odd_iff.mpr ?_,h⟩
    · zify; rw [sq_abs]; ring
    · have hᵤ : (u:ℤ)*y = ↑(u*y:ℕ) := by norm_cast
      rw [hᵤ]
      omega
  · refine ⟨u*y+4*(v*z),2*((u:ℤ)*z-v*y).natAbs,?_,Nat.odd_iff.mpr (by omega),?_⟩
    · zify; simp only [mul_pow,sq_abs]; ring
    · rw [show (u:ℤ)*z = ↑(u*z:ℕ) by norm_cast,show (v:ℤ)*y = ↑(v*y:ℕ) by norm_cast]
      omega

theorem even_eight {a c s t : ℕ} (ha : Odd a) (hc : Odd c) (ht : 4 ∣ t) (hs : s%8 = t%8) :
    8 ∣ a*t+s*c ∧ 8 ∣ ((a:ℤ)*t-s*c).natAbs := by
  have hh (u v : ℕ) (hu : Odd u) (hv : 4 ∣ v) : (u*v)%8 = v%8 := by
    obtain ⟨j,rfl⟩ := hu
    obtain ⟨l,rfl⟩ := hv
    rw [show (2*j+1)*(4*l) = 4*l+8*(j*l) by ring,Nat.add_mul_mod_self_left]
  have h₁ := hh _ _ ha ht
  have h₂ := hh c s hc (by omega)
  rw [mul_comm c] at h₂
  rw [show (a:ℤ)*t = ↑(a*t:ℕ) by norm_cast,show (s:ℤ)*c = ↑(s*c:ℕ) by norm_cast]
  omega

theorem double_three {n x k b : ℕ} (hx : x^4 < n)
    (he : k^2*b = 8*(n-x^4)+1) (hb : Squarefree b) (hl : 1 < b)
    (hp : ¬b.Prime) (ha : Allowed b 3)
    (h₀ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₁ : ∀ z : ℕ, n-x^4 ≠ 8*z^2) :
    GoalAt n := by
  obtain ⟨D,hD,E,rfl⟩ := Nat.exists_prime_and_dvd hl.ne'
  have hE : 1 < E := by
    by_contra! h
    interval_cases E <;> simp_all
  obtain ⟨a,s,ha'⟩ := prime_norm hD (ha D hD (dvd_mul_right ..))
  obtain ⟨c,t,hc'⟩ := allowed_norm (show Allowed E 3 from
    fun r hr he => ha r hr (dvd_mul_of_dvd_right he _))
  have hs : s ≠ 0 := by
    rintro rfl
    exact nonsquare_factor hb (dvd_mul_right ..) hD.one_lt a (by simpa using ha')
  have ht : t ≠ 0 := by
    rintro rfl
    exact nonsquare_factor hb (dvd_mul_left ..) hE c (by simpa using hc')
  have h₈ := (squarefree_residue he).2
  have hodd : ¬2 ∣ D*E := by omega
  have hD' : ¬2 ∣ D := fun h => hodd (dvd_mul_of_dvd_left h _)
  have hE' : ¬2 ∣ E := fun h => hodd (dvd_mul_of_dvd_right h _)
  have ha₀ : a ≠ 0 := by rintro rfl; simp at ha'; omega
  have hc₀ : c ≠ 0 := by rintro rfl; simp at hc'; omega
  exact two_of_norms hx he ha' hc' (by omega) (.inl rfl) h₀ h₁

theorem extract_fives {b : ℕ} (h₈ : b%8 = 1) (ha : Allowed b 5) (hn : ¬Allowed b 3)
    (hs : ¬SemiFive b) : ∃ p q E, b = p*q*E ∧ 1 < E ∧ p%8 = 5 ∧ q%8 = 5 ∧ E%8 = 1 := by
  unfold Allowed at hn
  push Not at hn
  obtain ⟨p,hp,⟨e,rfl⟩,h₁,_⟩ := hn
  have hp₅ := (ha p hp (dvd_mul_right ..)).resolve_left h₁
  have he : e%8 = 5 := by rw [Nat.mul_mod,hp₅] at h₈; omega
  have hh : ¬Allowed e 3 := by
    intro h
    have := allowed_residue (.inl rfl) h (by omega)
    omega
  unfold Allowed at hh
  push Not at hh
  obtain ⟨q,hq,⟨E,rfl⟩,h₂,_⟩ := hh
  have hq₅ := (ha q hq (dvd_mul_of_dvd_right (dvd_mul_right q E) p)).resolve_left h₂
  have hE : E%8 = 1 := by rw [Nat.mul_mod,hq₅] at he; omega
  have hE' : E ≠ 1 := by
    rintro rfl
    exact hs ⟨p,q,hp,hq,hp₅,hq₅,by simp⟩
  exact ⟨p,q,E,(mul_assoc ..).symm,by omega,hp₅,hq₅,hE⟩

theorem double_five {n x k b : ℕ} (hx : x^4 < n)
    (he : k^2*b = 8*(n-x^4)+1) (hb : Squarefree b)
    (ha : Allowed b 5) (hn : ¬Allowed b 3) (hs : ¬SemiFive b)
    (h₀ : ∀ z : ℕ, n-x^4 ≠ z^2) (h₁ : ∀ z : ℕ, n-x^4 ≠ 8*z^2) :
    GoalAt n := by
  obtain ⟨p,q,E,rfl,hE,hp,hq,hE'⟩ := extract_fives (squarefree_residue he).2 ha hn hs
  have hn' (d : ℕ) (hd : d ∣ p*q*E) : NormOne d :=
    allowed_one fun r hr he => ha r hr (dvd_trans he hd)
  obtain ⟨c,t,hc,hc',ht⟩ := one_gauss (hn' E (dvd_mul_left ..)) hE'
  obtain ⟨a,s,ha,ha',hs⟩ := choose_gauss
    (hn' p (dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    (hn' q (dvd_mul_of_dvd_left (dvd_mul_left ..) _)) hp hq ht
  have hl : 1 < p*q := by nlinarith [show 5 ≤ p by omega,show 5 ≤ q by omega]
  have hₛ : s ≠ 0 := by
    rintro rfl
    exact nonsquare_factor hb (dvd_mul_right ..) hl a (by simpa using ha)
  have hₜ : t ≠ 0 := by
    rintro rfl
    exact nonsquare_factor hb (dvd_mul_left ..) hE c (by simpa using hc)
  have h₈ := even_eight ha' hc' ht hs
  rw [Nat.odd_iff] at ha' hc'
  exact two_of_norms (w := 1) hx he (by simpa using ha : p*q = a^2+1*s^2)
    (by simpa using hc : E = c^2+1*t^2) (by omega) (.inr ⟨rfl,h₈⟩) h₀ h₁

theorem fragile {n x y k b : ℕ} (hy : P n x y) (h : ¬GoalAt n)
    (he : k^2*b = 8*(n-x^4)+1) (hb : Squarefree b) :
    (∃ z : ℕ, n-x^4 = z^2 ∨ n-x^4 = 8*z^2) ∨ b = 1 ∨ b.Prime ∨ SemiFive b := by
  by_contra! hn
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hn
  have hx := (classify.mp (show ∃ y, P n x y from ⟨y,hy⟩)).1
  have hl : 1 < b := by have := hb.ne_zero; omega
  by_cases ha : Allowed b 3
  · exact h (double_three hx he hb hl h₂ ha (fun z => (h₀ z).1) (fun z => (h₀ z).2))
  exact h (double_five hx he hb ((allowed_of_pair hy he hb).resolve_left ha)
    ha h₃ (fun z => (h₀ z).1) (fun z => (h₀ z).2))

namespace Sift
open Finset

theorem band_divides {B : ℕ} (hB : 1 < B) {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ B < p) :
    (∏ p ∈ S, p^(B^2/p)) ∣ (B^2).factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    obtain ⟨hpr,hb⟩ := hs p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
    have hc : (p^(B^2/p)).Coprime (∏ q ∈ S, q^(B^2/q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr (hs' q hq).1).mpr
        (by rintro rfl; contradiction))
    apply hc.mul_dvd_of_dvd_of_dvd _ (ih hs')
    rw [hpr.pow_dvd_factorial_iff (b := 2)
      (Nat.log_lt_of_lt_pow (by positivity : B^2 ≠ 0) (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)))]
    simp [show Ico 1 2 = ({1} : Finset ℕ) by decide]

theorem band_sum {B : ℕ} {S : Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) :
    (∑ p ∈ S, 20*(B^2/p+1)) ≤ 60*B^2 := by
  have hd := band_divides hb (S := S) (fun p hp => (hs p hp).imp_right And.left)
  have h₁ : (∑ p ∈ S, B^2/p) ≤ 2*B^2 := by
    rw [← Nat.pow_le_pow_iff_right hb,← prod_pow_eq_pow_sum,pow_mul]
    refine le_trans (prod_le_prod (by intros; omega)
      (fun p hp => Nat.pow_le_pow_left (hs p hp).2.1.le _)) ?_
    exact (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans (Nat.factorial_le_pow _)
  have h₂ : S.card ≤ B^2 := by
    have hh : S ⊆ Icc 1 (B^2) :=
      fun p hp => mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2.2⟩
    simpa using card_le_card hh
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem exp_le_four {n : ℕ} (hn : 0 < n) : (1 + 1/(n:ℚ))^n ≤ 4 := by
  have h₁ : (1:ℚ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℚ) < n := by positivity
  have h₃ : (0:ℚ) ≤ 1 - 1/(2*n) := by field_simp; linarith
  have h₄ : (1:ℚ)/2 ≤ (1-1/(2*n:ℚ))^n := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith) _)
    field_simp
    norm_num
  have h₅ : (1 + 1/(n:ℚ))*(1-1/(2*n))^2 ≤ 1 := by
    field_simp
    nlinarith
  have h₆ := pow_le_pow_left₀ (by positivity) h₅ n
  rw [mul_pow,one_pow,← pow_mul,mul_comm 2 n,pow_mul] at h₆
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₄ 2)
    (show 0 ≤ (1+1/(n:ℚ))^n by positivity)]

def weight (f : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1+5*((f p).card:ℚ)/p)

theorem weight_ge (f : ℕ → Finset ℕ) (S : Finset ℕ) : 1 ≤ weight f S := by
  apply one_le_prod
  intros
  exact le_add_of_nonneg_right (by positivity)

theorem weight_single {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) (hk : k ≤ 4) :
    1+5*(k:ℚ)/p ≤ (1+1/(n:ℚ))^(20*(n/p+1)) := by
  apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < 1/(n:ℚ) by positivity]) _)
  push_cast
  have h₁ : (n:ℚ) < p*(↑(n/p:ℕ)+1) := by exact_mod_cast Nat.lt_mul_div_succ n hp
  have h₂ : (k:ℚ) ≤ 4 := by exact_mod_cast hk
  field_simp
  nlinarith

theorem weight_le {B : ℕ} {S : Finset ℕ} {f : ℕ → Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, Valid f p ∧ B < p ∧ p ≤ B^2) : weight f S ≤ 2^120 := by
  have hn : 0 < B^2 := by positivity
  have he := band_sum hb (S := S) (fun p hp => ⟨(hs p hp).1.1,(hs p hp).2⟩)
  apply le_trans (prod_le_prod (by intros; positivity)
    (fun p hp => weight_single hn (hs p hp).1.1.pos (hs p hp).1.2.1))
  rw [prod_pow_eq_pow_sum]
  apply le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) he)
  rw [mul_comm 60,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (exp_le_four hn) 60).trans (by norm_num)

theorem density_pos {f : ℕ → Finset ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, Valid f p) : 0 < density f S :=
  lt_of_lt_of_le (by positivity) (density_range hs).1

theorem weight_density {S : Finset ℕ} {f : ℕ → Finset ℕ} (hs : ∀ p ∈ S, Valid f p) :
    1 ≤ weight f S * density f S := by
  unfold weight density
  rw [← prod_mul_distrib]
  apply one_le_prod
  intro p hp
  obtain ⟨hpr,h₁,h₂,_⟩ := hs p hp
  have h : (0:ℚ) < p := by exact_mod_cast hpr.pos
  have hb : 5*((f p).card:ℚ) ≤ 4*p := by exact_mod_cast (show 5*(f p).card ≤ 4*p by omega)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℚ) (f p).card)]

theorem density_mono {T S : Finset ℕ} {f : ℕ → Finset ℕ} (hst : T ⊆ S)
    (hs : ∀ p ∈ S, Valid f p) : density f S ≤ density f T := by
  have ht := fun p (hp : p ∈ T) => hs p (hst hp)
  have he : density f S = density f (S \ T)*density f T :=
    (prod_sdiff hst).symm
  rw [he]
  exact mul_le_of_le_one_left (density_pos ht).le
    (density_range (S := S \ T) (fun p hp => hs p (mem_sdiff.mp hp).1)).2

def estimate (f : ℕ → Finset ℕ) (S : Finset ℕ) (a m H : ℕ) :=
  |((survivors f S a m H).card : ℚ) - H*density f S|

theorem extend_error {f : ℕ → Finset ℕ} {S : Finset ℕ} {p H a m : ℕ} {C A B : ℚ}
    (hp : p ∉ S) (hc : 0 ≤ C) (hv : Valid f p) (hm : p.Coprime m)
    (hA : C * estimate f S a m H ≤ A)
    (hB : ∀ j < p, C * estimate f S (a+m*j) (m*p) (len p H j) + C*density f S ≤ B)
    (hs : ∀ q ∈ S, Valid f q) :
    C * estimate f (insert p S) a m H ≤ A + (f p).card * B := by
  let U := survivors f S a m H
  let F (r : ℕ) := #{i ∈ U | (a+m*i)%p = r}
  let ρ := density f S
  have hρ : 0 < ρ := density_pos hs
  have hf (r : ℕ) (h : r ∈ f p) : C * |(F r:ℚ) - H/(p:ℚ)*ρ| ≤ B := by
    obtain ⟨j,hj,he⟩ := index_residue (a := a) hm (hv.2.2.2 r h)
    have hb : F r = (survivors f S (a+m*j) (m*p) (len p H j)).card := by
      unfold F U
      simp_rw [he]
      exact filter_class hj
    rw [hb]
    have h₂ := mul_le_mul_of_nonneg_right (len_error (r := j) (H := H) hv.1.pos) hρ.le
    rw [one_mul] at h₂
    apply le_trans _ (hB j hj)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    apply le_trans (abs_sub_le _ ((len p H j:ℚ)*ρ) _)
    rw [← sub_mul,abs_mul,abs_of_pos hρ]
    exact add_le_add (le_refl _) h₂
  have hw : C * |∑ r ∈ f p, ((F r:ℚ) - H/(p:ℚ)*ρ)| ≤ (f p).card * B := by
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hc)
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  have he : ((survivors f (insert p S) a m H).card:ℚ) + ∑ r ∈ f p, (F r:ℚ) = U.card := by
    exact_mod_cast insert_count f S a m p H
  have hd : density f (insert p S) = (1-((f p).card:ℚ)/p)*ρ := prod_insert hp
  have h₁ : (survivors f (insert p S) a m H).card - (H:ℚ)*density f (insert p S) =
      ((U.card:ℚ) - H*ρ) - ∑ r ∈ f p, ((F r:ℚ)-H/(p:ℚ)*ρ) := by
    rw [hd,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linear_combination he
  rw [estimate,h₁]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub ..) hc)
  rw [mul_add]
  exact add_le_add hA hw

theorem len_lower {p H j L : ℕ} (hp : 0 < p) (h : p*L ≤ H) : L ≤ len p H j :=
  le_trans (b := H/p) ((Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])) (by unfold len; omega)

theorem step_size {Z p H s : ℕ} (hz : 2 ≤ Z) (hp : 0 < p) (hl : p ≤ Z)
    (hh : Z^(256+(s+1)) ≤ H) (j : ℕ) :
    Z^(256+s) ≤ len p H j ∧ (2:ℚ)^(s+1) ≤ H/(p:ℚ) ∧ (len p H j:ℚ) ≤ 2*(H/(p:ℚ)) := by
  have h₁ : p * Z^(256+s) ≤ H := by
    rw [← Nat.add_assoc,pow_succ'] at hh
    exact le_trans (Nat.mul_le_mul_right _ hl) hh
  have h₂ : 2^(s+1)*p ≤ H := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left p ((Nat.pow_le_pow_left hz _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))) h₁
  have h₃ : (2:ℚ)^(s+1) ≤ H/(p:ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₂
  have h₄ : (1:ℚ) ≤ 2^(s+1) := one_le_pow₀ (by norm_num)
  have h₅ := (abs_le.mp (len_error (p := p) (H := H) (r := j) hp)).2
  exact ⟨len_lower hp h₁,h₃,by linarith⟩

theorem step_bound {Z p H s : ℕ} {w d E : ℚ} (hz : 2 ≤ Z) (hp : 0 < p) (hl : p ≤ Z)
    (hh : Z^(256+(s+1)) ≤ H) (j : ℕ) (hw : 0 ≤ w) (hd : d ≤ w)
    (he : 2^s*E ≤ 2*len p H j*w) :
    2^(s+1)*E + 2^(s+1)*d ≤ 10*((H:ℚ)/p)*w := by
  obtain ⟨_,h₁,h₂⟩ := step_size hz hp hl hh j
  rw [pow_succ] at h₁ ⊢
  linarith [show 0 ≤ (H/(p:ℚ))*w by positivity, mul_le_mul_of_nonneg_right h₂ hw,
    mul_le_mul_of_nonneg_right h₁ hw, mul_le_mul_of_nonneg_left hd
      (by positivity : (0:ℚ) ≤ 2^s*2)]

theorem subset_survivors {f : ℕ → Finset ℕ} {S T : Finset ℕ} {a m H : ℕ} (h : T ⊆ S) :
    (survivors f S a m H).card ≤ (survivors f T a m H).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun p hp => h₁ p (h hp)⟩

def Base (f : ℕ → Finset ℕ) (T : Finset ℕ) (Z : ℕ) :=
  ∀ a m H s : ℕ, (∀ p ∈ T, p.Coprime m) → Z^(256+s) ≤ H →
    2^s * estimate f T a m H ≤ H*density f T

theorem band_zero {Z a m H : ℕ} {f : ℕ → Finset ℕ} {T S : Finset ℕ}
    (hs : ∀ p ∈ S, Valid f p) (h : T ⊆ S) (hb : Base f T Z)
    (hm : ∀ p ∈ S, p.Coprime m) (hh : Z^(256+0) ≤ H) :
    estimate f S a m H ≤ 2*H*density f T := by
  have h₁ := hb a m H 0 (fun p hp => hm p (h hp)) hh
  rw [pow_zero,one_mul,estimate,abs_le] at h₁
  have h₂ : ((survivors f S a m H).card:ℚ) ≤ (survivors f T a m H).card := by
    exact_mod_cast subset_survivors h
  have h₃ := mul_le_mul_of_nonneg_left (density_mono h hs) (Nat.cast_nonneg (α := ℚ) H)
  have h₄ := density_pos hs
  rw [estimate,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) (survivors f S a m H).card,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) H) h₄.le]

theorem band_induction {Z a m H s : ℕ} {f : ℕ → Finset ℕ} {T U : Finset ℕ}
    (hz : 2 ≤ Z) (hb : Base f T Z) (ht : ∀ p ∈ T, Valid f p)
    (hu : ∀ p ∈ U, Valid f p ∧ p ∉ T ∧ p ≤ Z)
    (hm : ∀ p ∈ U ∪ T, p.Coprime m) (hh : Z^(256+s) ≤ H) :
    2^s * estimate f (U ∪ T) a m H ≤ 2*H*(density f T * weight f U) := by
  have hρ := density_pos ht
  induction U using Finset.induction_on generalizing a m H s with
  | empty =>
    simp only [empty_union] at hm ⊢
    simpa [weight] using le_trans (hb a m H s hm hh)
      (show (H:ℚ)*density f T ≤ 2*H*density f T by
        linarith [show (0:ℚ) ≤ H*density f T by positivity])
  | @insert p U hp ih =>
    rw [insert_union] at hm ⊢
    obtain ⟨hv,hpT,hl⟩ := hu p (mem_insert_self ..)
    have hu' := fun q (hq : q ∈ U) => hu q (mem_insert_of_mem hq)
    have hs (q : ℕ) (hq : q ∈ U ∪ T) : Valid f q :=
      (mem_union.mp hq).elim (fun h => (hu' q h).1) (ht q)
    have hpt : p ∉ U ∪ T := by simp [hp,hpT]
    have hS (q : ℕ) (hq : q ∈ insert p (U ∪ T)) : Valid f q := by
      rcases mem_insert.mp hq with rfl|he
      · exact hv
      · exact hs q he
    have hm' := fun q (hq : q ∈ U ∪ T) => hm q (mem_insert_of_mem hq)
    have hw : 1 ≤ weight f U := weight_ge _ _
    have hd := density_mono (subset_union_right (s₁ := U) (s₂ := T)) hs
    have hρw : density f (U ∪ T) ≤ density f T * weight f U :=
      hd.trans (le_mul_of_one_le_right hρ.le hw)
    cases s with
    | zero =>
      rw [pow_zero,one_mul]
      have h := band_zero (a := a) hS (subset_trans subset_union_right (subset_insert ..)) hb hm hh
      apply le_trans h
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (weight_ge ..)
    | succ s =>
      have hmp (q : ℕ) (hq : q ∈ U ∪ T) : q.Coprime (m*p) :=
        (hm' q hq).mul_right ((Nat.coprime_primes (hs q hq).1 hv.1).mpr
          (by rintro rfl; contradiction))
      let w := density f T * weight f U
      have h₁ (j : ℕ) (_ : j < p) :
          2^(s+1) * estimate f (U ∪ T) (a+m*j) (m*p) (len p H j) +
          2^(s+1)*density f (U ∪ T) ≤ 10*((H:ℚ)/p)*w :=
        step_bound hz hv.1.pos hl hh j (by unfold w; positivity) hρw
          (ih hu' hmp (step_size hz hv.1.pos hl hh j).1)
      apply le_trans (extend_error hpt (by positivity) hv (hm p (mem_insert_self ..))
        (ih (a := a) hu' hm' hh) h₁ hs)
      have he : weight f (insert p U) = (1+5*((f p).card:ℚ)/p) * weight f U := prod_insert hp
      rw [he]
      unfold w
      exact le_of_eq (by ring)

theorem extend_band {B a m H s : ℕ} {f : ℕ → Finset ℕ} {T S : Finset ℕ}
    (hb : 1 < B) (ht : T = {p ∈ S | p ≤ B}) (h₀ : Base f T (B^2))
    (hs : ∀ p ∈ S, Valid f p ∧ p ≤ B^2)
    (hm : ∀ p ∈ S, p.Coprime m) (hh : (B^2)^(256+s) ≤ H) :
    2^s * estimate f S a m H ≤ 2^241 * H * density f S := by
  have hst : T ⊆ S := ht ▸ filter_subset ..
  let U := S \ T
  have hu (p : ℕ) (hp : p ∈ U) : Valid f p ∧ B < p ∧ p ≤ B^2 := by
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hl : B < p := lt_of_not_ge fun h => hp' (ht.symm ▸ mem_filter.mpr ⟨hp,h⟩)
    exact ⟨(hs p hp).1,hl,(hs p hp).2⟩
  have he : U ∪ T = S := sdiff_union_of_subset hst
  have hv := fun p (hp : p ∈ U) => (hu p hp).1
  have ht' := fun p (hp : p ∈ T) => (hs p (hst hp)).1
  have hν := density_pos ht'
  have hρ := density_pos (fun p hp => (hs p hp).1)
  have hd : density f S = density f U * density f T := (prod_sdiff hst).symm
  have hw := weight_le hb hu
  have hww : density f T ≤ 2^120 * density f S := by
    rw [hd,← mul_assoc]
    exact le_mul_of_one_le_left hν.le ((weight_density hv).trans
      (mul_le_mul_of_nonneg_right hw (density_pos hv).le))
  have hi := band_induction (U := U) (a := a) (by nlinarith : 2 ≤ B^2) h₀ ht'
    (fun p hp => ⟨(hu p hp).1,(mem_sdiff.mp hp).2,(hu p hp).2.2⟩)
    (m := m) (by rw [he]; exact hm) hh
  rw [he] at hi
  apply le_trans hi
  have h₁ := mul_le_mul hww hw (le_trans (by norm_num) (weight_ge ..)) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  exact le_of_eq (by ring)

def cutoff (j : ℕ) := 2^(2^j)

theorem cutoff_le (j : ℕ) : 1 < cutoff j :=
  one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by positivity)

theorem cutoff_succ (j : ℕ) : cutoff (j+1) = (cutoff j)^2 := by
  unfold cutoff
  rw [pow_succ,pow_mul]

theorem base_of_prev {B : ℕ} {f : ℕ → Finset ℕ} {T : Finset ℕ}
    (ih : ∀ a m H s : ℕ, (∀ p ∈ T, p.Coprime m) → B^(256+s) ≤ H →
      2^s * estimate f T a m H ≤ 2^241 * H * density f T) :
    Base f T (B^2) := by
  intro a m H s hm hh
  rw [← pow_mul,show 2*(256+s) = 256+(256+s+s) by omega] at hh
  have ht := ih a m H (256+s+s) hm hh
  have hn : 0 ≤ estimate f T a m H := abs_nonneg _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℚ) < 2^241)
  rw [← mul_assoc,← mul_assoc,← pow_add]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega)) hn) ht
set_option exponentiation.threshold 4096

theorem sieve_bound (j : ℕ) {S : Finset ℕ} {f : ℕ → Finset ℕ}
    (hs : ∀ p ∈ S, Valid f p ∧ p ≠ 2 ∧ p ≤ cutoff j)
    (a m H s : ℕ) (hm : ∀ p ∈ S, p.Coprime m) (hh : (cutoff j)^(256+s) ≤ H) :
    2^s * estimate f S a m H ≤ 2^241 * H * density f S := by
  induction j generalizing S a m H s with
  | zero =>
    have h : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := hs p hp
      have := h₁.1.two_le
      norm_num [cutoff] at h₃
      omega
    subst S
    simp [estimate,survivors,density]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht (p : ℕ) (hp : p ∈ T) : Valid f p ∧ p ≠ 2 ∧ p ≤ cutoff j := by
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,hl⟩
    rw [cutoff_succ] at hs hh
    exact extend_band (cutoff_le j) rfl (base_of_prev (ih ht))
      (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩) hm hh

theorem sieve_half {S : Finset ℕ} {f : ℕ → Finset ℕ} {a m H j : ℕ}
    (hs : ∀ p ∈ S, Valid f p ∧ p ≠ 2 ∧ p ≤ cutoff j)
    (hm : ∀ p ∈ S, p.Coprime m) (hh : (cutoff j)^498 ≤ H) :
    H*density f S ≤ 2*(survivors f S a m H).card ∧
    2*((survivors f S a m H).card:ℚ) ≤ 3*H*density f S := by
  have h := sieve_bound j hs a m H 242 hm hh
  rw [estimate] at h
  have hl := neg_le_abs ((↑(survivors f S a m H).card : ℚ)-H*density f S)
  have hu := le_abs_self ((↑(survivors f S a m H).card : ℚ)-H*density f S)
  constructor <;> linarith

theorem density_lower (j : ℕ) {S : Finset ℕ} {f : ℕ → Finset ℕ}
    (hs : ∀ p ∈ S, Valid f p ∧ p ≠ 2 ∧ p ≤ cutoff j) :
    1 ≤ 2^(120*j) * density f S := by
  induction j generalizing S with
  | zero =>
    have h : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := hs p hp
      have := h₁.1.two_le
      norm_num [cutoff] at h₃
      omega
    simp [h,density]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht : T ⊆ S := filter_subset ..
    have ht' (p : ℕ) (hp : p ∈ T) : Valid f p ∧ p ≠ 2 ∧ p ≤ cutoff j :=
      ⟨(hs p (ht hp)).1,(hs p (ht hp)).2.1,(mem_filter.mp hp).2⟩
    have hu (p : ℕ) (hp : p ∈ S \ T) :
        Valid f p ∧ cutoff j < p ∧ p ≤ (cutoff j)^2 := by
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      rw [← cutoff_succ]
      exact ⟨(hs p hp).1,lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨hp,h⟩),(hs p hp).2.2⟩
    have hv := fun p (hp : p ∈ S \ T) => (hu p hp).1
    have hk := (weight_density hv).trans (mul_le_mul_of_nonneg_right
      (weight_le (cutoff_le j) hu) (density_pos hv).le)
    have he : density f S = density f (S \ T)*density f T := (prod_sdiff ht).symm
    rw [he,Nat.mul_add,mul_one,pow_add]
    have hi := one_le_mul_of_one_le_of_one_le hk (ih ht')
    apply le_trans hi
    apply le_of_eq
    ring

def primesTo (Z : ℕ) := {p ∈ range (Z+1) | p.Prime ∧ p ≠ 2}

theorem mem_primesTo {p Z : ℕ} : p ∈ primesTo Z ↔ p ≤ Z ∧ p.Prime ∧ p ≠ 2 := by
  simp [primesTo]

theorem many_rough (n j : ℕ) {H : ℕ} (hh : (cutoff j)^498 ≤ H) :
    H ≤ 2 * 2^(120*j) * (candidates n H (primesTo (cutoff j))).card := by
  have hs (p : ℕ) (hp : p ∈ primesTo (cutoff j)) :
      Valid (blocked n) p ∧ p ≠ 2 ∧ p ≤ cutoff j := by
    obtain ⟨hl,hp,h₂⟩ := mem_primesTo.mp hp
    exact ⟨block_valid hp h₂,h₂,hl⟩
  have hm (p : ℕ) (hp : p ∈ primesTo (cutoff j)) : p.Coprime 2 :=
    (Nat.coprime_primes (hs p hp).1.1 Nat.prime_two).mpr (hs p hp).2.1
  have he := (sieve_half (a := phase n) hs hm hh).1
  have h₁ := mul_le_mul_of_nonneg_left (density_lower j hs) (Nat.cast_nonneg (α := ℚ) H)
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : (0:ℚ) ≤ 2^(120*j))
  have h : (H:ℚ) ≤ 2 * 2^(120*j) * (candidates n H (primesTo (cutoff j))).card := by
    unfold candidates
    linarith
  exact_mod_cast h

theorem large_prime {n H Z i p : ℕ} (hn : (2*H)^4 ≤ n)
    (hi : i ∈ candidates n H (primesTo Z)) (hp : p.Prime) (hd : p ∣ residual n i) :
    Z < p := by
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  have hx := (phase_spec hn (mem_range.mp hi)).1
  have h₂ : p ≠ 2 := by rintro rfl; unfold residual at hd; omega
  exact lt_of_not_ge fun h => hs p (mem_primesTo.mpr ⟨h,hp,h₂⟩)
    ((residue_divides hp hx).mpr hd)

theorem residual_bound {n Z : ℕ} (hz : 2 ≤ Z) (hn : n < (2*(Z^2)^498)^4) :
    8*n+1 < Z^3991 := by
  have hc : 128 ≤ Z^7 := Nat.pow_le_pow_left hz 7
  have ht := Nat.mul_le_mul_right (Z^3984) hc
  rw [← pow_add] at ht
  rw [mul_pow,← pow_mul,← pow_mul] at hn
  change n < 16*Z^3984 at hn
  change 128*Z^3984 ≤ Z^3991 at ht
  omega

theorem few_factors {n H Z i : ℕ} (hz : 2 ≤ Z) (hn : (2*H)^4 ≤ n)
    (hn' : n < (2*(Z^2)^498)^4) (hi : i ∈ candidates n H (primesTo Z)) :
    (residual n i).primeFactorsList.length < 3991 := by
  have hl := List.pow_card_le_prod (residual n i).primeFactorsList Z
    (fun p hp => (large_prime hn hi (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).le)
  rw [Nat.prod_primeFactorsList (by unfold residual; omega)] at hl
  apply (Nat.pow_lt_pow_iff_right hz).mp
  exact lt_of_le_of_lt hl (lt_of_le_of_lt (by unfold residual; omega) (residual_bound hz hn'))

theorem choose_level {n : ℕ} (hn : (2*2^498)^4 ≤ n) :
    ∃ j, (2*(cutoff j)^498)^4 ≤ n ∧ n < (2*((cutoff j)^2)^498)^4 := by
  have ht (j : ℕ) : j ≤ (2*(cutoff j)^498)^4 := by
    have h₁ : j < 2^j := Nat.lt_two_pow_self
    have h₂ : 2^j < cutoff j := Nat.lt_two_pow_self
    have h₃ := Nat.le_self_pow (by decide : 498 ≠ 0) (cutoff j)
    exact le_trans (by omega : j ≤ 2*(cutoff j)^498) (Nat.le_self_pow (by decide) _)
  obtain ⟨j,_,hj,hl⟩ := greedy_step (fun j => (2*(cutoff j)^498)^4) ht (i := 0) hn
  rw [cutoff_succ] at hl
  exact ⟨j,hj,hl⟩

theorem rough_count (n j : ℕ) :
    (cutoff j)^377 ≤ (candidates n ((cutoff j)^498) (primesTo (cutoff j))).card := by
  have h₁ : 2^(120*j) ≤ (cutoff j)^120 := by
    unfold cutoff
    rw [← pow_mul,mul_comm 120]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
  have h₂ := Nat.mul_le_mul (cutoff_le j) h₁
  have h₃ := Nat.mul_le_mul_right ((cutoff j)^377) h₂
  rw [← pow_succ' (cutoff j),← pow_add] at h₃
  exact Nat.le_of_mul_le_mul_left (h₃.trans (many_rough n j le_rfl)) (by positivity)

theorem failure_rough {n : ℕ} (hn : (2*2^498)^4 ≤ n) (h : ¬GoalAt n) :
    ∃ (j : ℕ) (I : Finset ℕ), let Z := cutoff j;
      (2*Z^498)^4 ≤ n ∧ n < (2*(Z^2)^498)^4 ∧ Z^377 ≤ I.card+1 ∧
      ∀ i ∈ I, i < Z^498 ∧ (residual n i).primeFactorsList.length < 3991 ∧
        (∀ p, p.Prime → p ∣ residual n i → Z < p) ∧
        (∀ r, r = 3 ∨ r = 5 → ∃ p > Z, Obstruct (n-(phase n+2*i)^4) r p) := by
  classical
  obtain ⟨j,h₁,h₂⟩ := choose_level hn
  let Z := cutoff j
  refine ⟨j,misses n (Z^498) (primesTo Z),h₁,h₂,(rough_count n j).trans (misses_large h),?_⟩
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hl := mem_range.mp (mem_filter.mp hi).1
  obtain ⟨hx,h₀⟩ := phase_spec h₁ hl
  have hh := (obstruction_iff hx h₀).mp he
  refine ⟨hl,few_factors (cutoff_le j) h₁ h₂ hi,fun _ => large_prime h₁ hi,?_⟩
  intro r hr
  have he' : ∃ p, Obstruct (n-(phase n+2*i)^4) r p := by
    rcases hr with rfl|rfl
    · exact hh.1
    · exact hh.2
  obtain ⟨p,hp⟩ := he'
  exact ⟨p,large_prime h₁ hi hp.1.1 (obstruct_bound hp).2.2.1,hp⟩
end Sift

namespace Wave
open Finset
open scoped ComplexConjugate
noncomputable section

def e (x : ℝ) := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem e_add (x y : ℝ) : e (x+y) = e x*e y := by
  simp [e,add_mul,Complex.exp_add]

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  norm_num [e,← Complex.exp_conj]
  rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]

theorem e_sub (x y : ℝ) : e (x-y) = e x*conj (e y) := by
  rw [sub_eq_add_neg,e_add,e_neg]

theorem e_pow (x : ℝ) (n : ℕ) : e (n*x) = e x^n := by
  simp only [e,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

@[simp] theorem e_int (n : ℤ) : e n = 1 := by
  simp [e,Complex.exp_int_mul_two_pi_mul_I]

@[simp] theorem e_norm (x : ℝ) : ‖e x‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (x*(2*Real.pi)) using 2
  simp [e,mul_assoc]

theorem e_one {x : ℝ} : e x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [e,Complex.exp_eq_one_iff]
  have h : (2:ℂ)*Real.pi*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  simp_rw [mul_left_inj' h]
  norm_cast

theorem e_lip (x y : ℝ) : ‖e x-e y‖ ≤ 8*|x-y| := by
  have h : e x-e y = (e (x-y)-1)*e y := by
    rw [sub_mul,one_mul,← e_add,sub_add_cancel]
  rw [h,_root_.norm_mul,e_norm,mul_one]
  have he : e (x-y) = Complex.exp (Complex.I * (((2*Real.pi*(x-y):ℝ):ℂ))) := by
    unfold e
    push_cast
    congr 1
    ring
  rw [he]
  apply le_trans Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem e_mod {q u v : ℕ} (hq : 0 < q) :
    e (((u:ℝ)-v)/q) = 1 ↔ u ≡ v [MOD q] := by
  rw [e_one,Nat.ModEq.comm,Nat.modEq_iff_dvd]
  constructor
  · rintro ⟨n,hn⟩
    rw [div_eq_iff (by positivity),mul_comm (n:ℝ)] at hn
    exact ⟨n,by exact_mod_cast hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [div_eq_iff (by positivity),mul_comm (n:ℝ)]; exact_mod_cast hn⟩

theorem ortho {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    ∑ a ∈ range q, e ((a:ℝ)*(((u:ℝ)-v)/q)) =
    if u ≡ v [MOD q] then (q:ℂ) else 0 := by
  simp_rw [e_pow]
  split
  · rename_i he
    simp [(e_mod hq).mpr he]
  · rename_i he
    have h : e (((u:ℝ)-v)/q)^q = 1 := by
      rw [← e_pow,mul_div_cancel₀ _ (by positivity)]
      exact e_one.mpr ⟨(u:ℤ)-v,by push_cast; rfl⟩
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (mt (e_mod hq).mp he))
    rw [geom_sum_mul,h,sub_self]

theorem sq_norm_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((‖∑ i ∈ s, e (f i)‖^2:ℝ):ℂ) = ∑ i ∈ s, ∑ j ∈ s, e (f i-f j) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
  simp_rw [e_sub]

def wave (s : Finset ℕ) (f : ℕ → ℕ) (t : ℝ) :=
  ∑ x ∈ s, e (t*f x)

theorem wave_norm (s : Finset ℕ) (f : ℕ → ℕ) (t : ℝ) : ‖wave s f t‖ ≤ s.card := by
  unfold wave
  exact le_trans (norm_sum_le ..) (by simp)

theorem ortho_shift {q : ℕ} (hq : 0 < q) (u v : ℕ) (β : ℝ) :
    ∑ a ∈ range q, e (((a:ℝ)/q+β)*u-((a:ℝ)/q+β)*v) =
    if u ≡ v [MOD q] then (q:ℂ)*e (β*u-β*v) else 0 := by
  have ht (a : ℕ) : ((a:ℝ)/q+β)*u-((a:ℝ)/q+β)*v =
      a*(((u:ℝ)-v)/q)+(β*u-β*v) := by ring
  simp_rw [ht,e_add]
  rw [← sum_mul,ortho hq]
  split <;> simp

theorem orthogonality {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (f : ℕ → ℕ) (β : ℝ) :
    ((∑ a ∈ range q, ‖wave s f ((a:ℝ)/q+β)‖^2 : ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if f i ≡ f j [MOD q] then (q:ℂ)*e (β*f i-β*f j) else 0 := by
  rw [Complex.ofReal_sum]
  unfold wave
  simp_rw [sq_norm_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => ortho_shift hq _ _ _

theorem bessel {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (f : ℕ → ℕ) (β : ℝ)
    {K : ℕ} (hk : ∀ i ∈ s, #{j ∈ s | f i ≡ f j [MOD q]} ≤ K) :
    ∑ a ∈ range q, ‖wave s f ((a:ℝ)/q+β)‖^2 ≤ s.card*(K*(q:ℝ)) := by
  have he := congrArg (fun z : ℂ => ‖z‖) (orthogonality hq s f β)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
  rw [he]
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_card_nsmul _ _ ((K:ℝ)*q) ?_) (le_of_eq (nsmul_eq_mul ..))
  intro i hi
  rw [← sum_filter]
  apply le_trans (norm_sum_le ..)
  simp only [_root_.norm_mul,e_norm,mul_one,Complex.norm_natCast,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i hi) (by positivity)

def A (H : ℕ) := wave (range H) (fun i => i^4)

theorem mean_fourth {H L q : ℕ} (hl : 0 < L) (hh : L^2 ∣ H) (hq : L^20 ≤ q) (β : ℝ) :
    (L:ℝ)^2 * ∑ a ∈ range q, ‖A H ((a:ℝ)/q+β)‖^2 ≤ 4*H^2*(q:ℝ) := by
  obtain ⟨R,rfl⟩ := hh
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h₁ (i : ℕ) (_ : i ∈ range (L^2*R)) :
      #{j ∈ range (L^2*R) | i^4 ≡ j^4 [MOD q]} ≤ 4*R := by
    rw [mul_comm (L^2)]
    simp_rw [Nat.ModEq.comm (a := i^4)]
    exact Count.roots (by positivity) (by rw [← pow_mul]; exact hq)
  apply le_trans (mul_le_mul_of_nonneg_left
    (bessel hq' (range (L^2*R)) (fun i => i^4) β h₁) (sq_nonneg _))
  rw [card_range]
  push_cast
  exact le_of_eq (by ring)

theorem A_bound (H : ℕ) (t : ℝ) : ‖A H t‖ ≤ H := by
  simpa only [card_range,A] using (wave_norm (range H) (fun i => i^4) t)

theorem A_diff {H N L : ℕ} {t u : ℝ} (hl : 0 < L) (hn : H^4 ≤ N)
    (he : (L:ℝ)*|t-u| *N ≤ 1) : L*‖A H t-A H u‖ ≤ 8*(H:ℝ) := by
  unfold A wave
  rw [← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Nat.cast_nonneg _))
  rw [mul_sum]
  have h (x : ℕ) (hx : x ∈ range H) :
      (L:ℝ)*‖e (t*(x^4:ℕ))-e (u*(x^4:ℕ))‖ ≤ 8 := by
    apply le_trans (mul_le_mul_of_nonneg_left (e_lip ..) (Nat.cast_nonneg _))
    rw [← sub_mul,abs_mul,Nat.abs_cast]
    have h₁ : ((x^4:ℕ):ℝ) ≤ N := by
      exact_mod_cast le_trans (Nat.pow_le_pow_left (mem_range.mp hx).le 4) hn
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ L*|t-u|)]
  exact le_trans (sum_le_sum h) (by simp [mul_comm])

theorem A_diff_sq {H N L : ℕ} {t u : ℝ} (hl : 0 < L) (hn : H^4 ≤ N)
    (he : (L:ℝ)*|t-u| *N ≤ 1) :
    (L:ℝ)^2*‖A H t‖^2 ≤ 2*L^2*‖A H u‖^2+128*(H:ℝ)^2 := by
  have h₁ := A_diff hl hn he
  have h₂ := mul_le_mul_of_nonneg_left (norm_sub_norm_le (A H t) (A H u))
    (Nat.cast_nonneg (α := ℝ) L)
  have h₃ : (L:ℝ)*‖A H t‖ ≤ L*‖A H u‖+8*H := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) h₃ 2,
    sq_nonneg (L*‖A H u‖-8*(H:ℝ))]

def cell (N L q a k : ℕ) : ℤ := ⌊(L:ℝ)*(k-N*((a:ℝ)/q))⌋

def shift (N L : ℕ) (j : ℤ) := (j:ℝ)/(L*N)

theorem cell_close {N L q a k : ℕ} {j : ℤ} (hn : 0 < N) (hl : 0 < L)
    (hj : cell N L q a k = j) :
    (L:ℝ)*|(k:ℝ)/N-(a/q+shift N L j)| *N ≤ 1 := by
  have h₁ := Int.floor_le ((L:ℝ)*(k-N*((a:ℝ)/q)))
  have h₂ := Int.lt_floor_add_one ((L:ℝ)*(k-N*((a:ℝ)/q)))
  unfold cell at hj
  rw [hj] at h₁ h₂
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),← abs_mul,← abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) N),← abs_mul]
  have he : (L:ℝ)*((k:ℝ)/N-(a/q+shift N L j))*N = L*(k-N*((a:ℝ)/q))-j := by
    unfold shift
    field_simp
    ring
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),he,abs_le]
  constructor <;> linarith

theorem cell_inj {N L q a k t : ℕ} (hl : 0 < L) (he : cell N L q a k = cell N L q a t) :
    k = t := by
  have h₁ (i : ℕ) := Int.floor_le ((L:ℝ)*(i-N*((a:ℝ)/q)))
  have h₂ (i : ℕ) := Int.lt_floor_add_one ((L:ℝ)*(i-N*((a:ℝ)/q)))
  have h₃ := h₁ k
  have h₄ := h₂ k
  unfold cell at he
  rw [he] at h₃ h₄
  have h₅ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  rcases lt_trichotomy k t with h|h|h
  · linarith [h₁ t,h₂ t,mul_le_mul_of_nonneg_left (by exact_mod_cast h : (k:ℝ)+1 ≤ t)
      (Nat.cast_nonneg (α := ℝ) L)]
  · exact h
  · linarith [h₁ t,h₂ t,mul_le_mul_of_nonneg_left (by exact_mod_cast h : (t:ℝ)+1 ≤ k)
      (Nat.cast_nonneg (α := ℝ) L)]

theorem sum_charge {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {F : α → β} {A : α → ℝ} {B : β → ℝ}
    (hm : ∀ i ∈ s, F i ∈ t) (hi : Set.InjOn F s)
    (h : ∀ i ∈ s, A i ≤ B (F i)) (hn : ∀ j ∈ t, 0 ≤ B j) :
    ∑ i ∈ s, A i ≤ ∑ j ∈ t, B j := by
  apply le_trans (sum_le_sum h)
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun i hi _ => hn i hi)

theorem fourth_full {H L q : ℕ} (hl : 0 < L) (hh : L^2 ∣ H) (hq : L^20 ≤ q) (β : ℝ) :
    (L:ℝ)^2 * ∑ a ∈ range (q+1), ‖A H ((a:ℝ)/q+β)‖^2 ≤ 5*H^2*(q:ℝ) := by
  rw [sum_range_succ,mul_add]
  have h₁ : L^2 ≤ q := (Nat.pow_le_pow_right hl (by decide : 2 ≤ 20)).trans hq
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (A_bound H ((q:ℝ)/q+β)) 2
  have h₃ := mul_le_mul (by exact_mod_cast h₁ : (L:ℝ)^2 ≤ q) h₂
    (sq_nonneg _) (Nat.cast_nonneg _)
  linarith [mean_fourth hl hh hq β]

theorem one_offset {H N L q : ℕ} {s : Finset ℕ} {j : ℤ} {a : ℕ → ℕ}
    (hl : 0 < L) (hh : L^2 ∣ H) (hq : L^20 ≤ q) (hn : H^4 ≤ N) (hn' : 0 < N)
    (ha : ∀ k ∈ s, a k ≤ q) (hj : ∀ k ∈ s, cell N L q (a k) k = j) :
    (L:ℝ)^2 * ∑ k ∈ s, ‖A H ((k:ℝ)/N)‖^2 ≤ 266*H^2*(q:ℝ) := by
  have hq₀ : 1 ≤ q := lt_of_lt_of_le (by positivity) hq
  have hm (k : ℕ) (hk : k ∈ s) : a k ∈ range (q+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ha k hk))
  have hi : Set.InjOn a s := by
    intro k hk t ht he
    have e := hj k hk
    rw [he] at e
    exact cell_inj hl (e.trans (hj t ht).symm)
  let F (b : ℕ) := 2*(L:ℝ)^2*‖A H ((b:ℝ)/q+shift N L j)‖^2+128*(H:ℝ)^2
  have hd (k : ℕ) (hk : k ∈ s) : (L:ℝ)^2 * ‖A H ((k:ℝ)/N)‖^2 ≤ F (a k) :=
    A_diff_sq hl hn (cell_close hn' hl (hj k hk))
  rw [mul_sum]
  apply le_trans (sum_charge hm hi hd (fun _ _ => by unfold F; positivity))
  unfold F
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range]
  push_cast
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq₀
  linarith [fourth_full hl hh hq (shift N L j),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (H:ℝ))]

def offsets (L R q : ℕ) : Finset ℤ :=
  let J := ((L*R/q+1:ℕ):ℤ)
  Icc (-J) J

theorem offsets_size {L R q : ℕ} (hl : 0 < L) (hq : q ≤ R) :
    (offsets L R q).card*q ≤ 5*L*R := by
  have h₁ := Nat.div_mul_le_self (L*R) q
  have h₂ : q ≤ L*R := hq.trans (Nat.le_mul_of_pos_left _ hl)
  have he : (offsets L R q).card = 2*(L*R/q)+3 := by
    unfold offsets
    rw [Int.card_Icc]
    omega
  rw [he]
  nlinarith

theorem offset_mem {N L R q a k : ℕ} (hq : 0 < q)
    (ha : |(q:ℤ)*(k:ℕ)-(N:ℤ)*a| ≤ R) :
    cell N L q a k ∈ offsets L R q := by
  have h₁ : |(q:ℝ)*k-(N:ℝ)*a| ≤ R := by exact_mod_cast ha
  have h₂ : (L:ℝ)*R < q*(↑(L*R/q:ℕ)+1) := by exact_mod_cast Nat.lt_mul_div_succ (L*R) hq
  have h₃ : |(L:ℝ)*(k-N*((a:ℝ)/q))| < ↑(L*R/q:ℕ)+1 := by
    rw [show (L:ℝ)*(k-N*((a:ℝ)/q)) = L*(q*k-(N:ℝ)*a)/q by field_simp,
      abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,div_lt_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_lt
      (by rwa [mul_comm _ (q:ℝ)])
  obtain ⟨h₄,h₅⟩ := abs_lt.mp h₃
  unfold offsets cell
  refine mem_Icc.mpr ⟨Int.le_floor.mpr ?_,le_of_lt (Int.floor_lt.mpr ?_)⟩
  · push_cast; exact h₄.le
  · push_cast; exact h₅

open Classical
def Near (N R q k : ℕ) := ∃ a ∈ range (q+1), |(q:ℤ)*k-(N:ℤ)*a| ≤ R
def arc (N R q : ℕ) :=
  {k ∈ range N | Near N R q k}

theorem sum_fibers_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {f : α → ℝ} {C B : ℝ}
    (h : ∀ i ∈ s, g i ∈ t)
    (hb : ∀ j ∈ t, C * ∑ i ∈ s with g i = j, f i ≤ B) :
    C * ∑ i ∈ s, f i ≤ t.card*B := by
  rw [← sum_fiberwise_of_maps_to h,mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hb

theorem arc_bound {N H L R q : ℕ} (hl : 0 < L) (hh : L^2 ∣ H) (hq : L^20 ≤ q)
    (hr : q ≤ R) (hn : H^4 ≤ N) (hn' : 0 < N) :
    (L:ℝ) * ∑ k ∈ arc N R q, ‖A H ((k:ℝ)/N)‖^2 ≤ 1330*H^2*(R:ℝ) := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h (k : ℕ) (hk : k ∈ arc N R q) := (mem_filter.mp hk).2
  unfold Near at h
  choose! a ha hₐ using h
  have hm (k : ℕ) (hk : k ∈ arc N R q) :
      cell N L q (a k) k ∈ offsets L R q := offset_mem hq₀ (hₐ k hk)
  have hb (j : ℤ) (_ : j ∈ offsets L R q) :
      (L:ℝ)^2 * ∑ k ∈ arc N R q with cell N L q (a k) k = j, ‖A H ((k:ℝ)/N)‖^2 ≤
        266*H^2*(q:ℝ) :=
    one_offset (a := a) (j := j) hl hh hq hn hn'
      (fun k hk => Nat.le_of_lt_succ (mem_range.mp (ha k (mem_filter.mp hk).1)))
      (fun _ hk => (mem_filter.mp hk).2)
  have hs : ((offsets L R q).card:ℝ)*q ≤ 5*L*R := by exact_mod_cast offsets_size hl hr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L)
  linarith [sum_fibers_bound hm hb,mul_le_mul_of_nonneg_left hs (sq_nonneg (H:ℝ))]

theorem sum_union_est {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun i _ => hf i))

theorem union_est {α β : Type*} [DecidableEq β] {s : Finset α} {F : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion F, f x ≤ ∑ i ∈ s, ∑ x ∈ F i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact le_trans (sum_union_est hf) (add_le_add (le_refl _) ih)

def major (N R : ℕ) := (Icc 1 R).biUnion (arc N R)

theorem total_arc_bound {N H L R : ℕ} (hl : 0 < L) (hh : L^2 ∣ H) (hr : L^21 ≤ R)
    (hn : H^4 ≤ N) (hn' : 0 < N) :
    (L:ℝ) * ∑ k ∈ major N R, ‖A H ((k:ℝ)/N)‖^2 ≤ 2660*H^2*(R:ℝ)^2 := by
  let F (k : ℕ) := ‖A H ((k:ℝ)/N)‖^2
  let G (q : ℕ) := ∑ k ∈ arc N R q, F k
  have h₁ : ∑ k ∈ major N R, F k ≤ ∑ q ∈ Icc 1 R, G q :=
    union_est (fun _ => sq_nonneg _)
  let S := {q ∈ Icc 1 R | q < L^20}
  let T := {q ∈ Icc 1 R | ¬q < L^20}
  have hs : S.card ≤ L^20 := by
    have hs : S ⊆ range (L^20) := fun q hq => mem_range.mpr (mem_filter.mp hq).2
    simpa using card_le_card hs
  have ht : T.card ≤ R := by
    simpa [T] using card_le_card (show T ⊆ Icc 1 R from filter_subset ..)
  let B := 1330*(H:ℝ)^2*R
  have hb : 0 ≤ B := by unfold B; positivity
  have h₂ : ∑ q ∈ S, G q ≤ (L:ℝ)^20*B := by
    apply le_trans (sum_le_card_nsmul _ _ B ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb
    intro q hq
    obtain ⟨hq,hr⟩ := mem_Icc.mp (mem_filter.mp hq).1
    simpa only [Nat.cast_one,one_mul] using arc_bound (L := 1) (by decide)
      (H := H) (by simp) (by simpa using hq) hr hn hn'
  have h₃ : (L:ℝ) * ∑ q ∈ T, G q ≤ R*B := by
    rw [mul_sum]
    apply le_trans (sum_le_card_nsmul _ _ B ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hb
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    exact arc_bound hl hh (le_of_not_gt he) (mem_Icc.mp hq).2 hn hn'
  have h₄ : ∑ q ∈ S, G q + ∑ q ∈ T, G q = ∑ q ∈ Icc 1 R, G q :=
    sum_filter_add_sum_filter_not _ _ _
  have h₅ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) L)
  have h₆ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (L:ℝ)^21 ≤ R) hb
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  rw [← h₄]
  unfold B at *
  linarith
end
end Wave

namespace Wave
open Finset Classical
open scoped ComplexConjugate
noncomputable section

def aligned (N k c : ℕ) (y : ℕ → ℤ) :=
  ∀ i j : ℕ, (N:ℤ) ∣ (k:ℤ)*c*(i-j:ℤ)-(y i-y j)

theorem enter {N R k q : ℕ} {b : ℤ} (hk : k < N) (hr : R < N) (hq : 0 < q)
    (hq' : q ≤ R) (hb : |b| ≤ R) (hd : (N:ℤ) ∣ (q:ℤ)*k-b) :
    k ∈ major N R := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have h₃ : 0 ≤ a := by
    by_contra! h
    have hx : (N:ℤ)*a ≤ (N:ℤ)*(-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith [show 0 ≤ (q:ℤ)*k by positivity, show (R:ℤ) < N by omega]
  have h₄ : a ≤ q := by
    by_contra! h
    have hx : (N:ℤ)*(q+1) ≤ (N:ℤ)*a :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith [show (R:ℤ) < N by omega, mul_le_mul_of_nonneg_left
      (by omega : (k:ℤ) ≤ N) (Int.natCast_nonneg q)]
  refine mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨hq,hq'⟩,mem_filter.mpr
    ⟨mem_range.mpr hk,a.toNat,mem_range.mpr (by omega),?_⟩⟩
  rw [Int.toNat_of_nonneg h₃,← ha]
  simpa

theorem apart {N R k c i j : ℕ} {y : ℕ → ℤ} (hk : k < N) (hr : R < N)
    (hc : 0 < c) (hm : k ∉ major N R) (hy : aligned N k c y) (h : i < j) :
    (R:ℤ) < c*(j-i:ℤ) ∨ (R:ℤ) < |y j-y i| := by
  by_contra! hb
  have hq : c*(j-i) ≤ R := by exact_mod_cast (show (c:ℤ)*↑(j-i:ℕ) ≤ R by
    rw [Int.ofNat_sub h.le]; exact hb.1)
  apply hm (enter hk hr (show 0 < c*(j-i) by exact Nat.mul_pos hc (by omega)) hq hb.2 ?_)
  rw [Int.natCast_mul,Int.ofNat_sub h.le,show (c:ℤ)*(j-i)*k = k*c*(j-i) by ring]
  exact hy j i

theorem lattice_cross {N Q k c i j l m : ℕ} {y : ℕ → ℤ} (hy : aligned N k c y)
    (hn : 2*Q^2 < N) (h₁ : |(j:ℤ)-i| ≤ Q) (h₂ : |(m:ℤ)-l| ≤ Q)
    (h₃ : |y j-y i| ≤ Q) (h₄ : |y m-y l| ≤ Q) :
    ((j:ℤ)-i)*(y m-y l) = ((m:ℤ)-l)*(y j-y i) := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := N)
  · have hd := dvd_sub (dvd_mul_of_dvd_right (hy j i) ((m:ℤ)-l))
      (dvd_mul_of_dvd_right (hy m l) ((j:ℤ)-i))
    convert hd using 1 <;> first | rfl | ring
  · refine lt_of_le_of_lt (abs_sub ..) ?_
    rw [abs_mul,abs_mul]
    have ha := mul_le_mul h₁ h₄ (abs_nonneg _) (Int.natCast_nonneg _)
    have hb := mul_le_mul h₂ h₃ (abs_nonneg _) (Int.natCast_nonneg _)
    linarith [show 2*(Q:ℤ)^2 < N by exact_mod_cast hn]

theorem strip_axis {N Q k c R : ℕ} {y : ℕ → ℤ} {s : Finset ℕ}
    (hn : 2*Q^2 < N) (hk : k < N) (hr : R < N) (hc : 0 < c)
    (hm : k ∉ major N R) (hy : aligned N k c y)
    (hs : ∀ i ∈ s, i < Q) (ht : ∀ i ∈ s, ∀ j ∈ s, |y j-y i| ≤ Q) :
    (∀ i ∈ s, ∀ j ∈ s, i < j → (R:ℤ) < c*(j-i:ℤ)) ∨
    (∀ i ∈ s, ∀ j ∈ s, i < j → (R:ℤ) < |y j-y i|) := by
  by_cases h : ∀ i ∈ s, ∀ j ∈ s, i < j → (R:ℤ) < c*(j-i:ℤ)
  · exact .inl h
  push Not at h
  obtain ⟨i,hi,j,hj,hij,h₁⟩ := h
  have h₂ := (apart hk hr hc hm hy hij).resolve_left (not_lt.mpr h₁)
  right
  intro l hl m hm' hlm
  by_contra! he
  have h₃ := (apart hk hr hc hm hy hlm).resolve_right (not_lt.mpr he)
  have hv (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) : |(b:ℤ)-a| ≤ Q := by
    have := hs a ha
    have := hs b hb
    rw [abs_le]
    omega
  have hx := congrArg (fun z : ℤ => |z|) (lattice_cross hy hn
    (hv i j hi hj) (hv l m hl hm') (ht i hi j hj) (ht l hl m hm'))
  simp only [abs_mul,abs_of_pos (show 0 < (j:ℤ)-i by omega),
    abs_of_pos (show 0 < (m:ℤ)-l by omega)] at hx
  have h₄ : (j:ℤ)-i < (m:ℤ)-l :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt h₁ h₃) (by positivity)
  exact (ne_of_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₄.le (he.trans_lt h₂)
    (abs_nonneg _) (by omega))) hx

theorem pack_strip {Q R : ℕ} {s : Finset ℕ} {F : ℕ → ℕ} (hr : 0 < R)
    (hm : ∀ i ∈ s, F i ≤ 4*Q)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i < j → (R:ℤ) < |(F j:ℤ)-F i|) :
    s.card * R ≤ 4*Q+R := by
  let G (i : ℕ) := F i/R
  have h₁ : Set.MapsTo G s (range (4*Q/R+1)) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hm i hi)))
  have h₂ : Set.InjOn G s := by
    have h (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (he : G i = G j) : ¬ i < j := by
      intro hij
      have h₁ := Nat.mod_add_div (F i) R
      have h₂ := Nat.mod_add_div (F j) R
      have h₃ := Nat.mod_lt (F i) hr
      have h₄ := Nat.mod_lt (F j) hr
      unfold G at he
      rw [he] at h₁
      exact (not_lt.mpr (abs_le.mpr (by omega))) (hd i hi j hj hij)
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt (h j hj i hi he.symm)) (le_of_not_gt (h i hi j hj he))
  have he := card_le_card_of_injOn G h₁ h₂
  rw [card_range] at he
  have hv := Nat.mul_le_mul_right R he
  rw [add_mul,one_mul] at hv
  exact hv.trans (Nat.add_le_add_right (Nat.div_mul_le_self ..) _)

theorem strip {N Q k c R : ℕ} {y : ℕ → ℤ} {s : Finset ℕ} {b : ℤ}
    (hn : 2*Q^2 < N) (hk : k < N) (hr : R < N) (hr' : 0 < R)
    (hc : 0 < c) (hc' : c ≤ 4) (hm : k ∉ major N R) (hy : aligned N k c y)
    (hs : ∀ i ∈ s, i < Q) (ht : ∀ i ∈ s, b ≤ y i ∧ y i ≤ b+Q) :
    s.card * R ≤ 4*Q+R := by
  have h (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : |y j-y i| ≤ Q :=
    abs_le.mpr (by have := ht i hi; have := ht j hj; omega)
  rcases strip_axis hn hk hr hc hm hy hs h with hx | hx
  · apply pack_strip (F := fun i => c*i) hr' (fun i hi => Nat.mul_le_mul hc' (hs i hi).le)
    intro i hi j hj hij
    push_cast
    rw [← mul_sub]
    exact (hx i hi j hj hij).trans_le (le_abs_self _)
  · apply pack_strip (F := fun i => (y i-b).toNat) hr' (fun i hi => by
      have := ht i hi; omega)
    intro i hi j hj hij
    rw [Int.toNat_of_nonneg (by have := ht j hj; omega),
      Int.toNat_of_nonneg (by have := ht i hi; omega),sub_sub_sub_cancel_right]
    exact hx i hi j hj hij

def G (Q : ℕ) (t : ℝ) := ∑ i ∈ range Q, e (i*t)

theorem G_le (Q : ℕ) (t : ℝ) : ‖G Q t‖ ≤ Q := by
  unfold G
  exact le_trans (norm_sum_le ..) (by simp)

theorem e_lower {t : ℝ} (ht : 2*|t| ≤ 1) :
    4*|t| ≤ ‖e t - 1‖ := by
  have he : e t = Complex.exp (Complex.I * (((2*Real.pi*t:ℝ):ℂ))) := by
    unfold e
    push_cast
    congr 1
    ring
  have hp := Real.pi_pos
  have h₁ : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2),show 2*Real.pi*t/2 = Real.pi*t by ring]
  have h₂ := Real.mul_abs_le_abs_sin h₁
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h₂
  linarith

theorem G_bound {t : ℝ} (Q : ℕ) (ht : 2*|t| ≤ 1) : ‖G Q t‖*|t| ≤ 1 := by
  have he : G Q t * (e t - 1) = e (Q*t)-1 := by
    unfold G
    simp_rw [e_pow]
    exact geom_sum_mul .. 
  have h₁ := norm_sub_le (e (Q*t)) 1
  rw [e_norm,norm_one,← he,_root_.norm_mul] at h₁
  linarith [mul_le_mul_of_nonneg_left (e_lower ht) (norm_nonneg (G Q t))]

theorem G_period {N : ℕ} (hn : 0 < N) (z : ℤ) (Q : ℕ) :
    G Q ((z:ℝ)/N) = G Q ((z.bmod N:ℝ)/N) := by
  have he : (z.bmod N:ℝ) + N*(z.bdiv N:ℝ) = z := by exact_mod_cast Int.bmod_add_bdiv z N
  have h₁ : (z:ℝ)/N = (z.bmod N:ℝ)/N+z.bdiv N := by field_simp; linarith
  unfold G
  simp_rw [e_pow,h₁,e_add,e_int,mul_one]

def zlin (k c w i : ℕ) := (k:ℤ)*c*((i:ℤ)-w)

def coord (N k c w i : ℕ) := (zlin k c w i).bmod N

def bin (N Q k c w i : ℕ) := (coord N k c w i).natAbs/Q

theorem coord_le {N : ℕ} (hn : 0 < N) (k c w i : ℕ) :
    2*|coord N k c w i| ≤ (N:ℤ) := by
  have h₁ := Int.le_bmod (x := zlin k c w i) hn
  have h₂ := Int.bmod_le (x := zlin k c w i) hn
  unfold coord
  rcases le_total 0 ((zlin k c w i).bmod N) with he | he
  · rw [abs_of_nonneg he]; omega
  · rw [abs_of_nonpos he]; omega

theorem coord_aligned (N k c w : ℕ) : aligned N k c (coord N k c w) := by
  intro i j
  refine ⟨(zlin k c w i).bdiv N - (zlin k c w j).bdiv N,?_⟩
  rw [mul_sub]
  have he (t : ℕ) : (N:ℤ)*(zlin k c w t).bdiv N = zlin k c w t - coord N k c w t :=
    by unfold coord; linarith [Int.bmod_add_bdiv (zlin k c w t) N]
  rw [mul_sub (N:ℤ),he,he]
  unfold zlin
  ring

theorem G_bin {N Q : ℕ} (hn : 0 < N) (he : N = 64*Q^2) (k c w i : ℕ) :
    ((bin N Q k c w i:ℝ)+1) * ‖G Q ((zlin k c w i:ℝ)/N)‖ ≤ 65*Q := by
  have hq : 0 < Q := by by_contra! h; simp [show Q = 0 by omega] at he; omega
  let y := coord N k c w i
  let t : ℝ := (y:ℝ)/N
  have h₁ : 2*|(y:ℝ)| ≤ (N:ℝ) := by exact_mod_cast coord_le hn k c w i
  have h₂ : 2*|t| ≤ 1 := by
    unfold t
    rw [abs_div,Nat.abs_cast]
    field_simp
    exact h₁
  have h₃ := G_bound Q h₂
  have h₄ : ‖G Q t‖*|(y:ℝ)| ≤ (N:ℝ) := by
    rw [show t = (y:ℝ)/N from rfl,abs_div,Nat.abs_cast,← mul_div_assoc,div_le_iff₀
      (by positivity),one_mul] at h₃
    exact h₃
  have h₅ : (bin N Q k c w i:ℝ)*Q ≤ |(y:ℝ)| := by
    unfold bin
    change ((y.natAbs/Q:ℕ):ℝ)*Q ≤ |(y:ℝ)|
    have hh : ((y.natAbs:ℝ)) = |(y:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [← hh]
    exact_mod_cast Nat.div_mul_le_self ..
  rw [G_period hn]
  change (_+1)*‖G Q t‖ ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Q)
  linarith [mul_le_mul_of_nonneg_left h₅ (norm_nonneg (G Q t)),
    mul_le_mul_of_nonneg_right (G_le Q t) (Nat.cast_nonneg Q),
    show (N:ℝ) = 64*Q^2 by exact_mod_cast he]

def decay (j : ℕ) : ℝ := 1/((j:ℝ)+1)-1/((j:ℝ)+2)

theorem decay_eq (j : ℕ) : decay j = 1/(((j:ℝ)+1)*(j+2)) := by
  unfold decay
  field_simp
  ring

theorem G_sq {N Q : ℕ} (hn : 0 < N) (he : N = 64*Q^2) (k c w i : ℕ) :
    ‖G Q ((zlin k c w i:ℝ)/N)‖^2 ≤ 8450*Q^2*decay (bin N Q k c w i) := by
  rw [decay_eq,mul_one_div,le_div_iff₀ (by positivity)]
  have h₁ := pow_le_pow_left₀ (by positivity) (G_bin hn he k c w i) 2
  have h₂ := mul_nonneg (sq_nonneg ‖G Q ((zlin k c w i:ℝ)/N)‖)
    (show (0:ℝ) ≤ bin N Q k c w i * ((bin N Q k c w i:ℝ)+1) by positivity)
  linarith

theorem bin_card {N Q k c R : ℕ} (hn : 2*Q^2 < N) (hq : 0 < Q)
    (hk : k < N) (hr : R < N) (hr' : 0 < R) (hrQ : R ≤ 64*Q)
    (hc : 0 < c) (hc' : c ≤ 4) (hm : k ∉ major N R) (w j : ℕ) :
    #{i ∈ range Q | bin N Q k c w i = j} * R ≤ 136*Q := by
  let s := {i ∈ range Q | bin N Q k c w i = j}
  let y := coord N k c w
  have hs (i : ℕ) (hi : i ∈ s) : i < Q := mem_range.mp (mem_filter.mp hi).1
  have ht (i : ℕ) (hi : i ∈ s) : (Q:ℤ)*j ≤ |y i| ∧ |y i| ≤ Q*j+(Q:ℤ) := by
    have h₁ : (y i).natAbs/Q = j := (mem_filter.mp hi).2
    have h₂ := Nat.mod_add_div (y i).natAbs Q
    have h₃ := Nat.mod_lt (y i).natAbs hq
    rw [h₁] at h₂
    rw [← Int.natCast_natAbs,← Int.natCast_mul]
    omega
  have h₁ : #{i ∈ s | 0 ≤ y i} * R ≤ 4*Q+R := by
    apply strip (b := (Q:ℤ)*j) hn hk hr hr' hc hc' hm (coord_aligned N k c w)
      (fun i hi => hs i (mem_filter.mp hi).1)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    simpa only [abs_of_nonneg h] using ht i hi
  have h₂ : #{i ∈ s | ¬ 0 ≤ y i} * R ≤ 4*Q+R := by
    apply strip (b := -((Q:ℤ)*j)-Q) hn hk hr hr' hc hc' hm (coord_aligned N k c w)
      (fun i hi => hs i (mem_filter.mp hi).1)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have h₀ := ht i hi
    rw [abs_of_neg (not_le.mp h)] at h₀
    change _ ≤ y i ∧ y i ≤ _
    omega
  change s.card * R ≤ _
  rw [← card_filter_add_card_filter_not (s := s) (fun i => 0 ≤ y i),add_mul]
  omega

theorem decay_sum (n : ℕ) : ∑ j ∈ range n, decay j ≤ 1 := by
  have h (j : ℕ) : decay j =
      - (1/(((j+1:ℕ):ℝ)+1) - 1/((j:ℝ)+1)) := by
    unfold decay
    push_cast
    ring
  simp_rw [h]
  rw [sum_neg_distrib,sum_range_sub (fun j => 1/((j:ℝ)+1))]
  push_cast
  linarith [show 0 ≤ (1:ℝ)/(n+1) by positivity]

theorem sum_G {N Q k c R : ℕ} (he : N = 64*Q^2) (hq : 0 < Q) (hk : k < N)
    (hr : R < N) (hr' : 0 < R) (hrQ : R ≤ 64*Q) (hc : 0 < c) (hc' : c ≤ 4)
    (hm : k ∉ major N R) (w : ℕ) :
    (R:ℝ) * ∑ i ∈ range Q, ‖G Q ((zlin k c w i:ℝ)/N)‖^2 ≤ 1149200*(Q:ℝ)^3 := by
  have hn : 2*Q^2 < N := by nlinarith
  have hn' : 0 < N := by omega
  have h (i : ℕ) (_ : i ∈ range Q) : bin N Q k c w i ∈ range (N+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply le_trans (Nat.div_le_self ..)
    have he' := coord_le hn' k c w i
    rw [← Int.natCast_natAbs] at he'
    omega
  have hb (j : ℕ) (_ : j ∈ range (N+1)) :
      (R:ℝ) * ∑ i ∈ range Q with bin N Q k c w i = j,
        ‖G Q ((zlin k c w i:ℝ)/N)‖^2 ≤ 1149200*(Q:ℝ)^3*decay j := by
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (8450*Q^2*decay j) ?_)
      (Nat.cast_nonneg _))
    · rw [nsmul_eq_mul]
      have hh : (#{i ∈ range Q | bin N Q k c w i = j}:ℝ)*R ≤ 136*Q := by
        exact_mod_cast bin_card hn hq hk hr hr' hrQ hc hc' hm w j
      have hd : 0 ≤ decay j := by rw [decay_eq]; positivity
      linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Q:ℝ)^2*decay j)]
    · intro i hi
      rw [← (mem_filter.mp hi).2]
      exact G_sq hn' he k c w i
  rw [← sum_fiberwise_of_maps_to h,mul_sum]
  apply le_trans (sum_le_sum hb)
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (decay_sum _)

def pol (d b i : ℕ) := d*i^2 + b*i

def quad (Q d b : ℕ) (t : ℝ) :=
  ∑ p ∈ range Q ×ˢ range Q, ∑ i ∈ range Q, e (t*pol d b (p.1+p.2+i))

theorem norm_cauchy {α : Type*} (s : Finset α) (F : α → ℂ) :
    ‖∑ i ∈ s, F i‖^2 ≤ s.card * ∑ i ∈ s, ‖F i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s F) 2)
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖F i‖)

theorem quad_diff (N Q k d b i w : ℕ) :
    ‖∑ p ∈ range Q ×ˢ range Q,
      e ((k:ℝ)/N*pol d b (p.1+p.2+i)-(k:ℝ)/N*pol d b (p.1+p.2+w))‖ =
        ‖G Q ((zlin k (2*d) w i:ℝ)/N)‖^2 := by
  let t := (zlin k (2*d) w i:ℝ)/N
  let v := (k:ℝ)/N*pol d b i-(k:ℝ)/N*pol d b w
  have h (u z : ℕ) : (k:ℝ)/N*pol d b (u+z+i)-(k:ℝ)/N*pol d b (u+z+w) = v+(u*t+z*t) := by
    unfold t v pol zlin
    push_cast
    ring
  have he : (∑ p ∈ range Q ×ˢ range Q,
      e ((k:ℝ)/N*pol d b (p.1+p.2+i)-(k:ℝ)/N*pol d b (p.1+p.2+w))) = e v*(G Q t*G Q t) := by
    rw [sum_product,G,sum_mul_sum]
    simp_rw [h,e_add,mul_sum]
  rw [he,_root_.norm_mul,e_norm,one_mul,_root_.norm_mul,sq]
 
theorem quad_cauchy (N Q k d b : ℕ) :
    ‖quad Q d b ((k:ℝ)/N)‖^2 ≤
      (Q:ℝ)^2 * ∑ w ∈ range Q, ∑ i ∈ range Q, ‖G Q ((zlin k (2*d) w i:ℝ)/N)‖^2 := by
  let F (p : ℕ × ℕ) (i : ℕ) := (k:ℝ)/N * pol d b (p.1+p.2+i)
  let S := range Q ×ˢ range Q
  unfold quad
  apply le_trans (norm_cauchy S (fun p => ∑ i ∈ range Q, e (F p i)))
  have hc : (S.card:ℝ) = Q^2 := by simp [S,sq]
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ((∑ p ∈ S, ‖∑ i ∈ range Q, e (F p i)‖^2:ℝ):ℂ) =
      ∑ i ∈ range Q, ∑ w ∈ range Q, ∑ p ∈ S, e (F p i-F p w) := by
    rw [Complex.ofReal_sum]
    simp_rw [sq_norm_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have ht := congrArg (fun z : ℂ => ‖z‖) he
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at ht
  rw [ht]
  apply le_trans (norm_sum_le ..)
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply le_trans (norm_sum_le ..)
  exact le_of_eq (sum_congr rfl fun w _ => quad_diff ..)

theorem quad_bound {N Q k R d : ℕ} (he : N = 64*Q^2) (hq : 0 < Q) (hk : k < N)
    (hr : R < N) (hr' : 0 < R) (hrQ : R ≤ 64*Q) (hd : d = 1 ∨ d = 2)
    (hm : k ∉ major N R) (b : ℕ) :
    (R:ℝ) * ‖quad Q d b ((k:ℝ)/N)‖^2 ≤ 1149200*(Q:ℝ)^6 := by
  apply le_trans (mul_le_mul_of_nonneg_left (quad_cauchy ..) (Nat.cast_nonneg _))
  rw [mul_left_comm,mul_sum]
  have h (w : ℕ) (_ : w ∈ range Q) := sum_G he hq hk hr hr' hrQ
    (show 0 < 2*d by omega) (by omega) hm w
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum h) (sq_nonneg _))
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

theorem all_major {N Q k R : ℕ} (he : N = 64*Q^2) (hq : 1 < Q) (hk : k < N)
    (hr : 64*Q ≤ R) : k ∈ major N R := by
  have hn : 0 < N := by omega
  let f (i : ℕ) := i*k%N/Q
  have hm (i : ℕ) (_ : i ∈ range (64*Q+1)) : f i ∈ range (64*Q) := by
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [show 64*Q*Q = N by nlinarith]
    exact Nat.mod_lt _ hn
  obtain ⟨i,hi,j,hj,hij,hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range (64*Q)).card < (range (64*Q+1)).card) hm
  suffices ∀ i j : ℕ, i < j → j < 64*Q+1 → f i = f j → k ∈ major N R by
    rcases lt_or_gt_of_ne hij with h|h
    · exact this i j h (mem_range.mp hj) hf
    · exact this j i h (mem_range.mp hi) hf.symm
  intro i j hij hj hf
  have h₁ := Nat.mod_add_div (i*k%N) Q
  have h₂ := Nat.mod_add_div (j*k%N) Q
  have h₃ := Nat.mod_lt (i*k%N) (by omega : 0 < Q)
  have h₄ := Nat.mod_lt (j*k%N) (by omega : 0 < Q)
  unfold f at hf
  rw [hf] at h₁
  let b := ((j*k%N:ℕ):ℤ) - ((i*k%N:ℕ):ℤ)
  have hb : |b| ≤ (64:ℕ)*Q := by unfold b; rw [abs_le]; omega
  have hd : (N:ℤ) ∣ ((j-i:ℕ):ℤ)*k-b := by
    refine ⟨((j*k/N:ℕ):ℤ)-((i*k/N:ℕ):ℤ),?_⟩
    have h₁ := Nat.mod_add_div (i*k) N
    have h₂ := Nat.mod_add_div (j*k) N
    unfold b
    rw [Int.ofNat_sub hij.le,sub_mul,mul_sub,← Int.natCast_mul,← Int.natCast_mul,
      ← Int.natCast_mul,← Int.natCast_mul]
    omega
  have h₅ : 64*Q < N := by nlinarith
  have h := enter hk h₅ (by omega : 0 < j-i) (by omega) hb hd
  obtain ⟨q,hq,hk⟩ := mem_biUnion.mp h
  obtain ⟨hk,a,ha,he⟩ := mem_filter.mp hk
  exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hr⟩,
    mem_filter.mpr ⟨hk,a,ha,he.trans (by exact_mod_cast hr)⟩⟩

def amp (H Q : ℕ) (t : ℝ) := A H t * quad Q 2 3 t * quad Q 1 0 t

def part (N R : ℕ) := major N (2^21*R) \ major N R

def constantK : ℝ := 2660*2^42*1149200^2

theorem part_point {N H Q R k : ℕ} (he : N = 64*Q^2) (hq : 1 < Q)
    (hr' : 0 < R) (hrQ : R ≤ Q) (hk : k ∈ part N R) :
    (R:ℝ)^2 * ‖amp H Q ((k:ℝ)/N)‖^2 ≤
      1149200^2*Q^12*‖A H ((k:ℝ)/N)‖^2 := by
  obtain ⟨hk,hm⟩ := mem_sdiff.mp hk
  obtain ⟨q,_,hk⟩ := mem_biUnion.mp hk
  have hk' := mem_range.mp (mem_filter.mp hk).1
  have hr : R < N := by nlinarith
  have h₁ := quad_bound he (by omega) hk' hr hr' (by omega) (.inr rfl) hm 3
  have h₂ := quad_bound he (by omega) hk' hr hr' (by omega) (.inl rfl) hm 0
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  unfold amp
  simp only [_root_.norm_mul]
  linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖A H ((k:ℝ)/N)‖)]

theorem part_est {N H Q R L : ℕ} (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hr' : 0 < R) (hrQ : R ≤ Q) (hl : 0 < L) (hd : L^2 ∣ H) (hr : L^21 ≤ R) :
    (L:ℝ)*∑ k ∈ part N R, ‖amp H Q ((k:ℝ)/N)‖^2 ≤ constantK * H^2 * Q^12 := by
  have hn : 0 < N := by rw [he]; positivity
  have h₁ : H^4 ≤ N := by rw [he,hh,← pow_mul,show 2*2=4 by rfl]; omega
  have hr₁ : L^21 ≤ 2^21*R := by omega
  have hl₁ := total_arc_bound hl hd hr₁ h₁ hn
  have h₂ : (L:ℝ) * ∑ k ∈ part N R, ‖A H ((k:ℝ)/N)‖^2 ≤
      2660*H^2*(↑(2^21*R:ℕ):ℝ)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      sdiff_subset (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) hl₁
  have h₃ := sum_le_sum (fun k hk => part_point (H := H) he hq hr' hrQ hk)
  rw [← mul_sum,← mul_sum] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R^2)
  push_cast at h₂
  unfold constantK
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 1149200^2*Q^12)]

def radius (j : ℕ) := 2^(21*j)

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_next (j : ℕ) : radius (j+1) = 2^21*radius j := by
  unfold radius
  rw [Nat.mul_succ,pow_add,mul_comm]

theorem radius_double (j : ℕ) : radius (2*j) = (radius j)^2 := by
  unfold radius
  rw [← pow_mul,show 21*(2*j) = 21*j*2 by ring]

def minor (N j : ℕ) := range N \ major N (radius j)

theorem minor_step {N j : ℕ} :
    minor N j ⊆ part N (radius j) ∪ minor N (j+1) := by
  intro k hk
  simp only [minor,part,radius_next,mem_union,mem_sdiff] at hk ⊢
  tauto

theorem minor_bound {N H Q h j : ℕ} (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1) :
    (2:ℝ)^j * ∑ k ∈ minor N j, ‖amp H Q ((k:ℝ)/N)‖^2 ≤ 2*constantK * H^2 * Q^12 := by
  have hQ : Q = radius (2*h) := by rw [radius_double,hh,hH]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction m generalizing j with
  | zero =>
    have h : j = 2*h+1 := by omega
    have hr : 64*Q ≤ radius j := by rw [h,radius_next,← hQ]; omega
    have hh : minor N j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact (mem_sdiff.mp hk).2 (all_major he hq (mem_range.mp (mem_sdiff.mp hk).1) hr)
    rw [hh,sum_empty,mul_zero]
    unfold constantK
    positivity
  | succ m ih =>
    have hj : j ≤ 2*h := by omega
    have hr : radius j ≤ Q := by
      rw [hQ]
      unfold radius
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hd : (2^j)^2 ∣ H := by
      rw [hH,← pow_mul]
      exact pow_dvd_pow _ (by omega)
    have hs : (2^j)^21 ≤ radius j := by unfold radius; rw [← pow_mul,mul_comm j 21]
    have h₁ := part_est he hq hh (radius_pos j) hr (by positivity) hd hs
    push_cast at h₁
    have h₂ := ih (j := j+1) (by omega)
    rw [pow_succ] at h₂
    let f (k : ℕ) := ‖amp H Q ((k:ℝ)/N)‖^2
    have h₃ : ∑ k ∈ minor N j, f k ≤ ∑ k ∈ part N (radius j), f k +
        ∑ k ∈ minor N (j+1), f k :=
      le_trans (sum_le_sum_of_subset_of_nonneg minor_step (fun _ _ _ => sq_nonneg _))
        (sum_union_est fun _ => sq_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    unfold f
    linarith
end
end Wave

namespace Wave
open Finset Classical
open scoped ComplexConjugate
noncomputable section

def inv (N : ℕ) (F : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range N, F k * e (-((k:ℝ)/N*n))

theorem diag_term {N : ℕ} (hn : 0 < N) (k l : ℕ) (z w : ℂ) :
    ∑ n ∈ range N, z * e (-((k:ℝ)/N*n)) * conj (w * e (-((l:ℝ)/N*n))) =
      if l ≡ k [MOD N] then z*conj w*N else 0 := by
  have he (n : ℕ) : z * e (-((k:ℝ)/N*n)) * conj (w * e (-((l:ℝ)/N*n))) =
      z*conj w * e (n*(((l:ℝ)-k)/N)) := by
    rw [map_mul,show (n:ℝ)*(((l:ℝ)-k)/N) = -(k/N*n)-(-(l/N*n)) by ring,e_sub]
    ring
  simp_rw [he]
  rw [← mul_sum,ortho hn]
  split <;> simp

theorem sq_to_conj (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*conj z := by
  rw [Complex.sq_norm,Complex.mul_conj]

theorem planch {N : ℕ} (hn : 0 < N) (F : ℕ → ℂ) :
    ∑ n ∈ range N, ‖inv N F n‖^2 = (∑ k ∈ range N, ‖F k‖^2) * (N:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [sq_to_conj,inv,map_sum,sum_mul_sum]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  simp_rw [diag_term hn]
  apply sum_eq_single_of_mem k hk _ |>.trans
  · simp [Nat.ModEq]
  · intro l hl he
    have hn : ¬l ≡ k [MOD N] := by
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hl),
        Nat.mod_eq_of_lt (mem_range.mp hk)] using he
    simp [hn]

def count {α : Type*} (S : Finset α) (f : α → ℕ) (N n : ℕ) :=
  #{x ∈ S | f x ≡ n [MOD N]}

def signal {α : Type*} (S : Finset α) (f : α → ℕ) (t : ℝ) := ∑ x ∈ S, e (t*f x)

theorem inversion {α : Type*} (S : Finset α) (f : α → ℕ) {N : ℕ} (hn : 0 < N) (n : ℕ) :
    inv N (fun k => signal S f ((k:ℝ)/N)) n = (count S f N n:ℂ)*N := by
  have h (k : ℕ) (x : α) :
      e ((k:ℝ)/N*f x) * e (-((k:ℝ)/N*n)) = e (k*(((f x:ℝ)-n)/N)) := by
    rw [← e_add]
    congr 1
    ring
  unfold inv signal
  simp_rw [sum_mul,h]
  rw [sum_comm]
  simp_rw [ortho hn]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def changeBy (N u k : ℕ) := e (-((k:ℝ)/N*u))-1

theorem shift_transform {α : Type*} (S : Finset α) (f : α → ℕ) {N : ℕ} (hn : 0 < N)
    (n u : ℕ) : inv N (fun k => signal S f ((k:ℝ)/N) * changeBy N u k) n =
    ((count S f N (n+u):ℂ)-count S f N n)*N := by
  rw [sub_mul,← inversion S f hn,← inversion S f hn]
  unfold inv
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold changeBy
  rw [Nat.cast_add,mul_add,neg_add,e_add]
  ring

theorem shift_energy {α : Type*} (S : Finset α) (f : α → ℕ) {N : ℕ} (hn : 0 < N) (u : ℕ) :
    (N:ℝ) * ∑ n ∈ range N, ((count S f N (n+u):ℝ)-count S f N n)^2 =
      ∑ k ∈ range N, ‖signal S f ((k:ℝ)/N) * changeBy N u k‖^2 := by
  have h := planch hn (fun k => signal S f ((k:ℝ)/N) * changeBy N u k)
  apply mul_right_cancel₀ (by positivity : (N:ℝ) ≠ 0)
  rw [← h,mul_comm (N:ℝ),mul_assoc,← sq,sum_mul]
  apply sum_congr rfl
  intro n _
  rw [shift_transform S f hn,_root_.norm_mul,Complex.norm_natCast,mul_pow]
  exact congrArg (fun a => a*(N:ℝ)^2) (by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs])

theorem shift_le (N u k : ℕ) : ‖changeBy N u k‖ ≤ 2 := by
  unfold changeBy
  exact le_trans (norm_sub_le ..) (by simp; norm_num)

theorem shift_small {N R u k : ℕ} (hn : 0 < N) (hr : 0 < R) (hk : k ∈ major N R)
    (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u) :
    (R:ℝ)^2 * ‖changeBy N u k‖ ≤ 8 := by
  obtain ⟨q,hq,hk⟩ := mem_biUnion.mp hk
  obtain ⟨_,a,_,he⟩ := mem_filter.mp hk
  obtain ⟨v,hv⟩ := hd q hq
  have h₁ : (q:ℝ)*v = u := by exact_mod_cast hv.symm
  have h₂ : |(q:ℝ)*k-(N:ℝ)*a| ≤ R := by exact_mod_cast he
  have h₃ : (v:ℝ)*R^3 ≤ N := by
    have h₄ : v ≤ u := hv ▸ Nat.le_mul_of_pos_left _ (mem_Icc.mp hq).1
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ h₄) hu
  have h₅ : e (-((a:ℝ)*v)) = 1 := e_one.mpr ⟨-((a:ℤ)*v),by push_cast; rfl⟩
  unfold changeBy
  rw [← h₅]
  apply le_trans (mul_le_mul_of_nonneg_left (e_lip ..) (sq_nonneg _))
  rw [← h₁,show -((k:ℝ)/N*(q*v))-(-(a*v)) = -((q*k-(N:ℝ)*a)*v)/N by field_simp; ring,
    abs_div,abs_neg,abs_mul,Nat.abs_cast,Nat.abs_cast]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (v:ℝ)*R^2 by positivity)]

theorem quad_size (Q d b : ℕ) (t : ℝ) : ‖quad Q d b t‖ ≤ (Q:ℝ)^3 := by
  unfold quad
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_card_nsmul _ _ (Q:ℝ) ?_)
  · rw [nsmul_eq_mul,card_product,card_range]
    push_cast
    exact le_of_eq (by ring)
  · intro p _
    exact le_trans (norm_sum_le ..) (by simp)

theorem amp_size (Q H : ℕ) (t : ℝ) : ‖amp H Q t‖ ≤ ‖A H t‖ * Q^6 := by
  unfold amp
  rw [_root_.norm_mul,_root_.norm_mul,mul_assoc,show (Q:ℝ)^6 = Q^3*Q^3 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (quad_size ..) (quad_size ..)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)

theorem major_error {N R u H Q : ℕ} (hn : 0 < N) (hn' : H^4 ≤ N) (hr : 0 < R)
    (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u) :
    (R:ℝ)^2 * ∑ k ∈ major N R, ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2 ≤
      170240*(H:ℝ)^2*Q^12 := by
  have h₁ (k : ℕ) (hk : k ∈ major N R) : (R:ℝ)^4 * ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2
      ≤ 64*Q^12*‖A H ((k:ℝ)/N)‖^2 := by
    rw [_root_.norm_mul]
    have h := mul_le_mul (amp_size Q H ((k:ℝ)/N)) (shift_small hn hr hk hu hd)
      (by positivity) (by positivity)
    linarith [pow_le_pow_left₀ (by positivity) h 2]
  have h₂ := sum_le_sum h₁
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ := total_arc_bound (L := 1) (R := R) (by decide) (by simp)
    (by simpa using (show 1 ≤ R from hr)) hn' hn
  rw [Nat.cast_one,one_mul] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R^2)
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 64*Q^12)]

def shiftK := 170240+8*constantK

theorem shift_amp {N H Q h j u : ℕ} (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1) (hu : u*(radius j)^3 ≤ N)
    (hd : ∀ q ∈ Icc 1 (radius j), q ∣ u) :
    (2:ℝ)^j * ∑ k ∈ range N, ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2 ≤
      shiftK * H^2 * Q^12 := by
  have hn : 0 < N := he ▸ by positivity
  have hn' : H^4 ≤ N := by rw [he,hh,← pow_mul,show 2*2=4 by rfl]; omega
  let F (k : ℕ) := ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2
  have hr : (2:ℝ)^j ≤ (radius j:ℝ)^2 := by
    unfold radius
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (2:ℝ)^j * ∑ k ∈ major N (radius j), F k ≤ 170240*H^2*Q^12 :=
    le_trans (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun _ _ => sq_nonneg _)))
      (major_error hn hn' (radius_pos j) hu hd)
  have h₂ : ∑ k ∈ minor N j, F k ≤ 4 * ∑ k ∈ minor N j, ‖amp H Q ((k:ℝ)/N)‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    unfold F
    rw [_root_.norm_mul,mul_pow,mul_comm]
    have ht := pow_le_pow_left₀ (norm_nonneg _) (shift_le N u k) 2
    exact mul_le_mul_of_nonneg_right (by norm_num at ht; exact ht) (sq_nonneg _)
  have h₃ : range N ⊆ major N (radius j) ∪ minor N j := by
    intro k hk
    simp [minor,hk]
  have h₄ : ∑ k ∈ range N, F k ≤ ∑ k ∈ major N (radius j), F k + ∑ k ∈ minor N j, F k :=
    le_trans (sum_le_sum_of_subset_of_nonneg h₃ (fun _ _ _ => sq_nonneg _))
      (sum_union_est (fun _ => sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  unfold shiftK
  linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^j),
    minor_bound he hq hh hH hj]

abbrev Tri := (ℕ × ℕ) × ℕ
abbrev Entry := ℕ × Tri × Tri

def total (t : Tri) := t.1.1+t.1.2+t.2
def triples (Q : ℕ) := (range Q ×ˢ range Q) ×ˢ range Q
def region (H Q : ℕ) := range H ×ˢ (triples Q ×ˢ triples Q)
def value (p : Entry) := p.1^4 + pol 2 3 (total p.2.1) + pol 1 0 (total p.2.2)
def W (H Q N n : ℕ) := count (region H Q) value N n

theorem signal_amp (H Q : ℕ) (t : ℝ) : signal (region H Q) value t = amp H Q t := by
  have h (d b : ℕ) : quad Q d b t = ∑ p ∈ triples Q, e (t*pol d b (total p)) := by
    rw [triples,sum_product]
    rfl
  unfold amp
  rw [h,h,mul_assoc,A,wave,sum_mul_sum]
  unfold signal region
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_product]
  simp only [value,Nat.cast_add,mul_add,e_add,mul_sum,mul_assoc]

theorem W_shift {N H Q h j u : ℕ} (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1) (hu : u*(radius j)^3 ≤ N)
    (hd : ∀ q ∈ Icc 1 (radius j), q ∣ u) :
    (2:ℝ)^j * (N * ∑ n ∈ range N, ((W H Q N (n+u):ℝ)-W H Q N n)^2) ≤
      shiftK * H^2 * Q^12 := by
  have hn : 0 < N := he ▸ by positivity
  unfold W
  rw [shift_energy _ _ hn]
  simp_rw [signal_amp]
  exact shift_amp he hq hh hH hj hu hd

theorem total_lt {t : Tri} {Q : ℕ} (ht : t ∈ triples Q) : total t < 3*Q := by
  simp only [triples,mem_product,mem_range] at ht
  unfold total
  omega

theorem value_lt {p : Entry} {N H Q : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hp : p ∈ region H Q) : value p < N := by
  obtain ⟨hx,hi,hz⟩ := (show p.1 < H ∧ p.2.1 ∈ triples Q ∧ p.2.2 ∈ triples Q by
    simpa only [region,mem_product,mem_range] using hp)
  have h₁ : p.1^4 < Q^2 := by
    rw [hh,← pow_mul]
    exact Nat.pow_lt_pow_left hx (by decide)
  have h₂ := total_lt hi
  have h₃ := total_lt hz
  unfold value pol
  nlinarith [Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0),
    Nat.pow_lt_pow_left h₃ (by decide : 2 ≠ 0)]

theorem value_P (p : Entry) : P (value p + 1) p.1 (2*total p.2.1+1) := by
  let i := total p.2.1
  have ht : (2*i+1)*(2*i+1+1)/2 = 2*i^2+3*i+1 := by
    rw [show (2*i+1)*(2*i+1+1) = (2*i^2+3*i+1)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  refine ⟨by omega,total p.2.2,.inl ?_⟩
  unfold i at ht
  rw [ht]
  unfold value pol
  ring

theorem W_small {N H Q n : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n < N) (h : ¬GoalAt (n+1)) : W H Q N n ≤ Q^4 := by
  let S := {p ∈ region H Q | value p ≡ n [MOD N]}
  let T := range Q ×ˢ range Q
  let f (p : Entry) := (p.2.1.1,p.2.2.1)
  have h₀ (p : Entry) (hp : p ∈ S) : value p = n :=
    (mem_filter.mp hp).2.eq_of_lt_of_lt (value_lt he hh (mem_filter.mp hp).1) hn
  have hm : Set.MapsTo f S (↑(T ×ˢ T) : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro p hp
    obtain ⟨_,hi,hz⟩ := show p.1 ∈ range H ∧ p.2.1 ∈ triples Q ∧ p.2.2 ∈ triples Q by
      simpa only [region,mem_product] using (mem_filter.mp hp).1
    exact mem_product.mpr ⟨(mem_product.mp hi).1,(mem_product.mp hz).1⟩
  have hi : Set.InjOn f S := by
    intro p hp r hr hpr
    have h₁ := value_P p
    have h₂ := value_P r
    rw [h₀ p hp] at h₁
    rw [h₀ r hr] at h₂
    have hd : ¬(p.1 ≠ r.1 ∨ 2*total p.2.1+1 ≠ 2*total r.2.1+1) :=
      fun hne => h (ofTwo h₁ h₂ hne)
    push Not at hd
    have he₁ : total p.2.1 = total r.2.1 := by omega
    have hv := (h₀ p hp).trans (h₀ r hr).symm
    unfold value at hv
    rw [hd.1,he₁] at hv
    have he₂ : total p.2.2 = total r.2.2 := by
      apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
      simpa [pol] using hv
    have ht : ∀ s t : Tri, s.1 = t.1 → total s = total t → s = t := by
      intro s t h₁ h₂
      unfold total at h₂
      rw [h₁] at h₂
      exact Prod.ext h₁ (Nat.add_left_cancel h₂)
    exact Prod.ext hd.1 (Prod.ext (ht _ _ ((Prod.mk.inj hpr).1) he₁)
      (ht _ _ ((Prod.mk.inj hpr).2) he₂))
  have hcard := card_le_card_of_injOn f hm hi
  have ht : (T ×ˢ T).card = Q^4 := by simp [T]; ring
  exact le_trans hcard ht.le
end
end Wave

namespace Wave
open Finset
noncomputable section

open Polynomial in
theorem conic_start {p : ℕ} [h : Fact p.Prime] (hp : p ≠ 2)
    (h₈ : (8 : ZMod p) ≠ 0) (r : ZMod p) : ∃ a b : ZMod p, a^2+8*b^2 = r := by
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C 8 * (X^2 - C (r/8))
  have hf : f.degree = 2 := degree_X_pow 2
  have hg : g.degree = 2 := by
    rw [show g = C 8 * (X^2-C (r/8)) from rfl,degree_C_mul h₈]
    exact degree_X_pow_sub_C (by decide : 0 < 2) _
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic hf hg (by
    rw [ZMod.card]; exact (h.out.eq_two_or_odd.resolve_left hp))
  simp [f,g,mul_sub,mul_div_cancel₀ _ h₈] at he
  exact ⟨a,b,by linear_combination he⟩

variable {K : Type*} [Field K]

def turn (a b t : K) : K × K :=
  (((1-8*t^2)*a-16*t*b)/(1+8*t^2), ((1-8*t^2)*b+2*t*a)/(1+8*t^2))

theorem turn_eq (a b t : K) (ht : 1+8*t^2 ≠ 0) :
    (turn a b t).1^2 + 8*(turn a b t).2^2 = a^2 + 8*b^2 := by
  unfold turn
  dsimp
  field_simp
  ring

theorem turn_inv (a b t : K) (h₂ : (2:K) ≠ 0) (h : a^2+8*b^2 ≠ 0) (ht : 1+8*t^2 ≠ 0) :
    (a*(turn a b t).2-b*(turn a b t).1) /
      (a*(turn a b t).1+8*b*(turn a b t).2+(a^2+8*b^2)) = t := by
  have h₁ : a*(turn a b t).1+8*b*(turn a b t).2+(a^2+8*b^2) =
      2*(a^2+8*b^2)/(1+8*t^2) := by
    unfold turn
    dsimp
    field_simp
    ring
  rw [h₁,div_eq_iff (div_ne_zero (mul_ne_zero h₂ h) ht)]
  unfold turn
  dsimp
  field_simp
  ring

theorem sq_count {K : Type*} [Field K] [Fintype K] [DecidableEq K] (r : K) :
    #{x : K | x^2 = r} ≤ 2 := by
  have he : ({x : K | x^2 = r} : Finset K) = Polynomial.nthRootsFinset 2 r := by
    ext x
    simp
  rw [he,Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)

def conics (p : ℕ) [NeZero p] (r : ZMod p) :=
  {v ∈ (univ : Finset (ZMod p × ZMod p)) | v.1^2 + 8*v.2^2 = r ∧ v.1 ≠ 0}

theorem nonzero_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : (2:ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := fun hd => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

theorem conic_size {p : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2) {r : ZMod p} (hr : r ≠ 0) :
    p ≤ (conics p r).card + 4 := by
  have h₂' := nonzero_two hp.out h₂
  have h₈ : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p) = 2^3 by norm_num]; exact pow_ne_zero 3 h₂'
  obtain ⟨a,b,he⟩ := conic_start h₂ h₈ r
  have h₀ : a^2+8*b^2 ≠ 0 := he ▸ hr
  let S := {t ∈ (univ : Finset (ZMod p)) | ¬ 1+8*t^2 = 0}
  let T := {v ∈ (univ : Finset (ZMod p × ZMod p)) | v.1^2 + 8*v.2^2 = r}
  have hs : p ≤ S.card + 2 := by
    have hbad : {t ∈ (univ : Finset (ZMod p)) | 1+8*t^2 = 0} ⊆ ({t ∈ (univ : Finset (ZMod p)) | t^2 = -1/8} : Finset _) := by
      intro t ht
      have hh := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [eq_div_iff h₈]; linear_combination hh⟩
    have hh := (card_le_card hbad).trans (sq_count _)
    have hu := card_filter_add_card_filter_not (s := univ) (fun t : ZMod p => 1+8*t^2 = 0)
    rw [card_univ,ZMod.card] at hu
    unfold S
    omega
  have ht : S.card ≤ T.card := by
    apply card_le_card_of_injOn (turn a b)
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(turn_eq a b t (mem_filter.mp ht).2).trans he⟩
    · intro t ht u hu h
      have h₁ := turn_inv a b t h₂' h₀ (mem_filter.mp ht).2
      rw [h,turn_inv a b u h₂' h₀ (mem_filter.mp hu).2] at h₁
      exact h₁.symm
  have hbad : #{v ∈ T | v.1 = 0} ≤ 2 := by
    apply le_trans _ (sq_count (r/8))
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      have he := (mem_filter.mp hv).2
      rw [hv'] at he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [eq_div_iff h₈]
      simpa [mul_comm] using he
    · intro v hv w hw he
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he
  have he' : conics p r = {v ∈ T | ¬v.1 = 0} := by ext; simp [conics,T]
  have hu := card_filter_add_card_filter_not (s := T) (fun v => v.1 = 0)
  rw [← he'] at hu
  omega

abbrev Arg := ℕ × ℕ × ℕ

def poly (x i z : ℕ) := x^4+(2*i^2+3*i)+z^2

def tab (D n : ℕ) :=
  {t ∈ range D ×ˢ range D ×ˢ range D |
    poly t.1 t.2.1 t.2.2 ≡ n [MOD D] ∧ D.Coprime (4*t.2.1+3)}

theorem mem_tab {D n : ℕ} {t : Arg} :
    t ∈ tab D n ↔ t.1 < D ∧ t.2.1 < D ∧ t.2.2 < D ∧
      poly t.1 t.2.1 t.2.2 ≡ n [MOD D] ∧ D.Coprime (4*t.2.1+3) := by
  simp [tab,and_assoc]

theorem fiber_mult {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : α → β) (c : ℕ) (h : ∀ b ∈ t, c ≤ #{a ∈ s | g a = b}) :
    t.card*c ≤ s.card := by
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at hh
  exact le_trans hh (card_filter_le ..)

theorem tab_fiber {p n x : ℕ} [hp : Fact p.Prime] (h₂ : p ≠ 2) (hx : x < p)
    (hx' : (8*(n:ZMod p)+9-8*(x:ZMod p)^4) ≠ 0) :
    p-4 ≤ #{t ∈ tab p n | t.1 = x} := by
  let r := 8*(n:ZMod p)+9-8*(x:ZMod p)^4
  have h₁ := nonzero_two hp.out h₂
  have h₄ : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2^2 by norm_num]; exact pow_ne_zero 2 h₁
  have h₈ : (8:ZMod p) ≠ 0 := by rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero 3 h₁
  have h : p-4 ≤ (conics p r).card := Nat.sub_le_iff_le_add.mpr (conic_size h₂ hx')
  let i (a : ZMod p) := ((a-3)/4).val
  have hi (a : ZMod p) : 4*(i a:ZMod p)+3 = a := by
    unfold i
    rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ h₄,sub_add_cancel]
  apply le_trans h
  apply card_le_card_of_injOn (fun v : ZMod p × ZMod p => (x,i v.1,v.2.val))
  · intro v hv
    obtain ⟨he,hv⟩ := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_tab.mpr ⟨hx,ZMod.val_lt _,ZMod.val_lt _,?_,?_⟩,rfl⟩
    · rw [← ZMod.natCast_eq_natCast_iff]
      change (poly x (i v.1) v.2.val:ZMod p) = n
      unfold poly
      push_cast
      rw [ZMod.natCast_zmod_val v.2]
      apply mul_left_cancel₀ h₈
      unfold r at he
      rw [← hi v.1] at he
      linear_combination he
    · rw [hp.out.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
      change (↑(4*i v.1+3:ℕ) : ZMod p) ≠ 0
      push_cast
      rwa [hi]
  · intro v _ w _ he
    have hi' := (Prod.mk.inj (Prod.mk.inj he).2)
    refine Prod.ext ?_ (ZMod.val_injective p hi'.2)
    rw [← hi v.1,← hi w.1,hi'.1]

def loss (p : ℕ) := if p = 2 then 0 else min 4 (p-1)

theorem tab_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (p-loss p)^2 ≤ (tab p n).card := by
  have hn : tab p n = tab p (n%p) := by ext t; simp [mem_tab,Nat.ModEq]
  by_cases h₂ : p = 2
  · rw [hn,h₂]
    have h : ∀ i : Fin 2, (2-loss 2)^2 ≤ (tab 2 i.val).card := by decide +kernel
    exact h ⟨_,Nat.mod_lt _ (by decide)⟩
  by_cases h₃ : p = 3
  · rw [hn,h₃]
    have h : ∀ i : Fin 3, (3-loss 3)^2 ≤ (tab 3 i.val).card := by decide +kernel
    exact h ⟨_,Nat.mod_lt _ (by decide)⟩
  have h₅ : 5 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  let S := range p \ Sift.blocked (n+1) p
  have hs : p-4 ≤ S.card := by
    have hv := (Sift.block_valid (n := n+1) hp h₂).2.1
    have h := le_card_sdiff (Sift.blocked (n+1) p) (range p)
    rw [card_range] at h
    unfold S
    omega
  rw [show loss p = 4 by simp [loss,h₂]; omega,sq]
  apply le_trans (Nat.mul_le_mul_right (p-4) hs)
  apply fiber_mult (tab p n) S Prod.fst
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  apply tab_fiber h₂ (mem_range.mp hx)
  intro he
  apply hx'
  refine mem_filter.mpr ⟨hx,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  linear_combination -he

theorem poly_congr {D x i z y j w : ℕ} (hx : x ≡ y [MOD D]) (hi : i ≡ j [MOD D])
    (hz : z ≡ w [MOD D]) : poly x i z ≡ poly y j w [MOD D] :=
  ((hx.pow 4).add (((hi.pow 2).mul_left 2).add (hi.mul_left 3))).add (hz.pow 2)

theorem coprime_congr {D i j : ℕ} (hi : i ≡ j [MOD D])
    (h : D.Coprime (4*j+3)) : D.Coprime (4*i+3) := by
  have he : (4*i+3)%D = (4*j+3)%D := (hi.mul_left 4).add_right 3
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,he,← Nat.gcd_rec]
  exact h

theorem tab_mul {D M : ℕ} (hd : 0 < D) (hm : 0 < M) (hc : D.Coprime M) (n : ℕ) :
    (tab D n).card * (tab M n).card ≤ (tab (D*M) n).card := by
  let J (a b : ℕ) : ℕ := (Nat.chineseRemainder hc a b).val
  have h₁ (a b : ℕ) : J a b ≡ a [MOD D] := (Nat.chineseRemainder hc a b).property.1
  have h₂ (a b : ℕ) : J a b ≡ b [MOD M] := (Nat.chineseRemainder hc a b).property.2
  have h₃ (a b : ℕ) : J a b < D*M := Nat.chineseRemainder_lt_mul hc a b hd.ne' hm.ne'
  have hin {a b x y : ℕ} (ha : a < D) (hb : b < M) (hx : x < D) (hy : y < M)
      (he : J a b = J x y) : a = x ∧ b = y := by
    have hv := h₁ a b
    have hw := h₂ a b
    rw [he] at hv hw
    exact ⟨(hv.symm.trans (h₁ x y)).eq_of_lt_of_lt ha hx,
      (hw.symm.trans (h₂ x y)).eq_of_lt_of_lt hb hy⟩
  rw [← card_product]
  apply card_le_card_of_injOn (fun t : Arg × Arg =>
    (J t.1.1 t.2.1,J t.1.2.1 t.2.2.1,J t.1.2.2 t.2.2.2))
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    obtain ⟨_,_,_,he,hf⟩ := mem_tab.mp ha
    obtain ⟨_,_,_,hg,hh⟩ := mem_tab.mp hb
    exact mem_tab.mpr ⟨h₃ ..,h₃ ..,h₃ ..,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(poly_congr (h₁ ..) (h₁ ..) (h₁ ..)).trans he,
       (poly_congr (h₂ ..) (h₂ ..) (h₂ ..)).trans hg⟩,
      (coprime_congr (h₁ ..) hf).mul_left (coprime_congr (h₂ ..) hh)⟩
  · rintro ⟨⟨a,i,z⟩,⟨b,j,w⟩⟩ ht ⟨⟨a',i',z'⟩,⟨b',j',w'⟩⟩ ht' e
    simp only [mem_coe,mem_product,mem_tab,Prod.mk.injEq] at ht ht' e ⊢
    have h₁ := hin ht.1.1 ht.2.1 ht'.1.1 ht'.2.1 e.1
    have h₂ := hin ht.1.2.1 ht.2.2.1 ht'.1.2.1 ht'.2.2.1 e.2.1
    have h₃ := hin ht.1.2.2.1 ht.2.2.2.1 ht'.1.2.2.1 ht'.2.2.2.1 e.2.2
    tauto

theorem digit_poly {p D n x i z : ℕ} (hp : p.Prime) (hd : p ∣ D)
    (he : poly x i z ≡ n [MOD D]) (hc : D.Coprime (4*i+3)) :
    ∃ j < p, poly x (i+D*j) z ≡ n [MOD D*p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp he
  have h₀ : ((↑(4*i+3:ℕ)):ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd))
  let j := ((b:ZMod p)/(↑(4*i+3:ℕ))).val
  have hj : ((↑(4*i+3:ℕ)):ZMod p)*j = b := by
    unfold j
    rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ h₀]
  have hdp : (D:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
  have hv : (p:ℤ) ∣ b-(4*i+3:ℤ)*j-2*D*j^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hj ⊢
    rw [hj,hdp]
    ring
  refine ⟨j,ZMod.val_lt _,Nat.modEq_iff_dvd.mpr ?_⟩
  rw [Nat.cast_mul]
  have h₁ : (n:ℤ)-poly x (i+D*j) z = D*(b-(4*i+3:ℤ)*j-2*D*j^2) := by
    unfold poly at hb ⊢
    push_cast at hb ⊢
    linear_combination hb
  rw [h₁]
  exact mul_dvd_mul_left _ hv

theorem digit_lt {i j D p : ℕ} (hi : i < D) (hj : j < p) : i+D*j < D*p :=
  calc
    _ < D*(j+1) := by rw [mul_add,mul_one]; omega
    _ ≤ D*p := Nat.mul_le_mul_left D hj

theorem digit_mod (i D j : ℕ) : i+D*j ≡ i [MOD D] := Nat.add_mul_mod_self_left ..

theorem tab_lift {p D : ℕ} (hp : p.Prime) (hd : p ∣ D) (n : ℕ) :
    (tab D n).card*p^2 ≤ (tab (D*p) n).card := by
  let F (a : Arg) : Arg := (a.1%D,a.2.1%D,a.2.2%D)
  apply fiber_mult _ _ F
  rintro ⟨x,i,z⟩ ht
  obtain ⟨hx,hi,hz,he,hc⟩ := mem_tab.mp ht
  have h (a b : ℕ) := digit_poly hp hd
    ((poly_congr (digit_mod x D a) (Nat.ModEq.refl i) (digit_mod z D b)).trans he) hc
  choose j hj hje using h
  let g (v : ℕ × ℕ) : Arg := (x+D*v.1,i+D*j v.1 v.2,z+D*v.2)
  conv_lhs => rw [sq,← card_range p,← card_product]
  apply card_le_card_of_injOn g
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp hv
    have hc' := coprime_congr (digit_mod i D (j v.1 v.2)) hc
    refine mem_filter.mpr ⟨mem_tab.mpr ⟨digit_lt hx (mem_range.mp ha),digit_lt hi (hj ..),
      digit_lt hz (mem_range.mp hb),hje ..,hc'.mul_left (hc'.of_dvd_left hd)⟩,?_⟩
    simp [F,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show x<D from hx),
      Nat.mod_eq_of_lt (show i<D from hi),Nat.mod_eq_of_lt (show z<D from hz)]
  · intro v _ w _ h
    have hD : 0 < D := by exact Nat.zero_lt_of_lt hx
    simp only [g,Prod.mk.injEq,add_right_inj,mul_right_inj' hD.ne'] at h
    exact Prod.ext h.1 h.2.2

def residueSet (p : ℕ) := range (loss p)

def rho (D : ℕ) := Sift.density residueSet D.primeFactors

theorem rho_mul {D p : ℕ} (hd : 0 < D) (hp : p.Prime) :
    rho (D*p) = rho D * (if p ∣ D then 1 else 1-(loss p:ℚ)/p) := by
  unfold rho Sift.density
  rw [Nat.primeFactors_mul hd.ne' hp.ne_zero,hp.primeFactors,union_singleton]
  by_cases h : p ∣ D
  · rw [insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩),if_pos h,mul_one]
  · have hv : p ∉ D.primeFactors := fun he => h (Nat.mem_primeFactors.mp he).2.1
    rw [prod_insert hv,if_neg h,mul_comm]
    simp [residueSet]

theorem tab_density {D : ℕ} (hd : 0 < D) (n : ℕ) :
    ((D:ℚ)*rho D)^2 ≤ (tab D n).card := by
  induction D using induction_on_primes with
  | zero => omega
  | one =>
    have h : (0,0,0) ∈ tab 1 n := by simp [mem_tab,Nat.ModEq,Nat.mod_one]
    simpa [rho,Sift.density] using (show (1:ℚ) ≤ (tab 1 n).card by
      exact_mod_cast card_pos.mpr ⟨_,h⟩)
  | prime_mul p D hp ih =>
    have hd' : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; omega)
    specialize ih hd'
    rw [mul_comm p D,Nat.cast_mul,rho_mul hd' hp]
    split
    · rename_i h
      have ht : ((tab D n).card:ℚ)*p^2 ≤ (tab (D*p) n).card := by
        exact_mod_cast tab_lift hp h n
      apply le_trans _ ht
      rw [mul_one,mul_right_comm,mul_pow]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    · rename_i h
      have ht : ((tab D n).card:ℚ)*(↑((p-loss p):ℕ):ℚ)^2 ≤ (tab (D*p) n).card := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ (tab_prime n hp))
          (tab_mul hd' hp.pos (hp.coprime_iff_not_dvd.mpr h).symm n)
      have hl : loss p ≤ p := by unfold loss; split <;> omega
      have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply le_trans _ ht
      rw [Nat.cast_sub hl,show (D:ℚ)*p*(rho D*(1-(loss p:ℚ)/p)) = D*rho D*(p-loss p) by
        field_simp,mul_pow]
      exact mul_le_mul_of_nonneg_right ih (sq_nonneg _)

theorem rho_erase (D : ℕ) :
    rho D = Sift.density residueSet (D.primeFactors.erase 2) := by
  unfold rho Sift.density
  by_cases h : 2 ∈ D.primeFactors
  · conv_lhs => rw [← mul_prod_erase _ _ h]
    simp [residueSet,loss]
  · rw [erase_eq_of_notMem h]

theorem tab_lower {R j : ℕ} (h : R ≤ Sift.cutoff j) (n : ℕ) :
    R.factorial^2 ≤ 2^(240*j) * (tab R.factorial n).card := by
  have hs (p : ℕ) (hp : p ∈ R.factorial.primeFactors.erase 2) :
      Sift.Valid residueSet p ∧ p ≠ 2 ∧ p ≤ Sift.cutoff j := by
    obtain ⟨h₂,hp⟩ := mem_erase.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨⟨hp,?_,?_,?_⟩,h₂,((hp.dvd_factorial).mp hd).trans h⟩
    · simp [residueSet,loss,h₂]
    · simp only [residueSet,card_range,loss,if_neg h₂]
      have := hp.two_le
      omega
    · intro t ht
      have ht' := mem_range.mp ht
      unfold loss at ht'
      split at ht' <;> omega
  have h₁ := Sift.density_lower j hs
  rw [← rho_erase] at h₁
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (R.factorial:ℚ))
  have h₄ := mul_le_mul_of_nonneg_left (tab_density (Nat.factorial_pos R) n)
    (by positivity : (0:ℚ) ≤ 2^(240*j))
  rw [mul_pow,← pow_mul,show 120*j*2 = 240*j by ring] at h₃
  have h₅ : (R.factorial:ℚ)^2 ≤ 2^(240*j)*(tab R.factorial n).card := by linarith
  exact_mod_cast h₅
end
end Wave

namespace Wave
open Finset
noncomputable section

def step (D b r k : ℕ) := b + ((r+(D-1)*b)%D + D*k)

theorem step_res {D r : ℕ} (hd : 0 < D) (b k : ℕ) : step D b r k ≡ r [MOD D] := by
  have he : b+(r+(D-1)*b) = r+D*b := by
    rw [Nat.sub_mul,one_mul]; have := Nat.le_mul_of_pos_left b hd; omega
  have h : (r+(D-1)*b)%D ≡ r+(D-1)*b [MOD D] := Nat.mod_mod _ _
  unfold step
  apply Nat.ModEq.trans ((Nat.ModEq.trans (digit_mod ..) h).add_left b)
  rw [he]
  exact digit_mod ..

theorem step_lt {D k m : ℕ} (hd : 0 < D) (b r : ℕ) (hk : k < m) :
    step D b r k < b+D*m := Nat.add_lt_add_left (digit_lt (Nat.mod_lt _ hd) hk) _

theorem step_eq {D b a r k j : ℕ} (ha : a < D) (hr : r < D)
    (h : step D b a k = step D b r j) : a = r ∧ k = j := by
  have hd : 0 < D := by omega
  have h₁ := step_res (r := a) hd b k
  rw [h] at h₁
  have he := (h₁.symm.trans (step_res hd b j)).eq_of_lt_of_lt ha hr
  subst r
  unfold step at h
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (Nat.add_left_cancel h))⟩

def nx (H K D : ℕ) := H/(K*D)
def nz (Q K D R : ℕ) := Q/(8*K^2*D*R^3)
def width (Q D R : ℕ) := Q^2/(D*R^3)+1
def base (x i : ℕ) := x^4+(2*i^2+3*i)
def start (n x i : ℕ) := (n-base x i).sqrt + 1

theorem nx_size {H K : ℕ} (hk : 0 < K) (D : ℕ) : D*nx H K D ≤ H/K := by
  rw [Nat.le_div_iff_mul_le hk]
  unfold nx
  rw [show D*(H/(K*D))*K = H/(K*D)*(K*D) by ring]
  exact Nat.div_mul_le_self ..

theorem nz_size {Q K D R : ℕ} (hk : 0 < K) (hd : 0 < D) (hr : 0 < R)
    (hh : 8*K^2*D*R^3 ≤ Q) :
    D*nz Q K D R ≤ Q ∧ 4*Q*(D*nz Q K D R)*R^3 ≤ 2*(Q/K)^2 := by
  have h := Nat.div_mul_le_self Q (8*K^2*D*R^3)
  have h₁ : D*nz Q K D R*(8*K^2*R^3) ≤ Q := by unfold nz; linarith
  have h₂ : D*nz Q K D R ≤ Q :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h₁
  have h₃ : K ≤ Q := by
    calc
      _ ≤ K^2 := Nat.le_self_pow (by decide) _
      _ ≤ 8*K^2*D*R^3 := by
        apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
        apply le_trans _ (Nat.le_mul_of_pos_right _ hd)
        exact Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ Q := hh
  have h₄ : Q ≤ 2*(Q/K)*K := by
    have h₅ := Nat.lt_mul_div_succ Q hk
    have h₆ := Nat.mul_le_mul_left K (show 1 ≤ Q/K from Nat.div_pos h₃ hk)
    nlinarith
  refine ⟨h₂,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk 2)
  linarith [Nat.mul_le_mul_left Q h₁,Nat.pow_le_pow_left h₄ 2]

theorem upper_x {H Q K x : ℕ} (hk : 0 < K) (he : Q = H^2) (hx : x < H/K) :
    x < H ∧ x^4 ≤ (Q/K)^2 := by
  have h₁ := (Nat.le_div_iff_mul_le hk).mp hx.le
  have h₂ : x^2 ≤ Q/K := by
    rw [Nat.le_div_iff_mul_le hk,he]
    apply le_trans _ (Nat.pow_le_pow_left h₁ 2)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  exact ⟨hx.trans_le (Nat.div_le_self ..),by
    rw [show 4 = 2*2 by rfl,pow_mul]; exact Nat.pow_le_pow_left h₂ 2⟩

theorem top_base {B x i : ℕ} (hx : x^4 ≤ B^2) (hi : B ≤ i) (hi' : i < 2*B) :
    2*B^2 ≤ base x i ∧ base x i ≤ 15*B^2 := by
  unfold base
  constructor
  · have := Nat.pow_le_pow_left hi 2; omega
  · nlinarith [Nat.pow_le_pow_left hi'.le 2]

theorem z_limits {n Q B x i z E R : ℕ} (hn : 32*B^2 ≤ n) (hn' : n < Q^2)
    (hb : 2*B^2 ≤ base x i ∧ base x i ≤ 15*B^2)
    (hz : start n x i ≤ z) (hz' : z < start n x i + E)
    (hE : E ≤ Q) (hR : 4*Q*E*R^3 ≤ 2*B^2) (hr : 0 < R) :
    B ≤ z ∧ z < Q ∧ n ≤ poly x i z ∧ (poly x i z - n)*R^3 ≤ Q^2 := by
  let r := (n-base x i).sqrt
  have h₁ : r^2 ≤ n-base x i := by rw [sq]; exact Nat.sqrt_le _
  have h₂ : n-base x i < (r+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ : B ≤ r := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have h₄ : r ≤ Q := by by_contra! h; have := Nat.pow_le_pow_left h.le 2; omega
  change r+1 ≤ z at hz
  change z < r+1+E at hz'
  have h₅ : z^2 ≤ r^2 + 4*Q*E := by
    nlinarith [Nat.pow_le_pow_left (by omega : z ≤ r+E) 2,
      Nat.mul_le_mul_right E h₄,Nat.mul_le_mul_right E hE]
  have h₆ : 4*Q*E ≤ 2*B^2 := le_trans (Nat.le_mul_of_pos_right _ (pow_pos hr 3)) hR
  change B ≤ z ∧ z < Q ∧ n ≤ base x i + z^2 ∧ (base x i+z^2-n)*R^3 ≤ Q^2
  have h₇ : z^2 < Q^2 := by omega
  exact ⟨by omega,lt_of_not_ge (fun h => (not_le.mpr h₇) (Nat.pow_le_pow_left h 2)),
    by have := Nat.pow_le_pow_left hz 2; omega,
    le_trans (Nat.mul_le_mul_right _ (by omega : base x i+z^2-n ≤ 4*Q*E)) (by omega)⟩

def stepI (Q K D i b : ℕ) := step D (Q/K) i b

theorem widths {Q D R n v : ℕ} (hd : 0 < D) (hr : 0 < R)
    (hn : n ≤ v) (he : v ≡ n [MOD D]) (hv : (v-n)*R^3 ≤ Q^2) :
    ∃ t < width Q D R, v = n+t*D := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hn).mp he.symm
  refine ⟨t,?_,by rw [mul_comm t]; omega⟩
  apply Nat.lt_succ_of_le
  rw [Nat.le_div_iff_mul_le (by positivity),← mul_assoc,mul_comm t,← ht]
  exact hv

def points (n H Q K D R : ℕ) :=
  {t ∈ range H ×ˢ range Q ×ˢ range Q | Q/K ≤ t.2.1 ∧ Q/K ≤ t.2.2 ∧
    ∃ j ∈ range (width Q D R), poly t.1 t.2.1 t.2.2 = n+j*D}

def widen (n Q K D : ℕ) (v : Arg × Arg) : Arg :=
  let x := step D 0 v.1.1 v.2.1
  let i := step D (Q/K) v.1.2.1 v.2.2.1
  (x,i,step D (start n x i) v.1.2.2 v.2.2.2)

theorem widen_mem {n H Q K D R : ℕ} (hd : 0 < D) (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hh : 8*K^2*D*R^3 ≤ Q) (hn : 32*(Q/K)^2 ≤ n) (hn' : n < Q^2)
    {v : Arg × Arg} (hv : v.1 ∈ tab D n) (ha : v.2.1 < nx H K D) (hb : v.2.2.1 < nx Q K D)
    (hc : v.2.2.2 < nz Q K D R) : widen n Q K D v ∈ points n H Q K D R := by
  let x := step D 0 v.1.1 v.2.1
  let i := step D (Q/K) v.1.2.1 v.2.2.1
  let z := step D (start n x i) v.1.2.2 v.2.2.2
  have hk₀ : 0 < K := by omega
  have hx : x < H/K := by
    have h := step_lt hd 0 v.1.1 ha
    unfold x
    have := nx_size (H := H) hk₀ D
    omega
  have hi : Q/K ≤ i := Nat.le_add_right .. 
  have hi' : i < 2*(Q/K) := by
    have := nx_size (H := Q) hk₀ D
    have h := step_lt hd (Q/K) v.1.2.1 hb
    unfold i; omega
  have hiQ : i < Q := by
    have h := Nat.div_mul_le_self Q K
    nlinarith
  obtain ⟨hxH,hx'⟩ := upper_x hk₀ he hx
  have h := top_base hx' hi hi'
  obtain ⟨h₁,h₂⟩ := nz_size hk₀ hd hr hh
  obtain ⟨hz,hzQ,hv',hv''⟩ := z_limits hn hn' h (show start n x i ≤ z from Nat.le_add_right ..)
    (step_lt hd _ _ hc) h₁ h₂ hr
  have hcon : poly x i z ≡ n [MOD D] :=
    (poly_congr (step_res hd _ _) (step_res hd _ _) (step_res hd _ _)).trans
      (mem_tab.mp hv).2.2.2.1
  obtain ⟨j,hj,hje⟩ := widths hd hr hv' hcon hv''
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hxH,
    mem_product.mpr ⟨mem_range.mpr hiQ,mem_range.mpr hzQ⟩⟩,hi,hz,j,mem_range.mpr hj,hje⟩

theorem widen_inj {n Q K D : ℕ} {v w : Arg × Arg} (hv : v.1 ∈ tab D n) (hw : w.1 ∈ tab D n)
    (h : widen n Q K D v = widen n Q K D w) : v = w := by
  obtain ⟨a,b,c,_⟩ := mem_tab.mp hv
  obtain ⟨d,e,f,_⟩ := mem_tab.mp hw
  simp only [widen,Prod.mk.injEq] at h
  have he := step_eq a d h.1
  have hf := step_eq b e h.2.1
  have hh := h.2.2
  rw [h.1,h.2.1] at hh
  have hg := step_eq c f hh
  exact Prod.ext (Prod.ext he.1 (Prod.ext hf.1 hg.1)) (Prod.ext he.2 (Prod.ext hf.2 hg.2))

theorem many_points {n H Q K D R : ℕ} (hd : 0 < D) (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hh : 8*K^2*D*R^3 ≤ Q) (hn : 32*(Q/K)^2 ≤ n) (hn' : n < Q^2) :
    (tab D n).card * (nx H K D * (nx Q K D * nz Q K D R)) ≤
      (points n H Q K D R).card := by
  let S := tab D n ×ˢ range (nx H K D) ×ˢ range (nx Q K D) ×ˢ range (nz Q K D R)
  have h : S.card ≤ (points n H Q K D R).card := by
    apply card_le_card_of_injOn (widen n Q K D)
    · intro v hv
      simp only [S,mem_coe,mem_product,mem_range] at hv
      exact widen_mem hd hr hk he hh hn hn' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    · exact fun _ hv _ hw => widen_inj (mem_product.mp hv).1 (mem_product.mp hw).1
  simpa only [S,card_product,card_range] using h

def splitT (i : ℕ) (p : ℕ × ℕ) : Tri := (p,i-(p.1+p.2))

def pairBox (P : ℕ) := range P ×ˢ range P

theorem split_total {i P : ℕ} {p : ℕ × ℕ} (hi : 2*P ≤ i) (hp : p ∈ pairBox P) :
    total (splitT i p) = i := by
  simp only [pairBox,mem_product,mem_range] at hp
  unfold total splitT
  dsimp
  omega

theorem split_mem {i P Q : ℕ} {p : ℕ × ℕ} (hi : 2*P ≤ i) (hp : p ∈ pairBox P)
    (hq : i < Q) : splitT i p ∈ triples Q := by
  simp only [pairBox,mem_product,mem_range] at hp
  simp only [splitT,triples,mem_product,mem_range]
  omega

abbrev Extra := (ℕ × ℕ) × (ℕ × ℕ)
def expand (t : Arg × Extra) : Entry :=
  (t.1.1,splitT t.1.2.1 t.2.1,splitT t.1.2.2 t.2.2)

def recover (p : Entry) : Arg × Extra :=
  ((p.1,total p.2.1,total p.2.2),p.2.1.1,p.2.2.1)

theorem expansion {n H Q K D R P : ℕ} (hp : 2*P ≤ Q/K)
    {t : Arg × Extra}
    (ht : t ∈ points n H Q K D R ×ˢ (pairBox P ×ˢ pairBox P)) :
    recover (expand t) = t ∧ expand t ∈ region H Q ∧
    ∃ j ∈ range (width Q D R), value (expand t) = n+j*D := by
  simp only [mem_product,points,mem_filter,mem_range] at ht
  obtain ⟨⟨⟨hx,hi,hz⟩,hi',hz',j,hj,hje⟩,hu,hv⟩ := ht
  have h₁ := split_total (hp.trans hi') hu
  have h₂ := split_total (hp.trans hz') hv
  refine ⟨?_,mem_product.mpr ⟨mem_range.mpr hx,mem_product.mpr
    ⟨split_mem (hp.trans hi') hu hi,split_mem (hp.trans hz') hv hz⟩⟩,j,mem_range.mpr hj,?_⟩
  · simp only [recover,expand,h₁,h₂]; rfl
  · simpa only [expand,value,h₁,h₂,pol,poly,one_mul,zero_mul,add_zero] using hje

theorem points_mass (n H Q K D R N P : ℕ) (hp : 2*P ≤ Q/K) :
    (points n H Q K D R).card*P^4 ≤ ∑ j ∈ range (width Q D R), W H Q N (n+j*D) := by
  let S := points n H Q K D R ×ˢ (pairBox P ×ˢ pairBox P)
  let T (j : ℕ) := {t ∈ region H Q | value t ≡ n+j*D [MOD N]}
  have hs : S.card ≤ ((range (width Q D R)).biUnion T).card := by
    apply card_le_card_of_injOn expand
    · intro t ht
      obtain ⟨_,he,j,hj,hv⟩ := expansion hp ht
      exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨he,hv ▸ Nat.ModEq.refl _⟩⟩
    · intro v hv w hw he
      rw [← (expansion hp hv).1,← (expansion hp hw).1,he]
  have he : S.card = (points n H Q K D R).card*P^4 := by
    simp only [S,pairBox,card_product,card_range]; ring
  rw [← he]
  exact hs.trans card_biUnion_le

theorem floor_half {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*(a/b)*b := by
  have h₁ := Nat.lt_mul_div_succ a hb
  have h₂ := Nat.mul_le_mul_left b (show 1 ≤ a/b from Nat.div_pos h hb)
  nlinarith

theorem mass_algebra {H Q K D R L A I C P U W M : ℕ}
    (h₁ : H ≤ 2*A*(K*D)) (h₂ : Q ≤ 2*I*(K*D)) (h₃ : Q ≤ 2*C*(8*K^2*D*R^3))
    (h₄ : Q ≤ 2*P*(2*K)) (h₅ : U*(D*R^3) ≤ 2*Q^2) (h₆ : D^2 ≤ L*M)
    (h₇ : M*(A*(I*C))*P^4 ≤ W) (hd : 0 < D) (hr : 0 < R) (hq : 0 < Q) :
    U*H*Q^4 ≤ 2^15*K^8*L*W := by
  have ht := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃
    (Nat.pow_le_pow_left h₄ 4))
  have hu := Nat.mul_le_mul h₅ (Nat.mul_le_mul h₆ ht)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^3*R^3*Q^2 by positivity)
  apply le_trans (b := 2^15*K^8*L*(M*(A*(I*C))*P^4)*(D^3*R^3*Q^2))
  · linarith only [hu]
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₇)

theorem lower_nearby {n H Q K R j : ℕ} (N : ℕ) (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hh : 8*K^2*R.factorial*R^3 ≤ H) (hn : 32*(Q/K)^2 ≤ n)
    (hn' : n < Q^2) (hj : R ≤ Sift.cutoff j) :
    width Q R.factorial R * H * Q^4 ≤
    2^15*K^8*2^(240*j) * ∑ t ∈ range (width Q R.factorial R), W H Q N (n+t*R.factorial) := by
  let D := R.factorial
  let P := Q/(2*K)
  have hk' : 0 < K := by omega
  have hd : 0 < D := Nat.factorial_pos R
  have hQ : H ≤ Q := he ▸ Nat.le_self_pow (by decide) H
  have h₁ : K*D ≤ H := by
    apply le_trans _ hh
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h₂ : 2*K ≤ Q := by
    apply le_trans _ (hh.trans hQ)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    apply le_trans _ (Nat.le_mul_of_pos_right _ hd)
    nlinarith
  have h₃ : D*R^3 ≤ Q^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide) Q)
    apply le_trans _ (hh.trans hQ)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h₄ : width Q D R * (D*R^3) ≤ 2*Q^2 := by
    unfold width
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (Q^2) (D*R^3)
    omega
  have hp : 2*P ≤ Q/K := by
    rw [Nat.le_div_iff_mul_le hk',show 2*P*K = P*(2*K) by ring]
    exact Nat.div_mul_le_self ..
  exact mass_algebra (floor_half (by positivity) h₁) (floor_half (by positivity) (h₁.trans hQ))
    (floor_half (by positivity) (hh.trans hQ)) (floor_half (by positivity) h₂)
    h₄ (tab_lower hj n) ((Nat.mul_le_mul_right (P^4)
      (many_points hd hr hk he (hh.trans hQ) hn hn')).trans
      (points_mass n H Q K D R N P hp)) hd hr (by omega)

def scaleL (K j : ℕ) := 2^16*K^8*2^(240*j)
def delta (H Q N D n t : ℕ) : ℝ := W H Q N (n+t*D) - (W H Q N n:ℝ)
open Classical
def failures (Q K : ℕ) := {n ∈ range (Q^2) | 32*(Q/K)^2 ≤ n ∧ ¬GoalAt (n+1)}

theorem lower_variance {n U L H Q N D : ℕ} (hu : 0 < U)
    (hl : L ≤ H) (hw : W H Q N n ≤ Q^4)
    (hs : 2*(U*H*Q^4) ≤ L * ∑ t ∈ range U, W H Q N (n+t*D)) :
    (U:ℝ)*H^2*Q^8 ≤ (L:ℝ)^2 * ∑ t ∈ range U, (delta H Q N D n t)^2 := by
  have h₁ : U*H*Q^4 + L*(U*W H Q N n) ≤ L * ∑ t ∈ range U, W H Q N (n+t*D) := by
    have he := Nat.mul_le_mul hl (Nat.mul_le_mul_left U hw)
    linarith
  have h₂ : (U:ℝ)*H*Q^4 ≤ L * ∑ t ∈ range U, delta H Q N D n t := by
    unfold delta
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_sub,le_sub_iff_add_le]
    exact_mod_cast h₁
  have h₃ := sum_mul_sq_le_sq_mul_sq (range U) (fun _ => (1:ℝ)) (delta H Q N D n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < U)
  linarith [pow_le_pow_left₀ (by positivity) h₂ 2,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (L:ℝ))]

theorem failure_variance {n H Q N K R j : ℕ} (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2) (hh : 8*K^2*R.factorial*R^3 ≤ H)
    (hj : R ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) (hn : n ∈ failures Q K) :
    (width Q R.factorial R:ℝ)*H^2*Q^8 ≤
      (scaleL K j:ℝ)^2 * ∑ t ∈ range (width Q R.factorial R), (delta H Q N R.factorial n t)^2 := by
  obtain ⟨hn,hn',h⟩ := mem_filter.mp hn
  have ht := mem_range.mp hn
  apply lower_variance (show 0 < width Q R.factorial R from Nat.succ_pos _) hl (W_small hN he (by omega) h)
  unfold scaleL
  linarith only [lower_nearby N hr hk he hh hn' ht hj]

theorem exception_algebra {X U H Q N P L C S : ℝ}
    (hu : 0 < U) (hh : 0 < H) (hq : 0 < Q) (hn : N = 64*Q^2) (hp : 0 ≤ P)
    (hc : 0 ≤ C)
    (hl : X*(U*H^2*Q^8) ≤ L^2*S)
    (he : P*(N*S) ≤ U*(C*H^2*Q^12)) :
    P*X ≤ L^2*C*Q^2 := by
  subst N
  apply le_of_mul_le_mul_right _ (show 0 < U*H^2*Q^10 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ P*(64*Q^2) by positivity),
    mul_le_mul_of_nonneg_left he (sq_nonneg L),
    show 0 ≤ L^2*U*C*H^2*Q^12 by positivity]

theorem exception_est {H Q h K b j : ℕ} (hq : 1 < Q) (hk : 16 ≤ K)
    (he : Q = H^2) (hH : H = radius h) (hb : b ≤ 2*h+1)
    (hh : 8*K^2*(radius b).factorial*(radius b)^3 ≤ H)
    (hj : radius b ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) :
    (2:ℝ)^b * (failures Q K).card ≤ (scaleL K j:ℝ)^2 * shiftK * Q^2 := by
  let R := radius b
  let D := R.factorial
  let U := width Q D R
  let N := 64*Q^2
  let S := failures Q K
  let f (n t : ℕ) := (delta H Q N D n t)^2
  have hn : N = 64*Q^2 := rfl
  have hu : 0 < U := Nat.succ_pos _
  have h₁ := sum_le_sum (fun n hn' => failure_variance
    (radius_pos b) hk he hn hh hj hl hn')
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at h₁
  have h₂ (t : ℕ) (ht : t ∈ range U) :
      (2:ℝ)^b*(N * ∑ n ∈ S, f n t) ≤ shiftK * H^2 * Q^12 := by
    have hD : ∀ q ∈ Icc 1 R, q ∣ D := by
      intro q hq
      exact Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
    have hv : t*D*R^3 ≤ N := by
      have h := Nat.le_of_lt_succ (mem_range.mp ht)
      have h' := (Nat.le_div_iff_mul_le (by unfold D; have := radius_pos b; unfold R; positivity :
        0 < D*R^3)).mp (show t ≤ Q^2/(D*R^3) from h)
      rw [← mul_assoc] at h'
      unfold N
      omega
    have hs : S ⊆ range N := fun n h => mem_range.mpr (by
      have := mem_range.mp (mem_filter.mp h).1; unfold N; omega)
    apply le_trans _ (W_shift hn hq he hH hb hv (fun q hq => dvd_mul_of_dvd_right (hD q hq) t))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
      (by positivity)
  have h₃ := sum_le_sum h₂
  rw [← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_range] at h₃
  have hp : 0 < H := hH ▸ radius_pos h
  exact exception_algebra (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hn) (by positivity) (by unfold shiftK constantK; positivity) h₁ h₃

def shiftNat : ℕ := 170240+8*(2660*2^42*1149200^2)

theorem cutoff_fit {j : ℕ} (hj : 20 ≤ j) : radius (600*j) ≤ Sift.cutoff j := by
  unfold radius Sift.cutoff
  apply Nat.pow_le_pow_right (by decide)
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem scale_dominates {M K j : ℕ} (hj : 2*M*(2^16*K^8)^2*shiftNat ≤ j) :
    2*M*(scaleL K j)^2*shiftNat ≤ 2^(600*j) := by
  have hj' : 2*M*(2^16*K^8)^2*shiftNat ≤ 2^(120*j) :=
    hj.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold scaleL
  rw [mul_pow,← pow_mul,show 600*j = 120*j + 240*j*2 by omega,pow_add]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (2^(240*j*2)) hj')

def bad (X : ℕ) := {n ∈ range X | ¬GoalAt (n+1)}

theorem shrink_bad {X Y : ℕ} (h : X ≤ Y) : bad X ⊆ bad Y :=
  filter_subset_filter _ (range_mono h)

theorem small_start {M Q K : ℕ} (hk : 64*M ≤ K) (_hk' : 0 < K) :
    2*M*(32*(Q/K)^2) ≤ Q^2 := by
  have h : 64*M ≤ K^2 := hk.trans (Nat.le_self_pow (by decide) _)
  have h₁ := Nat.pow_le_pow_left (Nat.div_mul_le_self Q K) 2
  rw [mul_pow] at h₁
  linarith only [Nat.mul_le_mul_left ((Q/K)^2) h,h₁]

theorem small_end {M Q K j : ℕ} (hj : 2*M*(2^16*K^8)^2*shiftNat ≤ j)
    (he : (2:ℝ)^(600*j) * (failures Q K).card ≤ (scaleL K j:ℝ)^2 * shiftK * Q^2) :
    2*M*(failures Q K).card ≤ Q^2 := by
  have h₁ : 2^(600*j)*(failures Q K).card ≤ (scaleL K j)^2*shiftNat*Q^2 := by
    have hc : shiftK = shiftNat := by unfold shiftK constantK shiftNat; norm_num
    rw [hc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(600*j))
  linarith only [Nat.mul_le_mul_left (2*M) h₁, Nat.mul_le_mul_right (Q^2) (scale_dominates hj)]

theorem bad_at_scale {M Q K : ℕ} (hk : 64*M ≤ K) (_hk' : 0 < K)
    (he : 2*M*(failures Q K).card ≤ Q^2) :
    M*(bad (Q^2)).card ≤ Q^2 := by
  have hs : bad (Q^2) ⊆ range (32*(Q/K)^2) ∪ failures Q K := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    by_cases e : n < 32*(Q/K)^2
    · exact mem_union_left _ (mem_range.mpr e)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,le_of_not_gt e,h⟩)
  have h₁ := (card_le_card hs).trans (card_union_le ..)
  rw [card_range] at h₁
  linarith only [he,small_start (Q := Q) hk _hk',Nat.mul_le_mul_left M h₁]

theorem radius_big (h : ℕ) : h < radius h := by
  unfold radius
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem scale_good (M : ℕ) : ∃ h₀ : ℕ, ∀ h ≥ h₀, M*(bad ((radius h)^4)).card ≤ (radius h)^4 := by
  let K := 64*M+16
  have hk : 16 ≤ K := by unfold K; omega
  let j := 2*M*(2^16*K^8)^2*shiftNat+20
  have hj : 20 ≤ j := Nat.le_add_left .. 
  let b := 600*j
  refine ⟨1+b+scaleL K j+8*K^2*(radius b).factorial*(radius b)^3,?_⟩
  intro h hh
  have hl := radius_big h
  have hb : 1 < radius h := by omega
  have hq : 1 < (radius h)^2 := one_lt_pow₀ hb (by decide)
  have he := exception_est hq hk rfl rfl (show b ≤ 2*h+1 by omega)
    (by omega) (cutoff_fit hj) (by omega)
  have hv := bad_at_scale (M := M) (K := K) (by unfold K; omega) (by omega)
    (small_end (j := j) (Nat.le_add_right ..) he)
  rw [← pow_mul] at hv
  exact hv

theorem almost_all (M : ℕ) : ∃ X₀ : ℕ, ∀ X ≥ X₀, M*(bad X).card ≤ X := by
  obtain ⟨h₀,hh⟩ := scale_good (2^84*M)
  refine ⟨(radius h₀)^4,?_⟩
  intro X hX
  have ht (h : ℕ) : h ≤ (radius h)^4 :=
    (radius_big h).le.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h,h₁,h₂,h₃⟩ := greedy_step _ ht hX
  have h₄ := (Nat.mul_le_mul_left (2^84*M) (card_le_card
    (shrink_bad h₃.le))).trans (hh (h+1) (by omega))
  rw [radius_next,mul_pow,← pow_mul,show 21*4 = 84 by decide,mul_assoc] at h₄
  exact (Nat.le_of_mul_le_mul_left h₄ (by positivity)).trans h₂
end
end Wave

namespace DivSum
open Finset

abbrev Pt := ℤ × ℤ
def quad (c : ℕ) (z : Pt) : ℤ := z.1^2 + c*z.2^2
def reps (c m : ℕ) := {z : Pt | quad c z = (m:ℤ)}
def act (c : ℕ) (a b : ℤ) (z : Pt) : Pt := (a*z.1-c*b*z.2,b*z.1+a*z.2)
def scale (p : ℕ) (z : Pt) : Pt := (p*z.1,p*z.2)
def common (p : ℕ) (z : Pt) : Prop := (p:ℤ) ∣ z.1 ∧ (p:ℤ) ∣ z.2

theorem reps_fin {c : ℕ} (hc : 0 < c) (m : ℕ) : (reps c m).Finite := by
  let s := Set.Icc (-(m:ℤ)) m
  apply ((Set.finite_Icc (-(m:ℤ)) m).prod (Set.finite_Icc (-(m:ℤ)) m)).subset
  intro z hz
  change z.1^2 + (c:ℤ)*z.2^2 = m at hz
  have h : z.2^2 ≤ (c:ℤ)*z.2^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hc)
  have he (a : ℤ) (ha : a^2 ≤ m) : a ∈ s := by
    rw [show s = Set.Icc (-(m:ℤ)) m from rfl,Set.mem_Icc]
    by_cases h : a = 0
    · omega
    rcases lt_or_gt_of_ne h with h|h <;> constructor <;> nlinarith
  exact ⟨he _ (by nlinarith),he _ (by nlinarith)⟩

theorem quad_act (c : ℕ) (a b : ℤ) (z : Pt) :
    quad c (act c a b z) = (a^2+c*b^2)*quad c z := by
  simp only [quad,act]; ring

theorem cancel_act {c p : ℕ} {a b : ℤ} (he : a^2+c*b^2 = (p:ℤ)) (z : Pt) :
    act c a (-b) (act c a b z) = scale p z := by
  simp only [act,scale,← he]
  congr 1 <;> ring

theorem scale_inj {p : ℕ} (hp : 0 < p) : Function.Injective (scale p) := by
  intro x y he
  have h : (p:ℤ) ≠ 0 := by positivity
  exact Prod.ext (mul_left_cancel₀ h (Prod.mk.inj he).1) (mul_left_cancel₀ h (Prod.mk.inj he).2)

theorem act_inj {c p : ℕ} {a b : ℤ} (hp : 0 < p) (he : a^2+c*b^2 = (p:ℤ)) :
    Function.Injective (act c a b) := by
  intro x y h
  have h' := congrArg (act c a (-b)) h
  rw [cancel_act he,cancel_act he] at h'
  exact scale_inj hp h'

theorem act_mem {c p m : ℕ} {a b : ℤ} {z : Pt} (hp : p.Prime)
    (he : a^2+c*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    z ∈ act c a b '' reps c m ↔ z ∈ reps c (p*m) ∧ (p:ℤ) ∣ a*z.1+c*b*z.2 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    change quad c w = m at hw
    constructor
    · change quad c (act c a b w) = ↑(p*m)
      rw [quad_act,he,hw,Nat.cast_mul]
    · exact ⟨w.1,by simp only [act,← he]; ring⟩
  · rintro ⟨hz,hu⟩
    have h₁ : (p:ℤ) ∣ -b*z.1+a*z.2 := by
      apply ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
        (show (p:ℤ) ∣ a*(-b*z.1+a*z.2) from ?_)).resolve_left ha
      convert dvd_sub (dvd_mul_right (p:ℤ) z.2) (dvd_mul_of_dvd_left hu b) using 1 <;>
        first | rfl | linear_combination z.2*he
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := h₁
    have h₂ : act c a b (u,v) = z := by
      apply act_inj (a := a) (b := -b) hp.pos (by rwa [neg_sq])
      rw [cancel_act he]
      simp only [scale,act]
      rw [hv]
      congr 1
      linear_combination -hu
    refine ⟨(u,v),?_,h₂⟩
    change quad c z = ↑(p*m) at hz
    rw [← h₂,quad_act,he,Nat.cast_mul] at hz
    exact mul_left_cancel₀ (by have := hp.pos; positivity : (p:ℤ) ≠ 0) hz

theorem split_union {c p m : ℕ} {a b : ℤ} (hp : p.Prime)
    (he : a^2+c*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    (act c a b '' reps c m) ∪ (act c a (-b) '' reps c m) = reps c (p*m) := by
  ext z
  rw [Set.mem_union,act_mem hp he ha,act_mem hp (show a^2+c*(-b)^2 = (p:ℤ) by
    rw [neg_sq,he]) ha,← and_or_left]
  refine and_iff_left_of_imp ?_
  intro hz
  change z.1^2+c*z.2^2 = ↑(p*m) at hz
  rw [Nat.cast_mul] at hz
  apply (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
  refine ⟨z.1^2-c*b^2*m,?_⟩
  linear_combination z.1^2*he - c*b^2*hz

theorem split_inter {c p m : ℕ} {a b : ℤ} (hp : p.Prime) (h₂ : p ≠ 2)
    (he : a^2+c*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    (act c a b '' reps c m) ∩ (act c a (-b) '' reps c m) =
      {z ∈ reps c (p*m) | common p z} := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have h₁ : ¬(p:ℤ) ∣ 2 := by
    intro h
    apply h₂
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h)
  have h₃ : ¬(p:ℤ) ∣ c*b := by
    intro h
    have h₄ := dvd_sub (dvd_refl (p:ℤ)) (dvd_mul_of_dvd_left h b)
    apply ha
    apply hpr.dvd_of_dvd_pow (n := 2)
    rwa [show a^2 = (p:ℤ)-c*b*b by linear_combination he]
  ext z
  rw [Set.mem_inter_iff,act_mem hp he ha,act_mem hp (show a^2+c*(-b)^2 = (p:ℤ) by
    rw [neg_sq,he]) ha]
  constructor
  · rintro ⟨⟨hz,hs⟩,_,ht⟩
    have hv := dvd_add hs ht
    have hw := dvd_sub hs ht
    rw [show a*z.1+c*b*z.2+(a*z.1+c*(-b)*z.2) = 2*(a*z.1) by ring] at hv
    rw [show a*z.1+c*b*z.2-(a*z.1+c*(-b)*z.2) = 2*(c*b*z.2) by ring] at hw
    exact ⟨hz,(hpr.dvd_mul.mp ((hpr.dvd_mul.mp hv).resolve_left h₁)).resolve_left ha,
      (hpr.dvd_mul.mp ((hpr.dvd_mul.mp hw).resolve_left h₁)).resolve_left h₃⟩
  · rintro ⟨hz,hv,hw⟩
    exact ⟨⟨hz,dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hw _)⟩,
      hz,dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hw _)⟩

noncomputable def g (c m : ℕ) := (reps c m).ncard

theorem common_size {c p m : ℕ} (hp : p.Prime) :
    {z ∈ reps c (p*m) | common p z}.ncard =
      if p ∣ m then g c (m/p) else 0 := by
  have hp' : (p:ℤ) ≠ 0 := by have := hp.pos; positivity
  have h (z : Pt) : scale p z ∈ reps c (p*m) ↔ (p:ℤ)*quad c z = m := by
    change ((p:ℤ)*z.1)^2 + c*((p:ℤ)*z.2)^2 = ↑(p*m) ↔ _
    rw [Nat.cast_mul,show ((p:ℤ)*z.1)^2+c*((p:ℤ)*z.2)^2 = p*(p*quad c z)
      by unfold quad; ring]
    exact mul_right_inj' hp'
  split
  · rename_i hd
    have he : {z ∈ reps c (p*m) | common p z} = scale p '' reps c (m/p) := by
      ext z
      have h₁ (w : Pt) : scale p w ∈ reps c (p*m) ↔ w ∈ reps c (m/p) := by
        rw [h]
        change (p:ℤ)*quad c w = m ↔ quad c w = ↑(m/p)
        have he : (p:ℤ)*↑(m/p:ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hd
        rw [← mul_right_inj' hp' (b := quad c w) (c := ↑(m/p:ℕ)),he]
      constructor
      · rintro ⟨hz,⟨u,hu⟩,⟨v,hv⟩⟩
        have he : scale p (u,v) = z := Prod.ext hu.symm hv.symm
        exact ⟨_,(h₁ (u,v)).mp (by rwa [he]),he⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨(h₁ w).mpr hw,dvd_mul_right ..,dvd_mul_right ..⟩
    rw [he,Set.ncard_image_of_injective _ (scale_inj hp.pos)]
    rfl
  · rename_i hd
    suffices {z ∈ reps c (p*m) | common p z} = ∅ by rw [this,Set.ncard_empty]
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨hz,⟨u,hu⟩,⟨v,hv⟩⟩
    have he : scale p (u,v) = z := Prod.ext hu.symm hv.symm
    rw [← he,h] at hz
    exact hd (Int.natCast_dvd_natCast.mp ⟨_,hz.symm⟩)

theorem inert_rec {c p m : ℕ} (hp : p.Prime) (hbad : ¬IsSquare (-(c:ZMod p))) :
    g c (p*m) = if p ∣ m then g c (m/p) else 0 := by
  rw [← common_size hp,g]
  congr 1
  ext z
  refine ⟨fun hz => ⟨hz,?_⟩,fun h => h.1⟩
  have hv : p ∣ z.1.natAbs^2 + c*z.2.natAbs^2 := by
    refine ⟨m,?_⟩
    zify
    rw [sq_abs,sq_abs]
    exact hz
  obtain ⟨ha,hb⟩ := inert_dvd hp hbad hv
  exact ⟨Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩

theorem split_rec {c p m : ℕ} {a b : ℤ} (hp : p.Prime) (h₂ : p ≠ 2) (hc : 0 < c)
    (he : a^2+c*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    g c (p*m) + (if p ∣ m then g c (m/p) else 0) = 2*g c m := by
  have h := Set.ncard_union_add_ncard_inter (act c a b '' reps c m)
    (act c a (-b) '' reps c m) ((reps_fin hc m).image _) ((reps_fin hc m).image _)
  rw [split_union hp he ha,split_inter hp h₂ he ha,common_size hp,
    Set.ncard_image_of_injective _ (act_inj hp.pos he),
    Set.ncard_image_of_injective _ (act_inj hp.pos (by rwa [neg_sq] :
      a^2+c*(-b)^2 = (p:ℤ))),← two_mul] at h
  exact h

def valid (c d : ℕ) := d%8 = 1 ∨ d%8 = (if c=1 then 5 else 3)

instance (c d : ℕ) : Decidable (valid c d) := by unfold valid; infer_instance

def chi (c d : ℕ) : ℤ := if valid c d then 1 else -1
def sigma (c m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi c d

theorem chi_mul (c : ℕ) {p d : ℕ} (hp : p%2 = 1) (hd : d%2 = 1) :
    chi c (p*d) = chi c p * chi c d := by
  have h₁ : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  have h₂ : d%8 = 1 ∨ d%8 = 3 ∨ d%8 = 5 ∨ d%8 = 7 := by omega
  rcases h₁ with h₁|h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂|h₂ <;> by_cases e : c = 1 <;> norm_num [chi,valid,Nat.mul_mod p d 8,h₁,h₂,e]

theorem inert_sign {c p : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime) (h₂ : p ≠ 2)
    (h : ¬ valid c p) : ¬IsSquare (-(c:ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h₁ := hp.eq_two_or_odd.resolve_left h₂
  rcases hc with rfl|rfl
  · simp [valid] at h
    rw [Nat.cast_one,ZMod.exists_sq_eq_neg_one_iff]
    omega
  · simp [valid] at h
    rw [Nat.cast_ofNat,ZMod.exists_sq_eq_neg_two_iff h₂]
    omega

theorem split_sign {c p : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime) (h₂ : p ≠ 2)
    (h : valid c p) : ∃ a b : ℤ, a^2+c*b^2 = (p:ℤ) ∧ ¬(p:ℤ) ∣ a := by
  have h₀ : ∃ a b : ℕ, a^2+c*b^2 = p := by
    rcases hc with rfl|rfl
    · have : Fact p.Prime := ⟨hp⟩
      simp [valid] at h
      obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (by omega : p%4 ≠ 3)
      exact ⟨a,b,by simpa using he⟩
    · obtain ⟨a,b,he⟩ := prime_norm hp (by simpa [valid] using h)
      exact ⟨a,b,he.symm⟩
  obtain ⟨a,b,he⟩ := h₀
  refine ⟨a,b,by exact_mod_cast he,?_⟩
  intro ha
  have hd := Int.natCast_dvd_natCast.mp ha
  have hv : a = 0 := by
    by_contra hn
    have h₁ := Nat.le_of_dvd (by omega : 0 < a) hd
    nlinarith [hp.two_le,Nat.pow_le_pow_left h₁ 2,Nat.zero_le (c*b^2)]
  subst a
  norm_num at he
  rcases hc with rfl|rfl
  · simp only [one_mul] at he
    have h₁ := hp.dvd_of_dvd_pow (show p ∣ b^2 by rw [he])
    nlinarith [hp.two_le,Nat.le_of_dvd (show 0 < b by
      by_contra! h; have := hp.two_le; nlinarith) h₁]
  · have := hp.eq_two_or_odd
    omega

theorem odd_dvd {a b : ℕ} (hb : b%2 = 1) (hd : a ∣ b) : a%2 = 1 := by
  by_contra! hn
  have := dvd_trans (by omega : 2 ∣ a) hd
  omega

def mults (p m : ℕ) := m.divisors.image (p*·)
 
theorem mem_div {m : ℕ} (h : m ≠ 0) (a : ℕ) : a ∈ m.divisors ↔ a ∣ m :=
  Nat.mem_divisors.trans (and_iff_left h)

theorem div_union {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    m.divisors ∪ mults p m = (p*m).divisors := by
  ext d
  have h₀ := hp.pos
  simp only [mem_union,mults,mem_image,mem_div hm.ne',mem_div (by positivity : p*m ≠ 0)]
  constructor
  · rintro (hd|⟨a,ha,rfl⟩)
    · exact dvd_mul_of_dvd_right hd p
    · exact mul_dvd_mul_left _ ha
  · intro hd
    by_cases h : p ∣ d
    · obtain ⟨a,rfl⟩ := h
      exact .inr ⟨a,Nat.dvd_of_mul_dvd_mul_left hp.pos hd,rfl⟩
    · exact .inl ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

theorem div_inter {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    m.divisors ∩ mults p m = if p ∣ m then mults p (m/p) else ∅ := by
  split
  · rename_i h
    have h₁ := Nat.mul_div_cancel' h
    have h₂ : m/p ≠ 0 := by intro e; rw [e,mul_zero] at h₁; omega
    ext d
    simp only [mem_inter,mults,mem_image,mem_div hm.ne',mem_div h₂]
    constructor
    · rintro ⟨hd,a,ha,rfl⟩
      exact ⟨a,Nat.dvd_of_mul_dvd_mul_left (m := a) hp.pos (by rw [h₁]; exact hd),rfl⟩
    · rintro ⟨a,ha,rfl⟩
      have h₃ := mul_dvd_mul_left p ha
      rw [h₁] at h₃
      exact ⟨h₃,a,dvd_trans (dvd_mul_left ..) h₃,rfl⟩
  · rename_i h
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,he⟩ := mem_inter.mp hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact h (dvd_trans (dvd_mul_right ..) (Nat.mem_divisors.mp hd).1)

theorem mults_sum {p m : ℕ} (hp : p.Prime) (ho : p%2 = 1) (hm : m%2 = 1) (c : ℕ) :
    ∑ d ∈ mults p m, chi c d = chi c p * sigma c m := by
  rw [mults,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),sigma,mul_sum]
  exact sum_congr rfl (fun d hd => chi_mul c ho (odd_dvd hm (Nat.mem_divisors.mp hd).1))

theorem sigma_rec {p m : ℕ} (hp : p.Prime) (ho : p%2 = 1) (hm : m%2 = 1) (c : ℕ) :
    sigma c (p*m) + chi c p * (if p ∣ m then sigma c (m/p) else 0) =
      (1+chi c p)*sigma c m := by
  have he := sum_union_inter (s₁ := m.divisors) (s₂ := mults p m) (f := chi c)
  rw [div_union hp (by omega),div_inter hp (by omega),mults_sum hp ho hm] at he
  rw [add_mul,one_mul]
  split
  · rename_i hd
    rw [if_pos hd,mults_sum hp ho (odd_dvd hm (Nat.div_dvd_of_dvd hd))] at he
    exact he
  · rename_i hd
    rw [if_neg hd,sum_empty] at he
    rw [mul_zero]
    exact he

theorem g_one (c : ℕ) (hc : c = 1 ∨ c = 2) :
    g c 1 = (if c = 1 then 4 else 2) := by
  let s : Set Pt := {(1,0),(-1,0)}
  let t : Set Pt := {(0,1),(0,-1)}
  have he : reps c 1 = if c = 1 then s ∪ t else s := by
    ext ⟨x,y⟩
    constructor
    · intro h
      change x^2 + (c:ℤ)*y^2 = ↑(1:ℕ) at h
      have h₁ : y^2 ≤ (c:ℤ)*y^2 := le_mul_of_one_le_left (by positivity) (by omega)
      norm_num at h
      have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
      have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
      obtain ⟨hx,hx'⟩ := hx
      obtain ⟨hy,hy'⟩ := hy
      rcases hc with rfl|rfl <;> interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num [s,t]
    · rcases hc with rfl|rfl <;> norm_num [reps,quad,s,t] <;> aesop
  unfold g
  rw [he]
  have hs : s.ncard = 2 := by simp [s]
  have ht : t.ncard = 2 := by simp [t]
  have hd : Disjoint s t := by simp [s,t,Set.disjoint_left]
  split <;> simp [Set.ncard_union_eq hd,hs,ht]

theorem formula {c m : ℕ} (hc : c = 1 ∨ c = 2) (hm : m%2 = 1) :
    (g c m:ℤ) = (if c = 1 then 4 else 2) * sigma c m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m = 1
    · subst m
      rw [g_one c hc]
      simp [sigma,chi,valid]
    obtain ⟨p,hp,⟨n,rfl⟩⟩ := Nat.exists_prime_and_dvd h₁
    have h₁ : p%2 = 1 := odd_dvd hm (dvd_mul_right ..)
    have h₂ : n%2 = 1 := odd_dvd hm (dvd_mul_left ..)
    have h₃ : n < p*n := by nlinarith [hp.two_le,show 0 < n by omega]
    have h₄ := ih n h₃ h₂
    let K : ℤ := if c=1 then 4 else 2
    have h₅ : (↑(if p ∣ n then g c (n/p) else 0 : ℕ):ℤ) =
        K*(if p ∣ n then sigma c (n/p) else 0) := by
      split
      · rename_i hd
        exact ih _ (lt_of_le_of_lt (Nat.div_le_self ..) h₃) (odd_dvd h₂ (Nat.div_dvd_of_dvd hd))
      · simp
    have h₆ := sigma_rec hp h₁ h₂ c
    by_cases h : valid c p
    · obtain ⟨a,b,he,ha⟩ := split_sign hc hp (by omega) h
      have hs := split_rec (m := n) hp (by omega) (by omega) he ha
      have h₇ := congrArg (Nat.cast : ℕ → ℤ) hs
      rw [Nat.cast_add,h₅,Nat.cast_mul,Nat.cast_ofNat,h₄] at h₇
      rw [chi,if_pos h] at h₆
      unfold K at h₇
      linear_combination h₇ - (if c = 1 then (4:ℤ) else 2)*h₆
    · rw [inert_rec hp (inert_sign hc hp (by omega) h),h₅]
      rw [chi,if_neg h] at h₆
      unfold K
      linear_combination -(if c = 1 then (4:ℤ) else 2)*h₆

def key (z : Pt) := (decide (z.1.natAbs = 1),decide (0 ≤ z.1),decide (0 ≤ z.2))

theorem quad_nat {c m : ℕ} {z : Pt} (hz : z ∈ reps c m) :
    z.1.natAbs^2+c*z.2.natAbs^2 = m := by
  zify
  rw [sq_abs,sq_abs]
  exact hz

theorem key_inj {c m : ℕ} (hc : 0 < c) {z w : Pt}
    (hz : z ∈ reps c m) (hw : w ∈ reps c m)
    (ha : z.1.natAbs = w.1.natAbs) (h : key z = key w) : z = w := by
  have h₁ := quad_nat hz
  have h₂ := quad_nat hw
  rw [ha] at h₁
  have h₃ := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel (h₁.trans h₂.symm)))
  simp [key] at h
  exact Prod.ext (by omega) (by omega)

theorem of_first {x n : ℕ} {z : Pt} (hx : x^4 < n)
    (hz : z ∈ reps 2 (8*(n-x^4)+1)) :
    (z.1.natAbs = 1 ∧ ∃ y, P n x y) ∨
    (3 ≤ z.1.natAbs ∧ P n x (z.1.natAbs/2)) := by
  let u := z.1.natAbs
  let v := z.2.natAbs
  have he : u^2 + 2*v^2 = 8*(n-x^4)+1 := quad_nat hz
  have h₁ := square_cases u
  have h₂ := square_cases v
  have hv : 2*(v/2) = v := by omega
  have ho : Odd u := Nat.odd_iff.mpr (by omega)
  have hf : 8*n+1 = 8*x^4+u^2+8*(v/2)^2 := by
    have : 2*v^2 = 8*(v/2)^2 := by nlinarith
    omega
  by_cases h : u = 1
  · left
    rw [h] at hf
    have ht : 0 < v/2 := by by_contra! h; rw [show v/2=0 by omega] at hf; norm_num at hf; omega
    exact ⟨h,square_pair ht (by omega)⟩
  · have hl : 3 ≤ u := by omega
    exact .inr ⟨hl,p_of_odd ho hl hf⟩

theorem g_bound {n x : ℕ} (h : ¬GoalAt n) (hx : x^4 < n) :
    g 2 (8*(n-x^4)+1) ≤ 8 := by
  have hk : Set.InjOn key (reps 2 (8*(n-x^4)+1)) := by
    intro z hz w hw he
    apply key_inj (by decide) hz hw _ he
    have he' := he
    simp [key] at he'
    rcases of_first hx hz with ⟨hu,_⟩|⟨hu,h₁⟩ <;>
      rcases of_first hx hw with ⟨hv,_⟩|⟨hv,h₂⟩ <;> try omega
    have hy : z.1.natAbs/2 = w.1.natAbs/2 := by
      by_contra hh
      exact h (ofTwo h₁ h₂ (.inr hh))
    have h₃ := quad_nat hz
    have h₄ := quad_nat hw
    have h₅ := square_cases z.1.natAbs
    have h₆ := square_cases w.1.natAbs
    omega
  apply le_trans (Set.ncard_le_ncard_of_injOn key (fun _ _ => Set.mem_univ _) hk)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  decide

theorem twice_sigma {m : ℕ} (hm : m%2 = 1) : (g 2 m:ℤ) = 2*sigma 2 m := by
  simpa using formula (.inr rfl) hm

theorem sigma_pos {m : ℕ} (hm : m%2 = 1) (h : sigma 2 m ≠ 0) : (reps 2 m).Nonempty := by
  have h₁ := twice_sigma hm
  rw [← Set.ncard_pos (reps_fin (by decide : 0 < 2) m)]
  unfold g at h₁
  omega

theorem of_sigma {n x : ℕ} (hx : x^4 < n) (h : sigma 2 (8*(n-x^4)+1) ≠ 0) :
    ∃ y, P n x y := by
  obtain ⟨z,hz⟩ := sigma_pos (by omega) h
  rcases of_first hx hz with h|h
  · exact h.2
  · exact ⟨_,h.2⟩

def total (c n : ℕ) (s : Finset ℕ) := ∑ x ∈ s, sigma c (8*(n-x^4)+1)

theorem first_bound {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n) :
    total 2 n s ≤ 4 := by
  unfold total
  by_cases hz : ∃ x ∈ s, sigma 2 (8*(n-x^4)+1) ≠ 0
  · obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy⟩ := of_sigma (hs x hx) he
    rw [sum_eq_single_of_mem x hx]
    · have h₁ := twice_sigma (show (8*(n-x^4)+1)%2 = 1 by omega)
      have h₂ := g_bound h (hs x hx)
      omega
    · intro u hu hne
      by_contra hc
      obtain ⟨v,hv⟩ := of_sigma (hs u hu) hc
      exact h (ofTwo hv hy (.inl hne))
  · push Not at hz
    rw [sum_eq_zero hz]
    decide

theorem via_first {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n)
    (h : 4 < total 2 n s) : GoalAt n := by
  by_contra he
  exact (not_lt.mpr (first_bound he hs)) h
end DivSum

namespace DivSum
open Finset

theorem sigma_nonneg {m c : ℕ} (hc : c = 1 ∨ c = 2) (hm : m%2 = 1) :
    0 ≤ sigma c m := by
  have := formula hc hm
  split at this <;> omega

theorem no_35 {m : ℕ} (h : Allowed m 7) (hm : m ≠ 0) : m%8 = 1 ∨ m%8 = 7 := by
  refine allowed_induction (R := fun m => m ≠ 0 → m%8 = 1 ∨ m%8 = 7)
    (fun hn => (hn rfl).elim) (fun _ => .inl rfl) ?_ (fun _ _ h _ => h) h hm
  intro m n hm hn hmn
  rw [Nat.mul_mod]
  specialize hm (left_ne_zero_of_mul hmn)
  specialize hn (right_ne_zero_of_mul hmn)
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> rw [hm,hn] <;> decide

theorem sigma_scale {p m : ℕ} (hp : 0 < p) (hm : (p*(p*m))%2 = 1) :
    sigma 2 m ≤ sigma 2 (p*(p*m)) := by
  have h₁ := twice_sigma (odd_dvd hm (dvd_trans (dvd_mul_left ..) (dvd_mul_left ..) :
    m ∣ p*(p*m)))
  have h₂ := twice_sigma hm
  have hs : scale p '' reps 2 m ⊆ reps 2 (p*(p*m)) := by
    rintro _ ⟨z,hz,rfl⟩
    change quad 2 z = m at hz
    change quad 2 (scale p z) = ↑(p*(p*m))
    simp only [quad,scale,Nat.cast_mul,← hz]
    ring
  have h₃ := Set.ncard_le_ncard hs (reps_fin (by decide) _)
  rw [Set.ncard_image_of_injective _ (scale_inj hp)] at h₃
  unfold g at h₁ h₂
  omega

theorem compare_sigma {m : ℕ} (hm : m%2 = 1)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p%8 ≠ 5) : sigma 1 m ≤ sigma 2 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ha : Allowed m 7
    · apply le_of_eq
      apply sum_congr rfl
      intro d hd
      obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
      have hv := no_35 (m := d) (fun p hp he => ha p hp (dvd_trans he hd))
        (by rintro rfl; simp_all)
      rcases hv with he|he <;> simp [chi,valid,he]
    unfold Allowed at ha
    push Not at ha
    obtain ⟨p,hp,hd,h₁,h₂⟩ := ha
    have ht := h p hp hd
    have ho := odd_dvd hm hd
    have hv : p%8 = 3 := by omega
    obtain ⟨a,rfl⟩ := hd
    have hrec := sigma_rec hp ho (odd_dvd hm (dvd_mul_left ..)) 1
    have he : chi 1 p = -1 := by simp [chi,valid,hv]
    rw [he] at hrec
    by_cases hd : p ∣ a
    · rw [if_pos hd] at hrec
      obtain ⟨b,rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hp.pos] at hrec
      have hb : b ∣ p*(p*b) := dvd_trans (dvd_mul_left ..) (dvd_mul_left ..)
      have hb' := odd_dvd hm hb
      have hh : b < p*(p*b) := by
        have h₁ : b < p*b := by nlinarith [hp.two_le,show 0 < b by omega]
        nlinarith [hp.two_le]
      have h₃ := ih b hh hb' (fun q hq hdq => h q hq (dvd_trans hdq hb))
      have h₄ := sigma_scale hp.pos hm
      linarith
    · rw [if_neg hd] at hrec
      linarith [sigma_nonneg (.inr rfl) hm]

def oriented (m : ℕ) := {z ∈ reps 1 m | (8:ℤ) ∣ z.2}

theorem oriented_pair {n x : ℕ} {z : Pt} (hx : x^4 < n)
    (hm : ∀ t : ℕ, n-x^4 ≠ 8*t^2) (hz : z ∈ oriented (8*(n-x^4)+1)) :
    P n x (z.1.natAbs/2) ∧ z.1.natAbs%2 = 1 := by
  have h₁ := quad_nat hz.1
  obtain ⟨t,ht⟩ := Int.natCast_dvd.mp (show ((8:ℕ):ℤ) ∣ z.2 from hz.2)
  rw [ht,mul_pow,one_mul] at h₁
  norm_num at h₁
  have h₂ := square_cases z.1.natAbs
  have h₃ : z.1.natAbs ≠ 1 := by
    intro e
    rw [e] at h₁
    exact hm t (by omega)
  have h₄ : z.1.natAbs = 2*(z.1.natAbs/2)+1 := by omega
  have h₅ := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (z.1.natAbs/2))
  have h₆ : z.1.natAbs^2 = 8*((z.1.natAbs/2)*(z.1.natAbs/2+1)/2)+1 := by nlinarith [congrArg (fun t : ℕ => t^2) h₄]
  exact ⟨⟨by omega,t,.inr (by omega)⟩,by omega⟩

theorem oriented_le {n x : ℕ} (h : ¬GoalAt n) (hx : x^4 < n)
    (hm : ∀ t : ℕ, n-x^4 ≠ 8*t^2) :
    (oriented (8*(n-x^4)+1)).ncard ≤ 4 := by
  let f (z : Pt) := (decide (0 ≤ z.1),decide (0 ≤ z.2))
  have hi : Set.InjOn f (oriented (8*(n-x^4)+1)) := by
    intro u hu v hv he
    obtain ⟨hu',hu₁⟩ := oriented_pair hx hm hu
    obtain ⟨hv',hv₁⟩ := oriented_pair hx hm hv
    have h₀ : u.1.natAbs/2 = v.1.natAbs/2 := by
      by_contra hn
      exact h (ofTwo hu' hv' (.inr hn))
    have ha : u.1.natAbs = v.1.natAbs := by omega
    apply key_inj (by decide) hu.1 hv.1 ha
    unfold key
    rw [ha]
    exact congrArg (Prod.mk _) he
  apply le_trans (Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hi)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  decide

def swap (d : Bool) (z : Pt) : Pt := if d then z.swap else z

theorem swap_inj (d : Bool) : Function.Injective (swap d) := by
  cases d <;> simp [swap,Function.Injective]

theorem odd_swap {m : ℕ} (hm : m%8 = 5) {z : Pt} (hz : z ∈ reps 1 m) :
    ∃ d : Bool, swap d z ∈ reps 1 m ∧ (swap d z).1%2 = 1 ∧ (swap d z).2%4 = 2 := by
  have hh := quad_nat hz
  rw [one_mul] at hh
  have hu := square_cases z.1.natAbs
  have hv := square_cases z.2.natAbs
  have ht := Int.natAbs_eq z.1
  have hs := Int.natAbs_eq z.2
  by_cases h : z.1%2 = 1
  · exact ⟨false,hz,h,by change z.2%4 = 2; omega⟩
  · refine ⟨true,?_,by change z.2%2=1; omega,by change z.1%4=2; omega⟩
    change z.1^2+(↑(1:ℕ):ℤ)*z.2^2 = ↑m at hz
    change z.2^2+(↑(1:ℕ):ℤ)*z.1^2 = ↑m
    simpa [add_comm] using hz

def flip (s : Bool) (b : ℤ) := if s then -b else b

theorem mod_four {a b : ℤ} (ha : a%2 = 1) (hb : b%4 = 2) : (a*b)%4 = 2 := by
  rw [Int.mul_emod,hb]
  omega

theorem flip_exists {a b u v : ℤ} (ha : a%2 = 1) (hb : b%4 = 2)
    (hu : u%2 = 1) (hv : v%4 = 2) :
    ∃ s : Bool, (8:ℤ) ∣ flip s b*u+a*v := by
  have h₁ := mod_four ha hv
  have h₂ := mod_four hu hb
  rw [mul_comm u b] at h₂
  by_cases h : (8:ℤ) ∣ b*u+a*v
  · exact ⟨false,h⟩
  · exact ⟨true,by change (8:ℤ) ∣ -b*u+a*v; rw [neg_mul]; omega⟩

theorem orient_size {p m : ℕ} (hp : p.Prime) (hp₅ : p%8 = 5) (hm : m%8 = 5) :
    g 1 m ≤ 4*(oriented (p*m)).ncard := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,hp₅])
  have ht : (a,b) ∈ reps 1 p := he
  obtain ⟨d₀,hz,h₁,h₂⟩ := odd_swap hp₅ ht
  generalize swap d₀ (a,b) = z at hz h₁ h₂
  have hnorm (s : Bool) : z.1^2+(↑(1:ℕ):ℤ)*(flip s z.2)^2 = p := by
    change z.1^2+(↑(1:ℕ):ℤ)*z.2^2 = p at hz
    cases s <;> simpa [flip] using hz
  let F (k : Bool × Bool) (w : Pt) := act 1 z.1 (flip k.2 z.2) (swap k.1 w)
  have hex (w : Pt) (hw : w ∈ reps 1 m) : ∃ k, F k w ∈ oriented (p*m) := by
    obtain ⟨d,hd,h₃,h₄⟩ := odd_swap hm hw
    obtain ⟨s,hs⟩ := flip_exists h₁ h₂ h₃ h₄
    refine ⟨(d,s),?_,hs⟩
    change quad 1 (swap d w) = m at hd
    change quad 1 (act 1 z.1 (flip s z.2) (swap d w)) = ↑(p*m)
    rw [quad_act,hnorm,hd,Nat.cast_mul]
  choose! k hk using hex
  let T := (Set.univ : Set (Bool × Bool)) ×ˢ oriented (p*m)
  let code (w : Pt) := (k w,F (k w) w)
  have hc : Set.InjOn code (reps 1 m) := by
    intro v hv w hw he
    obtain ⟨hk',he'⟩ := Prod.mk.inj he
    rw [hk'] at he'
    exact swap_inj _ (act_inj hp.pos (hnorm (k w).2) he')
  have hf : (oriented (p*m)).Finite := (reps_fin (by decide) _).subset (fun _ h => h.1)
  have hs := Set.ncard_le_ncard_of_injOn (s := reps 1 m) (t := T) code
    (fun w hw => ⟨Set.mem_univ _,hk w hw⟩) hc ((Set.finite_univ).prod hf)
  unfold T at hs
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card] at hs
  exact hs

theorem five_bound {p m : ℕ} (hp : p.Prime) (hp₅ : p%8 = 5) (hm : m%8 = 5) :
    sigma 1 (p*m) ≤ 2*((oriented (p*m)).ncard:ℤ) := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,hp₅])
  have h := split_rec (m := m) hp (by omega) (by decide) he ha
  have ho : (p*m)%2 = 1 := by rw [Nat.mul_mod,show p%2=1 by omega,show m%2=1 by omega]
  have h₁ := formula (.inl rfl) ho
  rw [if_pos rfl] at h₁
  have h₂ := orient_size hp hp₅ hm
  omega

theorem second_present {n x : ℕ} (h : ¬GoalAt n) (hx : x^4 < n)
    (h₀ : ∀ t : ℕ, n-x^4 ≠ 8*t^2)
    (hs : sigma 1 (8*(n-x^4)+1) ≠ 0) :
    (∃ y, P n x y) ∧ sigma 1 (8*(n-x^4)+1) ≤ 8 := by
  let N := 8*(n-x^4)+1
  have h₈ : N%8 = 1 := by unfold N; omega
  have ho : N%2 = 1 := by omega
  have h₁ := sigma_nonneg (.inl rfl) ho
  by_cases hf : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p%8 = 5
  · obtain ⟨p,hp,⟨m,he⟩,hp₅⟩ := hf
    have hm : m%8 = 5 := by rw [he,Nat.mul_mod,hp₅] at h₈; omega
    have h₂ := five_bound hp hp₅ hm
    rw [← he] at h₂
    have h₃ := oriented_le h hx h₀
    change sigma 1 N ≠ 0 at hs
    change (oriented N).ncard ≤ 4 at h₃
    have ht : 0 < (oriented N).ncard := by omega
    have hv : (oriented N).Finite := (reps_fin (by decide) _).subset (fun _ h => h.1)
    obtain ⟨z,hz⟩ := (Set.ncard_pos hv).mp ht
    exact ⟨⟨_,(oriented_pair hx h₀ hz).1⟩,show sigma 1 N ≤ 8 by omega⟩
  · push Not at hf
    have h₂ := compare_sigma ho hf
    have h₃ := twice_sigma ho
    have h₄ : g 2 N ≤ 8 := g_bound h hx
    change sigma 1 N ≠ 0 at hs
    exact ⟨of_sigma hx (show sigma 2 N ≠ 0 by omega),show sigma 1 N ≤ 8 by omega⟩

theorem second_bound {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x^4 < n ∧ ∀ t : ℕ, n-x^4 ≠ 8*t^2) :
    total 1 n s ≤ 8 := by
  unfold total
  by_cases hz : ∃ x ∈ s, sigma 1 (8*(n-x^4)+1) ≠ 0
  · obtain ⟨x,hx,he⟩ := hz
    obtain ⟨⟨y,hy⟩,h₁⟩ := second_present h (hs x hx).1 (hs x hx).2 he
    rw [sum_eq_single_of_mem x hx]
    · exact h₁
    · intro u hu hne
      by_contra hc
      obtain ⟨v,hv⟩ := (second_present h (hs u hu).1 (hs u hu).2 hc).1
      exact h (ofTwo hv hy (.inl hne))
  · push Not at hz
    rw [sum_eq_zero hz]
    decide

def bias (d : ℕ) : ℤ := if d%8 = 1 then 1 else if d%8 = 7 then -1 else 0

theorem chi_both {d : ℕ} (hd : d%2 = 1) : chi 1 d + chi 2 d = 2*bias d := by
  have h : d%8 = 1 ∨ d%8 = 3 ∨ d%8 = 5 ∨ d%8 = 7 := by omega
  rcases h with h|h|h|h <;> norm_num [chi,valid,bias,h]

theorem sigma_both {m : ℕ} (hm : m%2 = 1) :
    sigma 1 m + sigma 2 m = 2*∑ d ∈ m.divisors, bias d := by
  unfold sigma
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun d hd => chi_both (odd_dvd hm (Nat.mem_divisors.mp hd).1)

def res (n x : ℕ) := 8*(n-x^4)+1
def eligible (n x : ℕ) := x^4 < n ∧ ∀ t : ℕ, n-x^4 ≠ 8*t^2
def pool (n : ℕ) := {x ∈ range n | x^4 < n ∧ n-x^4 ≠ 8*((n-x^4)/8).sqrt^2}

theorem pool_spec {n x : ℕ} : x ∈ pool n ↔ eligible n x := by
  constructor
  · intro h
    obtain ⟨_,hx,he⟩ := mem_filter.mp h
    exact ⟨hx,fun t ht => he (by rw [ht,Nat.mul_div_cancel_left _ (by decide),(Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self t) (by decide)⟩ : t = (t^2).sqrt).symm])⟩
  · rintro ⟨hx,he⟩
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.le_self_pow (by decide) _) hx),
      hx,he _⟩

theorem balance_bound {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    ∑ x ∈ s, ∑ d ∈ (res n x).divisors, bias d ≤ 6 := by
  have h₁ := first_bound h (fun x hx => (hs x hx).1)
  have h₂ := second_bound h (s := s) hs
  have he : total 1 n s + total 2 n s = 2*∑ x ∈ s, ∑ d ∈ (res n x).divisors, bias d := by
    unfold total res
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => sigma_both (by omega)
  omega

theorem complement_bias {m d : ℕ} (hm : m%8 = 1) (hd : d ∣ m) :
    bias (m/d) = bias d := by
  have hv : d*(m/d)%8 = 1 := by rw [Nat.mul_div_cancel' hd,hm]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → b.val = a.val := by decide
  have he := hh ⟨d%8,by omega⟩ ⟨m/d%8,by omega⟩ hv
  change m/d%8 = d%8 at he
  unfold bias
  rw [he]

def low (m : ℕ) := ∑ d ∈ m.divisors, if d^2 < m then bias d else 0
def middle (m : ℕ) := ∑ d ∈ m.divisors, if d^2 = m then bias d else 0

theorem fold {m : ℕ} (hm : m%8 = 1) : ∑ d ∈ m.divisors, bias d = 2*low m + middle m := by
  have hm' : m ≠ 0 := by omega
  have he (d : ℕ) (hd : d ∈ m.divisors) : m/d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hm'⟩
  have hv (d : ℕ) (hd : d ∈ m.divisors) : m/(m/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm'
  have hh : (∑ d ∈ m.divisors, if (m/d)^2 < m then bias (m/d) else 0) = low m := by
    exact sum_bij' (fun d _ => m/d) (fun d _ => m/d) he he hv hv (fun _ _ => rfl)
  rw [two_mul,← hh]
  conv_rhs => lhs; rhs; rw [hh]
  unfold low middle
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hm₁ := Nat.mul_div_cancel' hd'
  have hd₁ : 0 < d := Nat.pos_of_dvd_of_pos hd' (by omega)
  have hm₂ : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) hd') hd₁
  rw [complement_bias hm hd']
  rcases lt_trichotomy d (m/d) with h|h|h
  · rw [if_neg (by nlinarith : ¬ (m/d)^2 < m),if_pos (by nlinarith : d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring
  · have he : d^2 = m := by nlinarith
    rw [← h,if_neg (not_lt.mpr he.ge),if_pos he]
    ring
  · rw [if_pos (by nlinarith : (m/d)^2 < m),if_neg (by nlinarith : ¬d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring

theorem middle_low (m : ℕ) : -1 ≤ middle m := by
  unfold middle
  rw [← sum_filter]
  have h : #{d ∈ m.divisors | d^2=m} ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₁ := sum_le_sum (s := {d ∈ m.divisors | d^2=m})
    (f := fun _ => (-1:ℤ)) (g := bias) (fun d _ => by unfold bias; split_ifs <;> omega)
  rw [sum_const,nsmul_eq_mul] at h₁
  omega

theorem middle_pair {n x : ℕ} (hx : x^4 < n) (hm : middle (res n x) ≠ 0) :
    ∃ y, P n x y := by
  have hs : ∃ d, d^2 = res n x := by
    by_contra! h
    exact hm (sum_eq_zero fun d _ => if_neg (h d))
  obtain ⟨d,hd⟩ := hs
  unfold res at hd
  have h₀ := square_cases d
  have h₁ : 3 ≤ d := by
    by_contra! h
    interval_cases d <;> omega
  exact ⟨_,p_of_odd (x := x) (z := 0) (Nat.odd_iff.mpr (by omega : d%2=1)) h₁ (by omega)⟩

theorem middle_bound {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n) :
    -1 ≤ ∑ x ∈ s, middle (res n x) := by
  by_cases hz : ∃ x ∈ s, middle (res n x) ≠ 0
  · obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy⟩ := middle_pair (hs x hx) he
    rw [sum_eq_single_of_mem x hx]
    · exact middle_low _
    · intro u hu hne
      by_contra hc
      obtain ⟨v,hv⟩ := middle_pair (hs u hu) hc
      exact h (ofTwo hv hy (.inl hne))
  · push Not at hz
    rw [sum_eq_zero hz]
    decide

theorem low_bound {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    ∑ x ∈ s, low (res n x) ≤ 3 := by
  have h₁ := balance_bound h hs
  have h₂ := middle_bound h (fun x hx => (hs x hx).1)
  have he (x : ℕ) := fold (m := res n x) (by unfold res; omega)
  simp_rw [he] at h₁
  rw [sum_add_distrib,← mul_sum] at h₁
  omega

def bound (n : ℕ) := (8*n+1).sqrt
def block (n d : ℕ) (s : Finset ℕ) :=
  {x ∈ s | d^2 < res n x ∧ 8*x^4 ≡ 8*n+1 [MOD d]}

def score (n : ℕ) (s : Finset ℕ) :=
  ∑ d ∈ Icc 1 (bound n), bias d * (block n d s).card

theorem low_expansion {n x : ℕ} (hx : x^4 < n) :
    low (res n x) = ∑ d ∈ Icc 1 (bound n),
      if d^2 < res n x ∧ 8*x^4 ≡ 8*n+1 [MOD d] then bias d else 0 := by
  unfold low
  rw [← sum_filter,← sum_filter]
  suffices h : {d ∈ (res n x).divisors | d^2 < res n x} =
      {d ∈ Icc 1 (bound n) | d^2 < res n x ∧ 8*x^4 ≡ 8*n+1 [MOD d]} by rw [h]
  ext d
  have hr : res n x = 8*n+1-8*x^4 := by unfold res; omega
  have hp : 0 < res n x := by unfold res; omega
  have hv : 8*x^4 ≡ 8*n+1 [MOD d] ↔ d ∣ res n x := by
    rw [Nat.modEq_iff_dvd' (by omega),hr]
  simp only [mem_filter,mem_div hp.ne',mem_Icc,hv]
  refine ⟨fun ⟨hd,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hp,Nat.le_sqrt'.mpr (by omega)⟩,hl,hd⟩,
    fun ⟨_,hl,hd⟩ => ⟨hd,hl⟩⟩

theorem score_eq {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n) :
    score n s = ∑ x ∈ s, low (res n x) := by
  symm
  rw [sum_congr rfl (fun x hx => low_expansion (hs x hx)),sum_comm]
  unfold score
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem via_score {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x)
    (he : 4 ≤ score n s) : GoalAt n := by
  by_contra h
  rw [score_eq (fun x hx => (hs x hx).1)] at he
  have := low_bound h hs
  omega

theorem solve_of_score (hs : ∀ n : ℕ, 1000000 < n → 4 ≤ score n (pool n)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  · exact via_score (fun _ h => pool_spec.mp h) (hs n h)
end DivSum
set_option exponentiation.threshold 4096

namespace DivSum
open Finset Sift

def screen (n H Z : ℕ) :=
  (candidates n H (primesTo Z)).image (fun i => phase n+2*i)

theorem screen_card (n H Z : ℕ) :
    (screen n H Z).card = (candidates n H (primesTo Z)).card :=
  card_image_of_injective _ (by intro a b h; dsimp at h; omega)

theorem screen_spec {n H Z x : ℕ} (hn : (2*H)^4 ≤ n) (hx : x ∈ screen n H Z) :
    eligible n x ∧ ∀ p : ℕ, p.Prime → p ∣ res n x → Z < p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨phase_spec hn (mem_range.mp (mem_filter.mp hi).1),fun _ => large_prime hn hi⟩

theorem block_one {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    block n 1 s = s := by
  apply filter_true_of_mem
  intro x hx
  have := (hs x hx).1
  exact ⟨by unfold res; omega,by unfold Nat.ModEq; omega⟩

theorem block_rough {n H Z d : ℕ} (hn : (2*H)^4 ≤ n)
    (he : (block n d (screen n H Z)).Nonempty) :
    ∀ p : ℕ, p.Prime → p ∣ d → Z < p := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨hx,_,hd⟩ := mem_filter.mp hx
  obtain ⟨⟨hx,_⟩,hr⟩ := screen_spec hn hx
  have ht : d ∣ res n x := by
    rw [show res n x = 8*n+1-8*x^4 by unfold res; omega]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hd
  exact fun p hp h => hr p hp (dvd_trans h ht)

def moduli (n Z : ℕ) : Finset ℕ :=
  {d ∈ (Icc 1 (bound n)).erase 1 | ∀ p ∈ d.primeFactors, Z < p}

theorem screen_score {n H Z : ℕ} (hn : (2*H)^4 ≤ n) :
    score n (screen n H Z) = (screen n H Z).card +
      ∑ d ∈ moduli n Z, bias d * (block n d (screen n H Z)).card := by
  have ho : 1 ∈ Icc 1 (bound n) :=
    mem_Icc.mpr ⟨le_rfl,Nat.le_sqrt'.mpr (by simp)⟩
  unfold score
  rw [← add_sum_erase _ _ ho,block_one (fun _ hx => (screen_spec hn hx).1),
    show bias 1 = 1 by decide,one_mul]
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd he
  have hz : block n d (screen n H Z) = ∅ := by
    by_contra hh
    apply he
    refine mem_filter.mpr ⟨hd,fun p hp => ?_⟩
    exact block_rough hn (nonempty_iff_ne_empty.mpr hh) p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  simp [hz]

theorem modulus_length {n Z d : ℕ} (hz : 2 ≤ Z) (hn : n < (2*(Z^2)^498)^4)
    (hd : d ∈ moduli n Z) : d.primeFactorsList.length ∈ Icc 1 1995 := by
  obtain ⟨hd,hh⟩ := mem_filter.mp hd
  obtain ⟨he,hd⟩ := mem_erase.mp hd
  obtain ⟨h₀,hl⟩ := mem_Icc.mp hd
  have hp : d ≠ 0 := by omega
  have ht : d.primeFactorsList ≠ [] := by rw [Ne,Nat.primeFactorsList_eq_nil]; tauto
  have hb := List.pow_card_le_prod d.primeFactorsList Z
    (fun p h => (hh p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList h,
      Nat.dvd_of_mem_primeFactorsList h,hp⟩)).le)
  rw [Nat.prod_primeFactorsList hp] at hb
  have hc := (Nat.pow_le_pow_left hb 2).trans (Nat.le_sqrt'.mp hl)
  rw [← pow_mul] at hc
  have hg := (Nat.pow_lt_pow_iff_right hz).mp (lt_of_le_of_lt hc (residual_bound hz hn))
  exact mem_Icc.mpr ⟨List.length_pos_iff.mpr ht,by omega⟩

def layer (n H Z k : ℕ) :=
  ∑ d ∈ moduli n Z with d.primeFactorsList.length = k,
    bias d * (block n d (screen n H Z)).card

theorem layer_sum {n H Z : ℕ} (hz : 2 ≤ Z) (hn : (2*H)^4 ≤ n)
    (hn' : n < (2*(Z^2)^498)^4) :
    (screen n H Z).card + ∑ k ∈ Icc 1 1995, layer n H Z k = score n (screen n H Z) := by
  rw [screen_score hn]
  exact congrArg (_ + ·) (sum_fiberwise_of_maps_to
    (fun _ hd => modulus_length hz hn' hd) _)

theorem negative_layer {n : ℕ} (hn : (2*2^498)^4 ≤ n) (h : ¬GoalAt n) :
    ∃ j, let Z := cutoff j;
      (2*Z^498)^4 ≤ n ∧ n < (2*(Z^2)^498)^4 ∧
      ∃ k ∈ Icc 1 1995, 1995 * layer n (Z^498) Z k + (Z:ℤ)^377 ≤ 3 := by
  obtain ⟨j,h₁,h₂⟩ := choose_level hn
  let Z := cutoff j
  refine ⟨j,h₁,h₂,?_⟩
  let s := screen n (Z^498) Z
  have hs (x : ℕ) (hx : x ∈ s) := (screen_spec h₁ hx).1
  have he : score n s ≤ 3 := by
    rw [score_eq (fun x hx => (hs x hx).1)]
    exact low_bound h hs
  have hc : (Z:ℤ)^377 ≤ s.card := by
    unfold s
    rw [screen_card]
    exact_mod_cast rough_count n j
  have ha : (s.card:ℤ) + ∑ k ∈ Icc 1 1995, layer n (Z^498) Z k ≤ 3 :=
    (layer_sum (cutoff_le j) h₁ h₂).trans_le he
  by_contra! hbad
  have ht : ∑ _k ∈ Icc 1 1995, (3 - (Z:ℤ)^377) <
      ∑ k ∈ Icc 1 1995, 1995 * layer n (Z^498) Z k := by
    apply sum_lt_sum_of_nonempty ⟨1,mem_Icc.mpr ⟨le_rfl,by decide⟩⟩
    intro k hk
    exact sub_lt_iff_lt_add.mpr (hbad k hk)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,← mul_sum] at ht
  change (1995:ℤ) * (3 - (Z:ℤ)^377) < _ at ht
  omega

theorem block_indices {n H Z d : ℕ} (hd : 0 < d) (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    (block n d (screen n H Z)).card =
    #{i ∈ candidates n H (primesTo Z) | (phase n+2*i)%d ∈ blocked n d} := by
  symm
  apply card_bij (fun i _ => phase n+2*i)
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hl : i < H := mem_range.mp (mem_filter.mp hi).1
    have ht : phase n+2*i ≤ 2*H := by unfold phase; split <;> omega
    have := Nat.pow_le_pow_left ht 4
    refine mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,by unfold res; omega,?_⟩
    have hm : (phase n+2*i)%d ≡ phase n+2*i [MOD d] := Nat.mod_mod _ _
    exact ((hm.pow 4).mul_left 8).symm.trans (mem_filter.mp he).2
  · intro i _ k _ he
    omega
  · intro x hx
    obtain ⟨hx,_,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hm : (phase n+2*i)%d ≡ phase n+2*i [MOD d] := Nat.mod_mod _ _
    exact ⟨i,mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
      ((hm.pow 4).mul_left 8).trans he⟩⟩,rfl⟩

def propD (n j : ℕ) := density (blocked n) (primesTo (cutoff j))

theorem valid_at {n p j : ℕ} (hp : p ∈ primesTo (cutoff j)) :
    Valid (blocked n) p ∧ p ≠ 2 ∧ p ≤ cutoff j := by
  obtain ⟨hl,hp,h₂⟩ := mem_primesTo.mp hp
  exact ⟨block_valid hp h₂,h₂,hl⟩

theorem round_error {C H L D d t : ℚ} (hd : 0 < d) (ht : 1 ≤ t) (hh : t*d ≤ H)
    (hD : 0 ≤ D) (hl : |L - H/d| ≤ 1)
    (he : t * |C - L*D| ≤ 2^241 * L * D) :
    |t * (d*C - H*D)| ≤ 2^243 * H * D := by
  have ht' : 0 ≤ t := by linarith
  have hl' : |d*L-H| ≤ d := by
    rw [show d*L-H = d*(L-H/d) by field_simp,abs_mul,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hl
  have h₁ := mul_le_mul_of_nonneg_left he hd.le
  have h₂ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hl' ht').trans hh) hD
  have h₃ := mul_le_mul_of_nonneg_right (show d*L ≤ 2*H by
    linarith [le_abs_self (d*L-H),mul_le_mul_of_nonneg_right ht hd.le]) hD
  have h₄ := mul_nonneg (show 0 ≤ H by linarith [mul_nonneg ht' hd.le]) hD
  rw [show t*(d*C-H*D) = d*t*(C-L*D)+t*(d*L-H)*D by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul (d*t),abs_of_nonneg (mul_nonneg hd.le ht'),abs_mul _ D,abs_of_nonneg hD,
    abs_mul t,abs_of_nonneg ht']
  linarith

theorem root_est {n H d j s r : ℕ} (hd : 0 < d) (h₂ : d.Coprime 2)
    (hr : r < d) (hz : ∀ p : ℕ, p.Prime → p ∣ d → cutoff j < p)
    (hh : (cutoff j)^(256+s)*d ≤ H) :
    |(2:ℚ)^s * (d*(#{i ∈ candidates n H (primesTo (cutoff j)) |
      (phase n+2*i)%d = r}:ℚ) - H*propD n j)| ≤ 2^243 * H * propD n j := by
  obtain ⟨k,hk,hk'⟩ := index_residue (a := phase n) h₂ hr
  simp_rw [hk']
  unfold candidates
  rw [filter_class hk]
  have hm (p : ℕ) (hp : p ∈ primesTo (cutoff j)) : p.Coprime (2*d) := by
    obtain ⟨hl,hp,h₂⟩ := mem_primesTo.mp hp
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr h₂).mul_right
      (hp.coprime_iff_not_dvd.mpr fun h => (hz p hp h).not_ge hl)
  have hL : (cutoff j)^(256+s) ≤ len d H k := by
    have := (Nat.le_div_iff_mul_le hd).mpr hh
    unfold len
    omega
  have hb : 2^s*d ≤ H := by
    apply le_trans _ hh
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (cutoff_le j) s).trans
      (Nat.pow_le_pow_right (by have := cutoff_le j; omega) (by omega))
  have hs := fun p (hp : p ∈ primesTo (cutoff j)) => valid_at (n := n) hp
  exact round_error (by positivity) (one_le_pow₀ (by norm_num)) (by exact_mod_cast hb)
    (density_pos (fun p hp => (hs p hp).1)).le (len_error hd)
    (sieve_bound j hs _ _ _ s hm hL)

theorem block_est {n H d j s : ℕ} (hd : 0 < d) (h₂ : d.Coprime 2)
    (hz : ∀ p : ℕ, p.Prime → p ∣ d → cutoff j < p)
    (hh : (cutoff j)^(256+s)*d ≤ H) (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    |(2:ℚ)^s * (d*((block n d (screen n H (cutoff j))).card:ℚ)
      - (blocked n d).card * (H*propD n j))| ≤
      (blocked n d).card * (2^243 * H * propD n j) := by
  rw [block_indices hd hn,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (r : ℕ) : ℚ := #{i ∈ candidates n H (primesTo (cutoff j)) |
      (phase n+2*i)%d = r}
  let E (r : ℕ) := (2:ℚ)^s * (d*C r - H*propD n j)
  have h : |∑ r ∈ blocked n d, E r| ≤ ∑ _r ∈ blocked n d, 2^243 * H * propD n j :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
      root_est hd h₂ (mem_range.mp (mem_filter.mp hr).1) hz hh)
  unfold E C at h
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul] at h
  exact h
end DivSum

namespace Wave
open Finset
noncomputable section

theorem weight_bound {N H Q n : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n < N) : W H Q N n ≤ a (n+1)*Q^4 := by
  let S := {p ∈ region H Q | value p ≡ n [MOD N]}
  let T := range Q ×ˢ range Q
  let R := (finitePairs (n+1)).toFinset
  let f (p : Entry) := ((p.1,2*total p.2.1+1),p.2.1.1,p.2.2.1)
  have h₀ (p : Entry) (hp : p ∈ S) : value p = n :=
    (mem_filter.mp hp).2.eq_of_lt_of_lt (value_lt he hh (mem_filter.mp hp).1) hn
  have hm : Set.MapsTo f S (↑(R ×ˢ (T ×ˢ T)) : Set ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) := by
    intro p hp
    obtain ⟨_,hi,hz⟩ := show p.1 ∈ range H ∧ p.2.1 ∈ triples Q ∧ p.2.2 ∈ triples Q by
      simpa only [region,mem_product] using (mem_filter.mp hp).1
    have hv := value_P p
    rw [h₀ p hp] at hv
    exact mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv,
      mem_product.mpr ⟨(mem_product.mp hi).1,(mem_product.mp hz).1⟩⟩
  have hi : Set.InjOn f S := by
    intro p hp r hr hpr
    obtain ⟨hd,hpr⟩ := Prod.mk.inj hpr
    obtain ⟨hx,hy⟩ := Prod.mk.inj hd
    have he₁ : total p.2.1 = total r.2.1 := by omega
    have hv := (h₀ p hp).trans (h₀ r hr).symm
    unfold value at hv
    rw [hx,he₁] at hv
    have he₂ : total p.2.2 = total r.2.2 := by
      apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
      simpa [pol] using hv
    have ht : ∀ s t : Tri, s.1 = t.1 → total s = total t → s = t := by
      intro s t h₁ h₂
      unfold total at h₂
      rw [h₁] at h₂
      exact Prod.ext h₁ (Nat.add_left_cancel h₂)
    exact Prod.ext hx (Prod.ext (ht _ _ ((Prod.mk.inj hpr).1) he₁)
      (ht _ _ ((Prod.mk.inj hpr).2) he₂))
  have hcard := card_le_card_of_injOn f hm hi
  have hT : (T ×ˢ T).card = Q^4 := by simp [T]; ring
  have hR : R.card = a (n+1) := (Set.ncard_eq_toFinset_card _ (finitePairs _)).symm
  rw [card_product,hT,hR] at hcard
  exact hcard

def thin (Q K j : ℕ) := {n ∈ range (Q^2) | 32*(Q/K)^2 ≤ n ∧ (scaleL K j*a (n+1))^4 ≤ n+1}

theorem thin_lower {n U L H Q N D : ℕ} (hu : 0 < U)
    (hw : L * W H Q N n ≤ H*Q^4)
    (hs : 2*(U*H*Q^4) ≤ L * ∑ t ∈ range U, W H Q N (n+t*D)) :
    (U:ℝ)*H^2*Q^8 ≤ (L:ℝ)^2 * ∑ t ∈ range U, (delta H Q N D n t)^2 := by
  have h₁ : U*H*Q^4 + L*(U*W H Q N n) ≤ L * ∑ t ∈ range U, W H Q N (n+t*D) := by
    have he := Nat.mul_le_mul_left U hw
    linarith
  have h₂ : (U:ℝ)*H*Q^4 ≤ L * ∑ t ∈ range U, delta H Q N D n t := by
    unfold delta
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_sub,le_sub_iff_add_le]
    exact_mod_cast h₁
  have h₃ := sum_mul_sq_le_sq_mul_sq (range U) (fun _ => (1:ℝ)) (delta H Q N D n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < U)
  linarith [pow_le_pow_left₀ (by positivity) h₂ 2,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (L:ℝ))]

theorem thin_variance {n H Q N K R j : ℕ} (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2) (hh : 8*K^2*R.factorial*R^3 ≤ H)
    (hj : R ≤ Sift.cutoff j) (_hl : scaleL K j ≤ H) (hn : n ∈ thin Q K j) :
    (width Q R.factorial R:ℝ)*H^2*Q^8 ≤
      (scaleL K j:ℝ)^2 * ∑ t ∈ range (width Q R.factorial R), (delta H Q N R.factorial n t)^2 := by
  obtain ⟨hn,hn',h⟩ := mem_filter.mp hn
  have ht := mem_range.mp hn
  have hz : scaleL K j*a (n+1) ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [show H^4 = Q^2 by rw [he,← pow_mul]]
    exact h.trans ht
  have hw := Nat.mul_le_mul_left (scaleL K j) (weight_bound hN he (show n < N by omega))
  rw [← mul_assoc] at hw
  apply thin_lower (show 0 < width Q R.factorial R from Nat.succ_pos _)
    (hw.trans (Nat.mul_le_mul_right _ hz))
  unfold scaleL
  linarith only [lower_nearby N hr hk he hh hn' ht hj]

theorem thin_est {H Q h K b j : ℕ} (hq : 1 < Q) (hk : 16 ≤ K)
    (he : Q = H^2) (hH : H = radius h) (hb : b ≤ 2*h+1)
    (hh : 8*K^2*(radius b).factorial*(radius b)^3 ≤ H)
    (hj : radius b ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) :
    (2:ℝ)^b * (thin Q K j).card ≤ (scaleL K j:ℝ)^2 * shiftK * Q^2 := by
  let R := radius b
  let D := R.factorial
  let U := width Q D R
  let N := 64*Q^2
  let S := thin Q K j
  let f (n t : ℕ) := (delta H Q N D n t)^2
  have hn : N = 64*Q^2 := rfl
  have hu : 0 < U := Nat.succ_pos _
  have h₁ := sum_le_sum (fun n hn' => thin_variance
    (radius_pos b) hk he hn hh hj hl hn')
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at h₁
  have h₂ (t : ℕ) (ht : t ∈ range U) :
      (2:ℝ)^b*(N * ∑ n ∈ S, f n t) ≤ shiftK * H^2 * Q^12 := by
    have hD : ∀ q ∈ Icc 1 R, q ∣ D := by
      intro q hq
      exact Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
    have hv : t*D*R^3 ≤ N := by
      have h := Nat.le_of_lt_succ (mem_range.mp ht)
      have h' := (Nat.le_div_iff_mul_le (by unfold D; have := radius_pos b; unfold R; positivity :
        0 < D*R^3)).mp (show t ≤ Q^2/(D*R^3) from h)
      rw [← mul_assoc] at h'
      unfold N
      omega
    have hs : S ⊆ range N := fun n h => mem_range.mpr (by
      have := mem_range.mp (mem_filter.mp h).1; unfold N; omega)
    apply le_trans _ (W_shift hn hq he hH hb hv (fun q hq => dvd_mul_of_dvd_right (hD q hq) t))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
      (by positivity)
  have h₃ := sum_le_sum h₂
  rw [← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_range] at h₃
  have hp : 0 < H := hH ▸ radius_pos h
  exact exception_algebra (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hn) (by positivity) (by unfold shiftK constantK; positivity) h₁ h₃

def scarce (X L : ℕ) := {n ∈ range X | (L*a (n+1))^4 ≤ n+1}

theorem scarce_mono {X Y L : ℕ} (h : X ≤ Y) : scarce X L ⊆ scarce Y L :=
  filter_subset_filter _ (range_mono h)

theorem thin_end {M Q K j : ℕ} (hj : 2*M*(2^16*K^8)^2*shiftNat ≤ j)
    (he : (2:ℝ)^(600*j) * (thin Q K j).card ≤ (scaleL K j:ℝ)^2 * shiftK * Q^2) :
    2*M*(thin Q K j).card ≤ Q^2 := by
  have h₁ : 2^(600*j)*(thin Q K j).card ≤ (scaleL K j)^2*shiftNat*Q^2 := by
    have hc : shiftK = shiftNat := by unfold shiftK constantK shiftNat; norm_num
    rw [hc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(600*j))
  linarith only [Nat.mul_le_mul_left (2*M) h₁, Nat.mul_le_mul_right (Q^2) (scale_dominates hj)]

theorem thin_at_scale {M Q K j : ℕ} (hk : 64*M ≤ K) (_hk' : 0 < K)
    (he : 2*M*(thin Q K j).card ≤ Q^2) :
    M*(scarce (Q^2) (scaleL K j)).card ≤ Q^2 := by
  have hs : scarce (Q^2) (scaleL K j) ⊆ range (32*(Q/K)^2) ∪ thin Q K j := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    by_cases e : n < 32*(Q/K)^2
    · exact mem_union_left _ (mem_range.mpr e)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,le_of_not_gt e,h⟩)
  have h₁ := (card_le_card hs).trans (card_union_le ..)
  rw [card_range] at h₁
  linarith only [he,small_start (Q := Q) hk _hk',Nat.mul_le_mul_left M h₁]
theorem thin_scale (M : ℕ) : ∃ L h₀ : ℕ, ∀ h ≥ h₀, M*(scarce ((radius h)^4) L).card ≤ (radius h)^4 := by
  let K := 64*M+16
  have hk : 16 ≤ K := by unfold K; omega
  let j := 2*M*(2^16*K^8)^2*shiftNat+20
  have hj : 20 ≤ j := Nat.le_add_left .. 
  let b := 600*j
  refine ⟨scaleL K j,1+b+scaleL K j+8*K^2*(radius b).factorial*(radius b)^3,?_⟩
  intro h hh
  have hl := radius_big h
  have hb : 1 < radius h := by omega
  have hq : 1 < (radius h)^2 := one_lt_pow₀ hb (by decide)
  have he := thin_est hq hk rfl rfl (show b ≤ 2*h+1 by omega)
    (by omega) (cutoff_fit hj) (by omega)
  have hv := thin_at_scale (M := M) (K := K) (by unfold K; omega) (by omega)
    (thin_end (j := j) (Nat.le_add_right ..) he)
  rw [← pow_mul] at hv
  exact hv

theorem typical_lower (M : ℕ) : ∃ L X₀ : ℕ, ∀ X ≥ X₀, M*(scarce X L).card ≤ X := by
  obtain ⟨L,h₀,hh⟩ := thin_scale (2^84*M)
  refine ⟨L,(radius h₀)^4,?_⟩
  intro X hX
  have ht (h : ℕ) : h ≤ (radius h)^4 :=
    (radius_big h).le.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h,h₁,h₂,h₃⟩ := greedy_step _ ht hX
  have h₄ := (Nat.mul_le_mul_left (2^84*M) (card_le_card
    (scarce_mono (L := L) h₃.le))).trans (hh (h+1) (by omega))
  rw [radius_next,mul_pow,← pow_mul,show 21*4 = 84 by decide,mul_assoc] at h₄
  exact (Nat.le_of_mul_le_mul_left h₄ (by positivity)).trans h₂

theorem grows_in_density (B M : ℕ) : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    M * #{n ∈ range X | a (n+1) ≤ B} ≤ X := by
  obtain ⟨L,X₀,h⟩ := typical_lower (2*M)
  refine ⟨X₀ + 2*M*(L*B)^4,?_⟩
  intro X hX
  have hs : {n ∈ range X | a (n+1) ≤ B} ⊆ range ((L*B)^4) ∪ scarce X L := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    rcases lt_or_ge n ((L*B)^4) with h₁|h₁
    · exact mem_union_left _ (mem_range.mpr h₁)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left L he) 4).trans (by omega)⟩)
  have ht := (card_le_card hs).trans (card_union_le ..)
  rw [card_range] at ht
  linarith only [Nat.mul_le_mul_left M ht,h X (by omega),hX,Nat.zero_le X₀]
end
end Wave

namespace Wave
open Finset Classical
noncomputable section

theorem large_change {n H Q N K R j : ℕ} (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2) (hh : 8*K^2*R.factorial*R^3 ≤ H)
    (hj : R ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) (hn : n ∈ failures Q K) :
    ∃ t ∈ range (width Q R.factorial R),
      H*Q^4 + scaleL K j * W H Q N n ≤ scaleL K j * W H Q N (n+t*R.factorial) := by
  obtain ⟨hn,hn',h⟩ := mem_filter.mp hn
  have ht := mem_range.mp hn
  have hs := Nat.mul_le_mul hl (W_small hN he (by omega) h)
  let U := width Q R.factorial R
  by_contra! hb
  have hh' : ∑ t ∈ range U, scaleL K j * W H Q N (n+t*R.factorial) <
      ∑ _t ∈ range U, 2 * (H*Q^4) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    intro t ht
    have := hb t ht
    omega
  rw [← mul_sum,sum_const,card_range,smul_eq_mul] at hh'
  unfold U scaleL at hh'
  linarith only [hh',lower_nearby N hr hk he hh hn' ht hj]

def phaseTerm (H Q N n u k : ℕ) : ℝ :=
  (amp H Q ((k:ℝ)/N) * changeBy N u k * e (-((k:ℝ)/N*n))).re

theorem phase_sum (H Q n u : ℕ) {N : ℕ} (hn : 0 < N) :
    ∑ k ∈ range N, phaseTerm H Q N n u k =
    ((W H Q N (n+u):ℝ)-W H Q N n)*N := by
  have he := shift_transform (region H Q) value hn n u
  simp_rw [signal_amp] at he
  have hr := congrArg Complex.re he
  simpa [inv,Complex.re_sum,W,phaseTerm] using hr

theorem large_part {n H Q N K R j T : ℕ} (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2) (hh : 8*K^2*R.factorial*R^3 ≤ H)
    (hj : R ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) (hn : n ∈ failures Q K)
    (hT : 0 < T) (f : ℕ → ℕ) (hf : ∀ k ∈ range N, f k < T) :
    ∃ t ∈ range (width Q R.factorial R), ∃ i ∈ range T,
      (H:ℝ)*Q^4*N ≤ T * ((scaleL K j:ℝ) *
        ∑ k ∈ range N with f k = i, phaseTerm H Q N n (t*R.factorial) k) := by
  obtain ⟨t,ht,hd⟩ := large_change hr hk he hN hh hj hl hn
  refine ⟨t,ht,?_⟩
  have h₁ : 0 < N := by
    have := mem_range.mp (mem_filter.mp hn).1
    omega
  have h₂ : (H:ℝ)*Q^4 + scaleL K j * (W H Q N n:ℝ) ≤
      scaleL K j * (W H Q N (n+t*R.factorial):ℝ) := by exact_mod_cast hd
  by_contra! hb
  have h₃ := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hT.ne') hb
  rw [← mul_sum,← mul_sum,sum_fiberwise_of_maps_to
    (fun k hk => mem_range.mpr (hf k hk)),phase_sum _ _ _ _ h₁,
    sum_const,card_range,nsmul_eq_mul] at h₃
  exact h₃.not_ge (mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N)])
    (Nat.cast_nonneg T))
theorem major_saving {N R u H Q L : ℕ} (hl : 0 < L) (hh : L^2 ∣ H) (hrl : L^21 ≤ R) (hn : 0 < N) (hn' : H^4 ≤ N) (hr : 0 < R)
    (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u) :
    (L:ℝ) * ((R:ℝ)^2 * ∑ k ∈ major N R, ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2) ≤
      170240*(H:ℝ)^2*Q^12 := by
  have h₁ (k : ℕ) (hk : k ∈ major N R) : (R:ℝ)^4 * ‖amp H Q ((k:ℝ)/N)*changeBy N u k‖^2
      ≤ 64*Q^12*‖A H ((k:ℝ)/N)‖^2 := by
    rw [_root_.norm_mul]
    have h := mul_le_mul (amp_size Q H ((k:ℝ)/N)) (shift_small hn hr hk hu hd)
      (by positivity) (by positivity)
    linarith [pow_le_pow_left₀ (by positivity) h 2]
  have h₂ := sum_le_sum h₁
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ := total_arc_bound hl hh hrl hn' hn
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R^2)
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 64*Q^12),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) L)]

theorem major_count {N R : ℕ} (hn : 0 < N) (hr : 0 < R) :
    ((major N R).card:ℝ) ≤ 2660*(R:ℝ)^2 := by
  have h := total_arc_bound (L := 1) (H := 1) (R := R) (by decide) (by decide)
    (by simpa using (show 1 ≤ R from hr)) (by simpa using (show 1 ≤ N from hn)) hn
  simpa [A,wave] using h

theorem major_pointwise {N R u H Q L : ℕ} (n : ℕ)
    (hl : 0 < L) (hh : L^2 ∣ H) (hrl : L^21 ≤ R) (hn : 0 < N) (hn' : H^4 ≤ N)
    (hr : 0 < R) (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u) :
    (L:ℝ)*(∑ k ∈ major N R, phaseTerm H Q N n u k)^2 ≤
      2660*170240*(H:ℝ)^2*Q^12 := by
  let F (k : ℕ) := amp H Q ((k:ℝ)/N)*changeBy N u k
  have ht (k : ℕ) : (phaseTerm H Q N n u k)^2 ≤ ‖F k‖^2 := by
    unfold phaseTerm
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (Complex.abs_re_le_norm _).trans (by rw [_root_.norm_mul,e_norm,mul_one])
  have hc := sum_mul_sq_le_sq_mul_sq (major N R) (fun _ => (1:ℝ)) (phaseTerm H Q N n u)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have hs := hc.trans (mul_le_mul (major_count hn hr) (sum_le_sum (fun k _ => ht k))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  unfold F at hs
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) L),
    major_saving (Q := Q) hl hh hrl hn hn' hr hu hd]
end
end Wave

namespace Wave
open Finset Classical
noncomputable section

theorem major_control {N R u H Q L A : ℕ} (n : ℕ)
    (hl : 0 < L) (hh : L^2 ∣ H) (hrl : L^21 ≤ R) (hn : 0 < N) (hn' : H^4 ≤ N)
    (hr : 0 < R) (hu : u*R^3 ≤ N) (hd : ∀ q ∈ Icc 1 R, q ∣ u)
    (ha : 2660*170240*A^2 ≤ 32^2*L) :
    (A:ℝ)*(∑ k ∈ major N R, phaseTerm H Q N n u k) ≤ 32*H*Q^6 := by
  have h := major_pointwise (Q := Q) n hl hh hrl hn hn' hr hu hd
  have he : (2660:ℝ)*170240*A^2 ≤ 32^2*L := by exact_mod_cast ha
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (A:ℝ)),
    mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ H^2*Q^12)]

theorem major_subset (N R : ℕ) : major N R ⊆ range N := by
  intro k hk
  obtain ⟨_,_,he⟩ := mem_biUnion.mp hk
  exact (mem_filter.mp he).1

theorem width_mul {Q D R t : ℕ} (hd : 0 < D) (hr : 0 < R) (ht : t ∈ range (width Q D R)) :
    t*D*R^3 ≤ Q^2 := by
  rw [mul_assoc]
  exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.le_of_lt_succ (mem_range.mp ht))


theorem minor_necessary {n H Q N K b j : ℕ} (hk : 16 ≤ K)
    (he : Q = H^2) (hN : N = 64*Q^2)
    (hh : 8*K^2*(radius b).factorial*(radius b)^3 ≤ H)
    (hj : radius b ≤ Sift.cutoff j) (hl : scaleL K j ≤ H) (hn : n ∈ failures Q K)
    (ha : 2660*170240*(scaleL K j)^2 ≤ 32^2*2^b) (hd : (2^b)^2 ∣ H) :
    ∃ u : ℕ, u*(radius b)^3 ≤ Q^2 ∧ (radius b).factorial ∣ u ∧
      32*(H:ℝ)*Q^6 ≤ scaleL K j * ∑ k ∈ minor N b, phaseTerm H Q N n u k := by
  obtain ⟨t,ht,hw⟩ := large_change (radius_pos b) hk he hN hh hj hl hn
  let u := t*(radius b).factorial
  have hu : u*(radius b)^3 ≤ Q^2 := width_mul (Nat.factorial_pos _) (radius_pos b) ht
  refine ⟨u,hu,dvd_mul_left _ _,?_⟩
  have h₀ : 0 < N := by
    have := mem_range.mp (mem_filter.mp hn).1
    omega
  have h₁ : H^4 ≤ N := by
    rw [hN,he,← pow_mul]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have h₂ : (2^b)^21 ≤ radius b := by rw [← pow_mul,mul_comm]; exact le_rfl
  have h₃ := major_control (Q := Q) n (by positivity) hd h₂ h₀ h₁ (radius_pos b)
    (show u*(radius b)^3 ≤ N by omega) (fun q hq => dvd_mul_of_dvd_right
      (Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) t) ha
  have h₄ : (H:ℝ)*Q^4 + scaleL K j * (W H Q N n:ℝ) ≤
      scaleL K j * (W H Q N (n+u):ℝ) := by exact_mod_cast hw
  have h₅ := phase_sum H Q n u h₀
  rw [← sum_sdiff (major_subset N (radius b))] at h₅
  have h₆ : (N:ℝ) = 64*Q^2 := by exact_mod_cast hN
  rw [h₆] at h₅
  unfold minor
  linarith only [h₃,congrArg (fun z : ℝ => (scaleL K j:ℝ)*z) h₅,
    mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ 64*Q^2)]


theorem shift_scale {j : ℕ} (hj : 20 ≤ j) :
    2660*170240*(scaleL 32 j)^2 ≤ 32^2*2^(600*j) := by
  have h : scaleL 32 j = 2^(56+240*j) := by
    rw [scaleL,pow_add,show 2^16*32^8 = (2:ℕ)^56 by decide]
  rw [h,← pow_mul]
  have hc : 2660*170240 ≤ (2:ℕ)^29 := by decide
  apply le_trans (Nat.mul_le_mul_right _ hc)
  rw [← pow_add]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem in_window {n H : ℕ} (hn : n < H^4) (hl : H^4 ≤ 16*n) (hf : ¬GoalAt (n+1)) :
    n ∈ failures (H^2) 32 := by
  have h := Nat.pow_le_pow_left (Nat.div_mul_le_self (H^2) 32) 2
  rw [mul_pow,← pow_mul] at h
  refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,hf⟩
  · rwa [← pow_mul]
  · change (H^2/32)^2 * 1024 ≤ H^4 at h
    omega

theorem choose_window {n T D : ℕ} (hd : 0 < D) (hn : ((T+1)*D)^4 ≤ n) :
    ∃ H : ℕ, D ∣ H ∧ T ≤ H ∧ n < H^4 ∧ H^4 ≤ 16*n := by
  have ht (m : ℕ) : m ≤ (m*D)^4 :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨m,hm,h₀,h₁⟩ := greedy_step _ ht hn
  refine ⟨(m+1)*D,dvd_mul_left _ _,(show T ≤ m+1 by omega).trans
    (Nat.le_mul_of_pos_right _ hd),h₁,?_⟩
  have h₂ := Nat.mul_le_mul_right D (show m+1 ≤ 2*m by omega)
  rw [mul_assoc] at h₂
  have h₃ := Nat.pow_le_pow_left h₂ 4
  rw [mul_pow 2] at h₃
  exact h₃.trans (Nat.mul_le_mul_left _ h₀)


theorem large_failure {j : ℕ} (hj : 20 ≤ j) :
    ∃ X : ℕ, ∀ n ≥ X, ¬GoalAt (n+1) →
      ∃ H u : ℕ, n < H^4 ∧ H^4 ≤ 16*n ∧ u*(radius (600*j))^3 ≤ (H^2)^2 ∧
        (radius (600*j)).factorial ∣ u ∧
        32*(H:ℝ)*((H^2:ℕ):ℝ)^6 ≤ scaleL 32 j *
          ∑ k ∈ minor (64*(H^2)^2) (600*j), phaseTerm H (H^2) (64*(H^2)^2) n u k := by
  let b := 600*j
  let T := 8*32^2*(radius b).factorial*(radius b)^3 + scaleL 32 j
  let D := (2^b)^2
  refine ⟨((T+1)*D)^4,?_⟩
  intro n hn hf
  obtain ⟨H,hd,ht,hu,hl⟩ := choose_window (by unfold D; positivity) hn
  obtain ⟨u,h₁,h₂,h₃⟩ := minor_necessary (by decide) rfl rfl
    ((Nat.le_add_right ..).trans ht) (cutoff_fit hj)
    ((Nat.le_add_left ..).trans ht) (in_window hu hl hf) (shift_scale hj) hd
  exact ⟨H,u,hu,hl,h₁,h₂,h₃⟩

end
end Wave


namespace Local
open Finset Wave DivSum
noncomputable section

def psi (d a : ℕ) := e ((a:ℝ)/d)

@[simp] theorem psi_zero (d : ℕ) : psi d 0 = 1 := by simp [psi]

theorem psi_add (d a b : ℕ) : psi d (a+b) = psi d a * psi d b := by
  simp only [psi,Nat.cast_add,add_div,e_add]

theorem psi_eq {d a b : ℕ} (hd : 0 < d) (h : a ≡ b [MOD d]) :
    psi d a = psi d b := by
  have he := (e_mod hd).mpr h
  unfold psi
  rw [← one_mul (e ((b:ℝ)/d)),← he,← e_add,sub_div,sub_add_cancel]

theorem psi_cancel {d k : ℕ} (hk : 0 < k) (a : ℕ) :
    psi (k*d) (k*a) = psi d a := by
  unfold psi
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]

theorem psi_ortho {d : ℕ} (hd : 0 < d) (a : ℕ) :
    ∑ b ∈ range d, psi d (b*a) = if d ∣ a then (d:ℂ) else 0 := by
  simpa only [psi,Nat.cast_mul,mul_div_assoc,Nat.cast_zero,sub_zero,Nat.modEq_zero_iff_dvd]
    using ortho hd a 0

def G (d a : ℕ) := ∑ x ∈ range d, psi d (a*x^2)
def ev {d : ℕ} (t : ZMod d) := psi d t.val

theorem ev_nat (d : ℕ) [NeZero d] (a : ℕ) : ev (a:ZMod d) = psi d a := by
  rw [ev,ZMod.val_natCast]
  exact psi_eq (NeZero.pos d) (Nat.mod_mod _ _)

theorem sum_Z (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    ∑ x, f x = ∑ x ∈ range p, f x := by
  apply sum_bij (fun x _ => x.val)
  · intro x _
    exact mem_range.mpr (ZMod.val_lt x)
  · exact fun x _ y _ he => ZMod.val_injective p he
  · intro i hi
    exact ⟨i,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

theorem sum_ev {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ a : ZMod p, ev (a*t) = if t = 0 then (p:ℂ) else 0 := by
  rw [sum_Z]
  have h (a : ℕ) : ev ((a:ZMod p)*t) = psi p (a*t.val) := by
    rw [← ev_nat,Nat.cast_mul,ZMod.natCast_zmod_val]
  simp_rw [h,psi_ortho (NeZero.pos p),← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]


variable {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) := ZMod p × ZMod p
def form (c : ZMod p) (v : V p) : ZMod p := v.1^2+c*v.2^2
def S (c a : ZMod p) := ∑ v : V p, ev (a*form c v)

theorem S_eq (c a : ℕ) :
    S (c:ZMod p) a = G p a * G p (a*c) := by
  unfold S form G
  rw [Fintype.sum_prod_type,sum_Z,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_Z]
  apply sum_congr rfl
  intro y _
  dsimp
  rw [← psi_add,← ev_nat]
  push_cast
  ring_nf

open Polynomial in
theorem form_surj (h₂ : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) (r : ZMod p) :
    ∃ a b : ZMod p, a^2+c*b^2 = r := by
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C c * (X^2 - C (r/c))
  have hf : f.degree = 2 := degree_X_pow 2
  have hg : g.degree = 2 := by
    unfold g; rw [degree_C_mul hc]
    exact degree_X_pow_sub_C (by decide : 0 < 2) _
  obtain ⟨a,b,he⟩ := FiniteField.exists_root_sum_quadratic hf hg (by
    rw [ZMod.card]; exact ((Fact.out : p.Prime).eq_two_or_odd.resolve_left h₂))
  simp [f,g,mul_sub,mul_div_cancel₀ _ hc] at he
  exact ⟨a,b,by linear_combination he⟩

theorem S_same (h₂ : p ≠ 2) {c a : ZMod p} (hc : c ≠ 0) (ha : a ≠ 0) :
    S c a = S c 1 := by
  obtain ⟨u,v,h⟩ := form_surj h₂ hc a
  let F (z : V p) : V p := (u*z.1-c*v*z.2,v*z.1+u*z.2)
  have hi : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    dsimp at e₁ e₂
    apply Prod.ext <;> dsimp <;> apply mul_left_cancel₀ ha <;> rw [← h]
    · linear_combination u*e₁+c*v*e₂
    · linear_combination -v*e₁+u*e₂
  refine Fintype.sum_bijective F ⟨hi,Finite.surjective_of_injective hi⟩ _ _ ?_
  intro z
  simp only [form,F,one_mul,← h]
  ring_nf


theorem row_count {c : ℕ} (hc : c = 1 ∨ c = 2) (h₂ : p ≠ 2) {y : ZMod p} (hy : y ≠ 0) :
    (∑ x : ZMod p, if x^2+c*y^2 = 0 then (p:ℂ) else 0) =
      (1+(chi c p:ℂ))*p := by
  have hp := (Fact.out : p.Prime)
  have h2 := nonzero_two hp h₂
  have hc' : (c:ZMod p) ≠ 0 := by rcases hc with rfl|rfl <;> simp [h2]
  by_cases hv : valid c p
  · have hsq : IsSquare (-(c:ZMod p)) := by
      rcases hc with rfl|rfl
      · simp [valid] at hv
        rw [Nat.cast_one,ZMod.exists_sq_eq_neg_one_iff]
        omega
      · simpa [ZMod.exists_sq_eq_neg_two_iff h₂,valid] using hv
    obtain ⟨r,hr⟩ := hsq
    have hr' : r ≠ 0 := by intro he; rw [he,zero_mul] at hr; exact hc' (neg_eq_zero.mp hr)
    have hn : r*y ≠ -(r*y) := by
      intro h
      exact mul_ne_zero h2 (mul_ne_zero hr' hy) (by linear_combination h)
    have he (x : ZMod p) : (if x^2+c*y^2 = 0 then (p:ℂ) else 0) =
        (if x = r*y then (p:ℂ) else 0) + (if x = -(r*y) then (p:ℂ) else 0) := by
      simp only [show x^2+c*y^2 = 0 ↔ x^2 = (r*y)^2 by
        rw [mul_pow, sq r,← hr,neg_mul,eq_neg_iff_add_eq_zero],sq_eq_sq_iff_eq_or_eq_neg]
      by_cases hx : x = r*y <;> simp [hx,hn]
    simp_rw [he]
    rw [sum_add_distrib]
    simp [chi,hv]
    ring
  · have hn (x : ZMod p) : x^2+c*y^2 ≠ 0 := by
      intro he
      apply inert_sign hc hp h₂ hv
      refine ⟨x/y,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]
      linear_combination -he
    simp [hn,chi,hv]

theorem sum_zero_ex {f : ZMod p → ℂ} {w : ℂ}
    (h : ∀ a : ZMod p, a ≠ 0 → f a = w) :
    ∑ a, f a = f 0 + ((p:ℂ)-1)*w := by
  have he (a : ZMod p) : f a = (if a = 0 then f 0 - w else 0) + w := by
    by_cases ha : a = 0 <;> simp [ha,h]
  conv_lhs => arg 2; ext a; rw [he]
  rw [sum_add_distrib]
  simp [ZMod.card]
  ring


omit [Fact p.Prime] in
theorem G_prime {c a : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime)
    (h₂ : p ≠ 2) (ha : p.Coprime a) :
    G p a * G p (a*c) = (chi c p:ℂ)*p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := nonzero_two hp h₂
  have hc' : (c:ZMod p) ≠ 0 := by rcases hc with rfl|rfl <;> simp [h2]
  have ha' : (a:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp (hp.coprime_iff_not_dvd.mp ha)
  have h₁ := sum_zero_ex (f := S (c:ZMod p)) (fun _ h => S_same h₂ hc' h)
  have h₀ : S (c:ZMod p) 0 = (p:ℂ)^2 := by
    simp [S,ev,V,ZMod.card,sq]
  rw [h₀] at h₁
  have h₃ : ∑ b, S (c:ZMod p) b =
      (p:ℂ) + (p-1:ℂ) * ((1+(chi c p:ℂ))*p) := by
    unfold S
    rw [sum_comm,Fintype.sum_prod_type,sum_comm]
    simp_rw [sum_ev]
    simp only [form]
    refine (sum_zero_ex (fun _ hy => row_count hc h₂ hy)).trans ?_
    simp
  have hn : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [← S_eq,S_same h₂ hc' ha']
  apply mul_left_cancel₀ hn
  linear_combination h₃ - h₁


theorem sum_rect {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD r*s] → f i = f j)
    (g : ℕ → ℕ → ℕ)
    (hi : ∀ i < r, ∀ j < s, ∀ k < r, ∀ l < s,
      g i j ≡ g k l [MOD r*s] → i = k ∧ j = l) :
    ∑ t ∈ range (r*s), f t = ∑ i ∈ range r, ∑ j ∈ range s, f (g i j) := by
  let e (v : ℕ × ℕ) := g v.1 v.2 % (r*s)
  let T := range r ×ˢ range s
  have hm : Set.MapsTo e T (↑(range (r*s)) : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hinj : Set.InjOn e T := by
    intro v hv w hw he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hv
    obtain ⟨h₃,h₄⟩ := mem_product.mp hw
    obtain ⟨h,h'⟩ := hi _ (mem_range.mp h₁) _ (mem_range.mp h₂) _ (mem_range.mp h₃)
      _ (mem_range.mp h₄) he
    exact Prod.ext h h'
  have hsur := surjOn_of_injOn_of_card_le e hm hinj (by simp [T])
  rw [← sum_product']
  symm
  apply sum_of_injOn e hinj hm (fun i h he => (he (hsur h)).elim)
  exact fun v _ => hf _ _ (Nat.ModEq.symm (Nat.mod_mod _ _))

theorem G_rect {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (a : ℕ) (g : ℕ → ℕ → ℕ)
    (hi : ∀ i < r, ∀ j < s, ∀ k < r, ∀ l < s,
      g i j ≡ g k l [MOD r*s] → i = k ∧ j = l) :
    G (r*s) a = ∑ i ∈ range r, ∑ j ∈ range s, psi (r*s) (a*(g i j)^2) :=
  sum_rect hr hs _ (fun _ _ h => psi_eq (by positivity) ((h.pow 2).mul_left _)) _ hi

theorem G_mult {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) (a : ℕ) :
    G (r*s) a = G r (a*s) * G s (a*r) := by
  have hi (i : ℕ) (hi : i < r) (j : ℕ) (hj : j < s) (k : ℕ) (hk : k < r)
      (l : ℕ) (hl : l < s) (he : s*i+r*j ≡ s*k+r*l [MOD r*s]) : i=k ∧ j=l := by
    have h₁ := he.of_dvd (dvd_mul_right r s)
    have h₂ := he.of_dvd (dvd_mul_left s r)
    simp only [Nat.ModEq,Nat.add_mul_mod_self_left] at h₁
    rw [add_comm,add_comm (s*k)] at h₂
    simp only [Nat.ModEq,Nat.add_mul_mod_self_left] at h₂
    exact ⟨(Nat.ModEq.cancel_left_of_coprime hc (show s*i ≡ s*k [MOD r] from h₁)).eq_of_lt_of_lt hi hk,
      (Nat.ModEq.cancel_left_of_coprime hc.symm (show r*j ≡ r*l [MOD s] from h₂)).eq_of_lt_of_lt hj hl⟩
  rw [G_rect hr hs a (fun i j => s*i+r*j) hi,G,G,sum_mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  rw [show a*(s*i+r*j)^2 = s*(a*s*i^2)+r*(a*r*j^2)+(r*s)*(2*a*i*j) by ring]
  refine (psi_eq (by positivity) (Nat.add_mul_mod_self_left ..)).trans ?_
  rw [psi_add,psi_cancel hr,mul_comm r s,psi_cancel hs]


theorem G_square {q a l : ℕ} (hq : q.Prime) (h₂ : q ≠ 2) (hl : 0 < l)
    (ha : q.Coprime a) :
    G (q*l*q) a = (q:ℂ)*G l a := by
  let d := q*l
  have hd : 0 < d := Nat.mul_pos hq.pos hl
  have h₀ : q ∣ d := dvd_mul_right ..
  have hi (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < d)
      (t : ℕ) (ht : t < q) (he : i+d*j ≡ k+d*t [MOD d*q]) : i=k ∧ j=t := by
    have h := he.eq_of_lt_of_lt (digit_lt hi hj) (digit_lt hk ht)
    have hik := congrArg (· % d) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at hik
    rw [hik] at h
    exact ⟨hik,Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)⟩
  have he (i j : ℕ) :
      psi (d*q) (a*(i+d*j)^2) = psi (d*q) (a*i^2) * psi q (j*(2*a*i)) := by
    rw [show a*(i+d*j)^2 = a*i^2+d*(j*(2*a*i))+(d*q)*(a*l*j^2) by unfold d; ring]
    refine (psi_eq (by have := hq.pos; positivity) (Nat.add_mul_mod_self_left ..)).trans ?_
    rw [psi_add,psi_cancel hd]
  have hu : q.Coprime (2*a) := ((Nat.coprime_primes hq Nat.prime_two).mpr h₂).mul_right ha
  have ht (i : ℕ) : q ∣ 2*a*i ↔ q ∣ i :=
    ⟨hu.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  rw [G_rect hd hq.pos a (fun i j => i+d*j) hi]
  simp_rw [he,← mul_sum,psi_ortho hq.pos,ht,mul_ite,mul_zero]
  rw [← sum_filter,G,mul_sum]
  symm
  apply sum_bij (fun i _ => q*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hq.pos),
      dvd_mul_right ..⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq.pos e
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    obtain ⟨j,rfl⟩ := hh
    exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hi)),rfl⟩
  · intro i _
    rw [mul_comm (q:ℂ),show d*q = q^2*l by unfold d; ring,
      show a*(q*i)^2 = q^2*(a*i^2) by ring,psi_cancel (pow_pos hq.pos _)]


theorem coprime_c {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) :
    d.Coprime c := by
  rcases hc with rfl|rfl
  · exact Nat.coprime_one_right _
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

theorem G_pair {c d a : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (ha : d.Coprime a) :
    G d a * G d (a*c) = (chi c d:ℂ)*d := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases he : d = 1
    · subst d
      have hg (a : ℕ) : G 1 a = 1 := by simp [G]
      simp [hg,chi,valid]
    obtain ⟨q,hq,m,hm⟩ := Nat.exists_prime_and_dvd he
    subst d
    have hq' := odd_dvd hd (dvd_mul_right q m)
    have hm' := odd_dvd hd (dvd_mul_left m q)
    have h₂ : q ≠ 2 := by omega
    have h₁ : q.Coprime a := ha.of_dvd_left (dvd_mul_right ..)
    have h₂' : m.Coprime a := ha.of_dvd_left (dvd_mul_left ..)
    have hlt : m < q*m := by nlinarith [hq.two_le,show 0 < m by omega]
    by_cases h : q ∣ m
    · obtain ⟨l,rfl⟩ := h
      have hl := odd_dvd hm' (dvd_mul_left l q)
      have h₃ := ih l ((Nat.le_mul_of_pos_left _ hq.pos).trans_lt hlt) hl
        (h₂'.of_dvd_left (dvd_mul_left ..))
      have hχ : (chi c q:ℂ)^2 = 1 := by unfold chi; split <;> norm_num
      rw [chi_mul c hq' hm',chi_mul c hq' hl,mul_comm q (q*l),
        G_square hq h₂ (by omega) h₁,
        G_square hq h₂ (by omega) (h₁.mul_right (coprime_c hc hq'))]
      push_cast
      linear_combination (q:ℂ)^2*h₃ - (chi c l:ℂ)*q^2*l*hχ
    · have hqm := hq.coprime_iff_not_dvd.mpr h
      have h₃ := ih m hlt hm' (h₂'.mul_right hqm.symm)
      have h₄ := G_prime hc hq h₂ (h₁.mul_right hqm)
      rw [G_mult hq.pos (by omega) hqm,G_mult hq.pos (by omega) hqm,
        mul_right_comm a c m,mul_right_comm a c q,mul_mul_mul_comm,
        h₄,h₃,chi_mul c hq' hm']
      push_cast
      ring

end
end Local

namespace Local
open Finset Wave DivSum ArithmeticFunction
open scoped ComplexConjugate
noncomputable section

def red (d : ℕ) := {a ∈ range d | d.Coprime a}

theorem mem_red {d a : ℕ} : a ∈ red d ↔ a < d ∧ d.Coprime a := by simp [red]

theorem fiber_gcd {d g : ℕ} (hd : 0 < d) (hg : g ∣ d)
    (f : ℕ → ℕ → ℂ)
    (hf : ∀ k > 0, ∀ d a, f (k*d) (k*a) = f d a) :
    ∑ a ∈ red (d/g), f (d/g) a = ∑ a ∈ range d with d.gcd a = g, f d a := by
  have h₀ := Nat.pos_of_dvd_of_pos hg hd
  have h₁ := Nat.mul_div_cancel' hg
  apply sum_bij (fun a _ => g*a)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_red.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left ha h₀).trans_eq h₁),?_⟩
    rw [← h₁,Nat.gcd_mul_left,he.gcd_eq_one,mul_one]
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left h₀ he
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h : g ∣ a := he ▸ Nat.gcd_dvd_right d a
    refine ⟨a/g,mem_red.mpr ⟨(Nat.div_lt_div_right h₀.ne' h hg).mpr (mem_range.mp ha),?_⟩,
      Nat.mul_div_cancel' h⟩
    rw [← he]
    exact Nat.coprime_div_gcd_div_gcd (by omega)
  · intro a _
    exact (h₁ ▸ hf g h₀ (d/g) a).symm

theorem denom_sum {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k > 0, ∀ d a, f (k*d) (k*a) = f d a) :
    ∑ e ∈ d.divisors, ∑ a ∈ red e, f e a = ∑ a ∈ range d, f d a := by
  have hs := Nat.sum_divisorsAntidiagonal' (n := d) (fun _ e => ∑ a ∈ red e, f e a)
  rw [← hs,Nat.sum_divisorsAntidiagonal (fun _ e => ∑ a ∈ red e, f e a)]
  have h (a : ℕ) (_ : a ∈ range d) : d.gcd a ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hd.ne'⟩
  exact (sum_congr rfl fun _ hg => fiber_gcd hd (Nat.mem_divisors.mp hg).1 f hf).trans
    (sum_fiberwise_of_maps_to h (f d))


def chord (d a x y : ℕ) := psi d (a*x) * conj (psi d (a*y))
def ram (d x y : ℕ) := ∑ a ∈ red d, chord d a x y

theorem chord_cancel {k : ℕ} (hk : 0 < k) (d a x y : ℕ) :
    chord (k*d) (k*a) x y = chord d a x y := by
  simp only [chord,mul_assoc,psi_cancel hk]

theorem chord_sum {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ∑ a ∈ range d, chord d a x y = if x ≡ y [MOD d] then (d:ℂ) else 0 := by
  rw [← ortho hd x y]
  apply sum_congr rfl
  intro a _
  unfold chord psi
  rw [← e_sub]
  push_cast
  ring_nf

theorem ram_all {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ∑ e ∈ d.divisors, ram e x y = if x ≡ y [MOD d] then (d:ℂ) else 0 :=
  (denom_sum hd (fun d a => chord d a x y) (fun _ hk d a => chord_cancel hk d a x y)).trans
    (chord_sum hd x y)

theorem ram_formula {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ram d x y = ∑ e ∈ d.divisors, (moebius (d/e):ℂ) *
      (if x ≡ y [MOD e] then (e:ℂ) else 0) := by
  have he := (sum_eq_iff_sum_mul_moebius_eq (f := fun e => ram e x y)
    (g := fun e => if x ≡ y [MOD e] then (e:ℂ) else 0)).mp
    (fun _ h => ram_all h x y) d hd
  rw [← he,Nat.sum_divisorsAntidiagonal'
    (fun i e => (moebius i:ℂ) * (if x ≡ y [MOD e] then (e:ℂ) else 0))]


def rootsOn (s : Finset ℕ) (n e : ℕ) :=
  {x ∈ s | 8*x^4 ≡ 8*n+1 [MOD e]}

def traceR (s : Finset ℕ) (n d : ℕ) :=
  ∑ x ∈ s, ram d (8*x^4) (8*n+1)

theorem trace_eq (s : Finset ℕ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    traceR s n d = ∑ e ∈ d.divisors,
      (moebius (d/e):ℂ) * ((e:ℂ) * (rootsOn s n e).card) := by
  unfold traceR
  simp_rw [ram_formula hd]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (e:ℂ)]
  rfl

theorem trace_block {s : Finset ℕ} {n d : ℕ} (hd : 0 < d)
    (hs : ∀ x ∈ s, d^2 < res n x) :
    traceR s n d = ∑ e ∈ d.divisors,
      (moebius (d/e):ℂ) * ((e:ℂ) * (block n e s).card) := by
  rw [trace_eq s n hd]
  refine sum_congr rfl fun e he => ?_
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd hd (Nat.mem_divisors.mp he).1) 2
  have hb : block n e s = rootsOn s n e := by
    apply filter_congr
    exact fun x hx => and_iff_right (hl.trans_lt (hs x hx))
  rw [hb]

theorem periodic_sum {d e : ℕ} (hd : 0 < d) (he : e ∣ d)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD e] → f i = f j) :
    ∑ x ∈ range d, f x = (↑(d/e):ℂ)*∑ x ∈ range e, f x := by
  have h₀ := Nat.pos_of_dvd_of_pos he hd
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  have hi (i : ℕ) (hi : i < e) (j : ℕ) (hj : j < k) (l : ℕ) (hl : l < e)
      (m : ℕ) (hm : m < k) (h : i+e*j ≡ l+e*m [MOD e*k]) : i=l ∧ j=m := by
    have hh := h.eq_of_lt_of_lt (digit_lt hi hj) (digit_lt hl hm)
    have h₁ := congrArg (· % e) hh
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hl] at h₁
    rw [h₁] at hh
    exact ⟨h₁,Nat.eq_of_mul_eq_mul_left h₀ (Nat.add_left_cancel hh)⟩
  rw [sum_rect h₀ hk f (fun _ _ h => hf _ _ (h.of_dvd (dvd_mul_right ..)))
    (fun i j => i+e*j) hi, Nat.mul_div_cancel_left _ h₀,mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [show ∀ j, f (i+e*j) = f i from fun j => hf _ _ (digit_mod ..)]
  rw [sum_const,card_range,nsmul_eq_mul]


theorem roots_period {d e : ℕ} (hd : 0 < d) (he : e ∣ d) (n : ℕ) :
    ((rootsOn (range d) n e).card:ℂ) = (↑(d/e):ℂ)*(Sift.blocked n e).card := by
  let f (x : ℕ) : ℂ := if 8*x^4 ≡ 8*n+1 [MOD e] then 1 else 0
  have hf (i j : ℕ) (h : i ≡ j [MOD e]) : f i = f j := by
    have he := (h.pow 4).mul_left 8
    have he' : 8*i^4 ≡ 8*n+1 [MOD e] ↔ 8*j^4 ≡ 8*n+1 [MOD e] :=
      ⟨he.symm.trans,he.trans⟩
    simp only [f,he']
  have h := periodic_sum hd he f hf
  simp only [f,sum_boole] at h
  exact h

def primitive (n d : ℕ) := ∑ e ∈ d.divisors,
  (moebius (d/e):ℤ) * (Sift.blocked n e).card

theorem trace_full {d : ℕ} (hd : 0 < d) (n : ℕ) :
    traceR (range d) n d = (d:ℂ)*primitive n d := by
  rw [trace_eq _ n hd,primitive]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h := (Nat.mem_divisors.mp he).1
  rw [roots_period hd h,← mul_assoc (e:ℂ),← Nat.cast_mul,Nat.mul_div_cancel' h]
  ring

def coeff (c n d : ℕ) (s : Finset ℕ) :=
  ∑ a ∈ red d, (∑ x ∈ s, chord d a (8*x^4) (8*n+1)) * G d a * G d (a*c)

theorem coeff_exact {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (n : ℕ) (s : Finset ℕ) :
    coeff c n d s = (chi c d:ℂ)*d*traceR s n d := by
  unfold coeff traceR ram
  rw [sum_comm (s := s),mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_assoc,G_pair hc hd (mem_red.mp ha).2,mul_comm]

theorem coeff_full {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (n : ℕ) :
    coeff c n d (range d) = (chi c d:ℂ)*d^2*primitive n d := by
  rw [coeff_exact hc hd,trace_full (by omega)]
  ring


theorem primitive_pow {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    primitive n (p^(k+1)) =
      ((Sift.blocked n (p^(k+1))).card:ℤ) - (Sift.blocked n (p^k)).card := by
  unfold primitive
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ,sum_range_succ]
  rw [sum_eq_zero (s := range k) (by
    intro i hi
    have hi := mem_range.mp hi
    rw [Nat.pow_div (by omega) hp.pos,moebius_apply_prime_pow hp (by omega),
      if_neg (by omega),zero_mul])]
  rw [Nat.pow_div (by omega) hp.pos,Nat.pow_div (by omega) hp.pos]
  simp [moebius_apply_prime hp]
  ring

theorem coeff_power {c p : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime) (h₂ : p ≠ 2) (k n : ℕ) :
    coeff c n (p^(k+1)) (range (p^(k+1))) =
      (chi c (p^(k+1)):ℂ)*(p^(k+1):ℕ)^2*
        ((Sift.blocked n (p^(k+1))).card - ((Sift.blocked n (p^k)).card:ℂ)) := by
  have h := hp.eq_two_or_odd.resolve_left h₂
  rw [coeff_full hc (Nat.odd_iff.mp ((Nat.odd_iff.mpr h).pow)),primitive_pow hp]
  push_cast
  rfl

end
end Local

namespace Local
open Finset Wave Sift
noncomputable section

theorem pow_split {p a b : ℤ} (hp : Prime p) (u v : ℕ) (h : p^(u+v+1) ∣ a*b) :
    p^(u+1) ∣ a ∨ p^(v+1) ∣ b := by
  induction u generalizing a with
  | zero =>
    by_cases ha : p ∣ a
    · left; simpa
    · right
      exact hp.pow_dvd_of_dvd_mul_left _ ha (by simpa using h)
  | succ u ih =>
    by_cases ha : p ∣ a
    · obtain ⟨c,rfl⟩ := ha
      have hh : p^(u+v+1) ∣ c*b := by
        rw [Nat.succ_add,pow_succ',mul_assoc] at h
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
      rcases ih hh with hc|hb
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left _ hc)
      · exact Or.inr hb
    · exact Or.inr (hp.pow_dvd_of_dvd_mul_left _ ha
        (dvd_trans (pow_dvd_pow _ (by omega : v+1 ≤ u.succ+v+1)) h))

def close (d x : ℕ) :=
  {y : ℕ | (d:ℤ) ∣ (y:ℤ)-x ∨ (d:ℤ) ∣ (y:ℤ)+x}

theorem square_close {p : ℕ} (hp : p.Prime) (u x y : ℕ)
    (h : (p:ℤ)^(u+u+1) ∣ (y:ℤ)^2-(x:ℤ)^2) :
    y ∈ close (p^(u+1)) x := by
  rw [sq_sub_sq] at h
  simp only [close,Set.mem_ofPred_eq,Nat.cast_pow]
  exact (pow_split (Nat.prime_iff_prime_int.mp hp) u u h).symm

theorem fourth_close {p k n x y : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (u : ℕ) (hu : 4*u+1 ≤ k) (hx : x ∈ blocked n (p^k))
    (hy : y ∈ blocked n (p^k)) (hh : y ∉ close (p^(u+1)) x) :
    (p:ℤ)^(u+u+1) ∣ (y:ℤ)^2+(x:ℤ)^2 := by
  have hc : (p^k).Coprime 8 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr h₂).pow_left k |>.pow_right 3
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have ht := Nat.modEq_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime hc he)
  push_cast at ht
  rw [show (y:ℤ)^4-x^4 = ((y:ℤ)^2+x^2)*(y^2-x^2) by ring] at ht
  have hd := dvd_trans (pow_dvd_pow _ (show (u+u)+(u+u)+1 ≤ k by omega)) ht
  exact (pow_split (Nat.prime_iff_prime_int.mp hp) _ _ hd).resolve_right
    (fun h => hh (square_close hp _ _ _ h))


theorem class_size {s : Finset ℕ} {d m : ℕ} (hd : 0 < d)
    (hb : ∀ x ∈ s, x < d*m) (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD d]) :
    s.card ≤ m := by
  conv_rhs => rw [← card_range m]
  apply card_le_card_of_injOn (fun x => x/d)
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hb x hx))
  · intro x hx y hy e
    have hh := hc x hx y hy
    change x%d = y%d at hh
    change x/d = y/d at e
    exact (Nat.mod_add_div x d).symm.trans (by rw [hh,e,Nat.mod_add_div])

open Classical in
theorem close_size {s : Finset ℕ} {d m : ℕ} (hd : 0 < d)
    (hb : ∀ x ∈ s, x < d*m) (x : ℕ) :
    #{y ∈ s | y ∈ close d x} ≤ 2*m := by
  let T : Finset ℕ := s.filter (fun y : ℕ => (d:ℤ) ∣ (y:ℤ)-x)
  let U : Finset ℕ := s.filter (fun y : ℕ => (d:ℤ) ∣ (y:ℤ)+x)
  have ht := class_size (s := T) hd (fun _ h => hb _ (mem_filter.mp h).1)
    (fun _ h _ h' => Nat.modEq_iff_dvd.mpr (by
      simpa using dvd_sub (mem_filter.mp h').2 (mem_filter.mp h).2))
  have hu := class_size (s := U) hd (fun _ h => hb _ (mem_filter.mp h).1)
    (fun _ h _ h' => Nat.modEq_iff_dvd.mpr (by
      simpa using dvd_sub (mem_filter.mp h').2 (mem_filter.mp h).2))
  rw [show {y ∈ s | y ∈ close d x} = T ∪ U by
    ext y; rw [mem_filter,mem_union]; simp [T,U,close,and_or_left]]
  exact (card_union_le ..).trans (by omega)

theorem root_bound {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n u : ℕ) (hu : 4*u+1 ≤ k) :
    (blocked n (p^k)).card ≤ 4*p^(k-(u+1)) := by
  classical
  let s := blocked n (p^k)
  let d := p^(u+1)
  have hd : 0 < d := pow_pos hp.pos _
  have hb (y : ℕ) (hy : y ∈ s) : y < d*p^(k-(u+1)) := by
    rw [show d = p^(u+1) by rfl,← pow_add,Nat.add_sub_of_le (by omega)]
    exact mem_range.mp (mem_filter.mp hy).1
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [show blocked n (p^k) = ∅ from he,card_empty]; omega
  have ht := close_size hd hb x
  have hh := card_filter_add_card_filter_not (s := s) (fun y => y ∈ close d x)
  change s.card ≤ _
  rcases ({y ∈ s | y ∉ close d x}).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty] at hh; omega
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have h₀ := fourth_close hp h₂ u hu hx hz he
  have hs : {y ∈ s | y ∉ close d x} ⊆ {y ∈ s | y ∈ close d z} := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy,square_close hp u z y ?_⟩
    simpa using dvd_sub (fourth_close hp h₂ u hu hx hy h) h₀
  have := (card_le_card hs).trans (close_size hd hb z)
  omega


theorem simple_root {p d x n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hd : p ∣ d) (hx : x ∈ blocked n d) :
    ∃! j : ℕ, j < p ∧ 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (mem_filter.mp hx).2
  have hd' : 0 < (d:ℤ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
  have hx' : (x:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hv ((he.dvd_iff hd).mp (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _))
  have ht : (32:ZMod p)*x^3 ≠ 0 := by
    rw [show (32:ZMod p) = 2^5 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ (nonzero_two hp h₂)) (pow_ne_zero _ hx')
  obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp he
  push_cast at hb
  have h (j : ℕ) : 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] ↔
      (j:ZMod p) = b/(32*x^3:ZMod p) := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [show 8*(n:ℤ)+1-8*(x+d*j)^4 =
      d*(b-32*x^3*j-d*(48*x^2*j^2+32*d*x*j^3+8*d^2*j^4)) by linear_combination hb,
      mul_dvd_mul_iff_left hd'.ne',← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_mul,sub_zero,sub_eq_zero,
      eq_div_iff ht,mul_comm (j:ZMod p),eq_comm]
  let a := (b:ZMod p)/(32*x^3)
  refine ⟨a.val,⟨ZMod.val_lt _,(h _).mpr (ZMod.natCast_zmod_val _)⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  rw [show a = (j:ZMod p) from ((h j).mp hj').symm,ZMod.val_natCast,Nat.mod_eq_of_lt hj]


theorem unique_lift {p d n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hd : p ∣ d) (hd' : 0 < d) :
    (blocked n (d*p)).card = (blocked n d).card := by
  have hm (x : ℕ) (hx : x ∈ blocked n (d*p)) : x%d ∈ blocked n d := by
    have he := (mem_filter.mp hx).2.of_dvd (dvd_mul_right d p)
    have hh : x%d ≡ x [MOD d] := Nat.mod_mod _ _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd'),((hh.pow 4).mul_left 8).trans he⟩
  have hl (x : ℕ) (hx : x ∈ blocked n (d*p)) :
      x/d < p ∧ 8*(x%d+d*(x/d))^4 ≡ 8*n+1 [MOD d*p] := by
    rw [Nat.mod_add_div,Nat.div_lt_iff_lt_mul hd',mul_comm p]
    exact (mem_filter.mp hx).imp_left mem_range.mp
  apply card_bij (fun x _ => x%d) hm
  · intro x hx y hy h
    have he := hl x hx
    rw [h] at he
    have hi := (simple_root hp h₂ hv hd (hm y hy)).unique he (hl y hy)
    calc x = x%d+d*(x/d) := (Nat.mod_add_div ..).symm
         _ = y := by rw [h,hi,Nat.mod_add_div]
  · intro y hy
    obtain ⟨j,⟨hj,he⟩,_⟩ := simple_root hp h₂ hv hd hy
    have hl := mem_range.mp (mem_filter.mp hy).1
    exact ⟨y+d*j,mem_filter.mpr ⟨mem_range.mpr (digit_lt hl hj),he⟩,
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]⟩

end
end Local

namespace Local
open Finset Wave Sift DivSum ArithmeticFunction
noncomputable section

theorem blocked_mul {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) (n : ℕ) :
    (blocked n (r*s)).card = (blocked n r).card * (blocked n s).card := by
  rw [← card_product]
  apply card_bij (fun x _ => (x%r,x%s))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (mem_filter.mp hx).2
    have ht (d : ℕ) : x%d ≡ x [MOD d] := Nat.mod_mod _ _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr),
      (((ht _).pow 4).mul_left 8).trans h₁⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),
      (((ht _).pow 4).mul_left 8).trans h₂⟩⟩
  · intro x hx y hy h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := y) hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc x y).property
    refine ⟨(Nat.chineseRemainder hc x y).val, mem_filter.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc x y hr.ne' hs.ne'),
       (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨((h₁.pow 4).mul_left _).trans hx',
         ((h₂.pow 4).mul_left _).trans hy'⟩⟩,Prod.ext ?_ ?_⟩
    · exact Eq.trans h₁ (Nat.mod_eq_of_lt (mem_range.mp hx))
    · exact Eq.trans h₂ (Nat.mod_eq_of_lt (mem_range.mp hy))

theorem divisor_product {r s : ℕ} (hc : r.Coprime s) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ (r*s).divisors, f d =
    ∑ x ∈ r.divisors, ∑ y ∈ s.divisors, f (x*y) := by
  rw [hc.divisors_mul,sum_map]
  exact (sum_attach _ (fun v : ℕ × ℕ => f (v.1*v.2))).trans (sum_product ..)

theorem primitive_mul {r s : ℕ} (hc : r.Coprime s) (n : ℕ) :
    primitive n (r*s) = primitive n r * primitive n s := by
  unfold primitive
  rw [divisor_product hc,sum_mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  obtain ⟨hx,hr⟩ := Nat.mem_divisors.mp hx
  obtain ⟨hy,hs⟩ := Nat.mem_divisors.mp hy
  have hx' := Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hr)
  have hy' := Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hs)
  rw [← Nat.div_mul_div_comm hx hy, isMultiplicative_moebius.map_mul_of_coprime
    (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hx) (Nat.div_dvd_of_dvd hy) hc),
    blocked_mul hx' hy' (Nat.Coprime.of_dvd hx hy hc)]
  push_cast
  ring


def b (n d : ℕ) : ℚ :=
  if d%2 = 1 then (chi 2 d:ℚ) * primitive n d / d else 0

@[simp] theorem blocked_one (n : ℕ) : (blocked n 1).card = 1 := by
  have h (x : ℕ) : x%1 = 0 := by omega
  simp [blocked,Nat.ModEq,h]

@[simp] theorem b_one (n : ℕ) : b n 1 = 1 := by
  simp [b,chi,valid,primitive]

theorem b_mul {r s : ℕ} (h : r.Coprime s) (n : ℕ) : b n (r*s) = b n r * b n s := by
  by_cases ho : r*s%2 = 1
  · have hr := odd_dvd ho (dvd_mul_right ..)
    have hs := odd_dvd ho (dvd_mul_left ..)
    simp only [b,if_pos ho,if_pos hr,if_pos hs,primitive_mul h,chi_mul 2 hr hs]
    push_cast
    rw [div_mul_div_comm]
    ring
  · have ht : r%2 ≠ 1 ∨ s%2 ≠ 1 := by
      rw [Nat.mul_mod] at ho
      by_contra! he
      simp [he] at ho
    rcases ht with ht|ht <;> simp [b,ho,ht]

theorem b_vanish {p n k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hk : 0 < k) : b n (p^(k+1)) = 0 := by
  have h := unique_lift hp h₂ hv (dvd_pow_self p hk.ne') (pow_pos hp.pos k)
  unfold b
  rw [primitive_pow hp,pow_succ,h]
  simp


theorem prev_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n : ℕ) (hu : 4*u ≤ k) : (blocked n (p^k)).card ≤ 4*p^(k-u) := by
  cases u with
  | zero =>
    have h : (blocked n (p^k)).card ≤ p^k := (card_filter_le ..).trans_eq (card_range _)
    rw [Nat.sub_zero]
    omega
  | succ u => exact root_bound hp h₂ n u (by omega)

theorem b_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n : ℕ) (hu : 4*u ≤ k) : |b n (p^(k+1))| ≤ 8/(p:ℚ)^(u+1) := by
  have h₁ := root_bound (k := k+1) hp h₂ n u (by omega)
  have h₂' := prev_bound hp h₂ n hu
  rw [Nat.add_sub_add_right] at h₁
  have hi : |primitive n (p^(k+1))| ≤ ((8*p^(k-u):ℕ):ℤ) := by
    rw [primitive_pow hp,abs_le]
    omega
  unfold b
  split
  · have hc : |(chi 2 (p^(k+1)):ℚ)| = 1 := by unfold chi; split <;> norm_num
    rw [abs_div,abs_mul,hc,one_mul,show |(↑(p^(k+1)):ℚ)| = ↑(p^(k+1):ℕ) from abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_pow]
    have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : |(primitive n (p^(k+1)):ℚ)| ≤ 8*(p:ℚ)^(k-u) := by exact_mod_cast hi
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [mul_assoc,← pow_add,show k-u+(u+1) = k+1 by omega]
  · positivity

theorem weighted_b {p u t : ℕ} (h : 32 ≤ p) (g : ℕ → ℚ)
    (hg : ∀ {k u : ℕ}, 4*u ≤ k → |g (p^(k+1))| ≤ 8/(p:ℚ)^(u+1)) (ht : t < 4) :
    (2:ℚ)^(4*u+t+1) * |g (p^(4*u+t+1))| ≤ (1/2:ℚ)^u * (128/p) := by
  have h₁ := hg (k := 4*u+t) (u:=u) (Nat.le_add_right (4*u) t)
  have h₂ : (2:ℚ)^(4*u+t+1) ≤ 16^u * 16 := by
    rw [show (16:ℚ) = 2^4 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : (32:ℚ) ≤ p := by exact_mod_cast h
  have h₄ : 16/(p:ℚ) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  apply le_trans (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h₄ u) (by positivity : (0:ℚ) ≤ 128/p))
  rw [div_pow,pow_succ]
  exact le_of_eq (by ring)


theorem weighted_sum {p : ℕ} (h : 32 ≤ p) (g : ℕ → ℚ)
    (hg : ∀ {k u : ℕ}, 4*u ≤ k → |g (p^(k+1))| ≤ 8/(p:ℚ)^(u+1)) (T : ℕ) :
    ∑ k ∈ range T, (2:ℚ)^(k+1) * |g (p^(k+1))| ≤ 1024/p := by
  let f (k : ℕ) := (2:ℚ)^(k+1) * |g (p^(k+1))|
  have ht (u : ℕ) : ∑ k ∈ range (4*u), f k + (1/2:ℚ)^u*(1024/p) ≤ 1024/p := by
    induction u with
    | zero => simp
    | succ u ih =>
      have he : ∑ t ∈ range 4, f (4*u+t) ≤ ∑ _t ∈ range 4, (1/2:ℚ)^u*(128/p) :=
        sum_le_sum fun _ ht => weighted_b h g hg (mem_range.mp ht)
      rw [mul_add,mul_one,sum_range_add,pow_succ]
      rw [sum_const,nsmul_eq_mul,card_range] at he
      push_cast at he
      simp only [div_eq_mul_inv] at he ih ⊢
      linarith
  have hs : ∑ k ∈ range T, f k ≤ ∑ k ∈ range (4*T), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => by unfold f; positivity)
  exact hs.trans ((le_add_of_nonneg_right (by positivity)).trans (ht T))


def ratio (n p k : ℕ) : ℚ := (blocked n (p^k)).card / ((p:ℚ)^k)
def factor (n p k : ℕ) := ∑ i ∈ range (k+1), b n (p^i)

theorem ratio_anti {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    ratio n p (k+1) ≤ ratio n p k := by
  have h₁ : (blocked n (p^(k+1))).card ≤ (blocked n (p^k)).card*p := by
    suffices h : (blocked n (p^(k+1))).card ≤ (blocked n (p^k) ×ˢ range p).card by
      simpa using h
    let d := p^k
    have hd : 0 < d := pow_pos hp.pos k
    apply card_le_card_of_injOn (fun x => (x%d,x/d))
    · intro x hx
      rw [pow_succ] at hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hm : x%d ≡ x [MOD d] := Nat.mod_mod ..
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
        ((hm.pow 4).mul_left 8).trans (he.of_dvd (dvd_mul_right ..))⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact mem_range.mp hx))⟩
    · intro x _ y _ he
      obtain ⟨h,h'⟩ := Prod.mk.inj he
      exact (Nat.mod_add_div x d).symm.trans (by rw [h,h',Nat.mod_add_div])
  have h₀ : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ (p:ℚ)]
  have h₂ : ((blocked n (p^(k+1))).card:ℚ) ≤ (blocked n (p^k)).card*(p:ℚ) :=
    by exact_mod_cast h₁
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq (by ring))

theorem b_succ {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n k : ℕ) :
    b n (p^(k+1)) = (chi 2 p:ℚ)^(k+1) * (ratio n p (k+1) - ratio n p k/p) := by
  have ho (i : ℕ) : p^i%2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow)
  have hm (i : ℕ) : chi 2 (p^i) = (chi 2 p)^i := by
    induction i with
    | zero => simp [chi,valid]
    | succ i ih =>
      rw [pow_succ,chi_mul 2 (ho i) (hp.eq_two_or_odd.resolve_left h₂),ih,pow_succ]
  rw [b,if_pos (ho _),hm,primitive_pow hp,ratio,ratio]
  push_cast
  rw [div_div, pow_succ (p:ℚ)]
  ring


@[simp] theorem ratio_zero (n p : ℕ) : ratio n p 0 = 1 := by simp [ratio]
@[simp] theorem factor_zero (n p : ℕ) : factor n p 0 = 1 := by simp [factor]
theorem factor_succ (n p k : ℕ) :
    factor n p (k+1) = factor n p k + b n (p^(k+1)) := sum_range_succ .. 

theorem split_factor {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : valid 2 p) (n k : ℕ) :
    1-1/(p:ℚ)+ratio n p (k+1) ≤ factor n p (k+1) := by
  have he : (chi 2 p:ℚ) = 1 := by simp [chi,hv]
  have hp' : 1 ≤ (p:ℚ) := by exact_mod_cast hp.pos
  induction k with
  | zero =>
    rw [factor_succ,factor_zero,b_succ hp h₂,he,ratio_zero,one_pow,one_mul]
    linarith
  | succ k ih =>
    rw [factor_succ,b_succ hp h₂,he,one_pow,one_mul]
    have h := div_le_self (show 0 ≤ ratio n p (k+1) by unfold ratio; positivity) hp'
    linarith

theorem inert_factor {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬valid 2 p) (n k : ℕ) :
    let A := (1+1/(p:ℚ))*(1-ratio n p 1)
    ((-1:ℚ)^(k+1) = 1 ∧ A + ratio n p (k+1) ≤ factor n p (k+1)) ∨
    ((-1:ℚ)^(k+1) = -1 ∧ A + ratio n p (k+1)/p ≤ factor n p (k+1)) := by
  have he : (chi 2 p:ℚ) = -1 := by simp [chi,hv]
  dsimp only
  induction k with
  | zero =>
    right
    rw [factor_succ,factor_zero,b_succ hp h₂,he,ratio_zero]
    refine ⟨by norm_num,le_of_eq ?_⟩
    ring
  | succ k ih =>
    rw [factor_succ,b_succ hp h₂,he,pow_succ (-1:ℚ) (k+1)]
    rcases ih with ⟨h,ih⟩|⟨h,ih⟩
    · right
      rw [h,one_mul]
      refine ⟨rfl,?_⟩
      have hm := ratio_anti hp n (k+1)
      linarith [div_le_div_of_nonneg_right hm (Nat.cast_nonneg (α := ℚ) p)]
    · left
      rw [h,neg_mul_neg,one_mul]
      exact ⟨rfl,by linarith⟩


theorem factor_lower {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    1/5 ≤ factor n p k ∧ 1-4/(p:ℚ) ≤ factor n p k := by
  cases k with
  | zero =>
    rw [factor_zero]
    exact ⟨by norm_num,sub_le_self _ (by positivity)⟩
  | succ k =>
    by_cases h₂ : p = 2
    · subst p
      have h (i : ℕ) : factor n 2 i = 1 := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [factor_succ,ih]
          have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
          simp [b,he]
      rw [h]
      norm_num
    have h₂' : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hpos : (0:ℚ) < p := by linarith
    by_cases hv : valid 2 p
    · have hs := split_factor hp h₂ hv n k
      have h₁ : 1/(p:ℚ) ≤ 1/2 := by rw [div_le_iff₀ hpos]; linarith
      have h₂ := div_le_div_of_nonneg_right (by norm_num : (1:ℚ) ≤ 4) hpos.le
      have hr : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
      constructor <;> linarith
    have h₅ : 5 ≤ p := by
      simp [valid] at hv
      have := hp.eq_two_or_odd.resolve_left h₂
      omega
    have hr : ratio n p 1 ≤ 4/(p:ℚ) := by
      have hc := root_bound (k := 1) hp h₂ n 0 (by decide)
      rw [show 1-(0+1) = 0 by decide,pow_zero,mul_one] at hc
      rw [ratio,pow_one (p:ℚ)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hpos.le
    have hc : 4/(p:ℚ) ≤ 4/5 := by
      rw [div_le_iff₀ hpos]
      linarith [show (5:ℚ) ≤ p by exact_mod_cast h₅]
    have ht := le_mul_of_one_le_left (show 0 ≤ 1 - ratio n p 1 by linarith)
      (show (1:ℚ) ≤ 1+1/p by exact le_add_of_nonneg_right (by positivity))
    have hz : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
    have hz' := div_nonneg hz hpos.le
    rcases inert_factor hp h₂ hv n k with ⟨_,h⟩|⟨_,h⟩ <;> constructor <;> linarith

end
end Local

namespace Local
open Finset Sift ArithmeticFunction
noncomputable section


open Wave

def partialSum (f : ℕ → ℚ) (p k : ℕ) := ∑ i ∈ range (k+1), f (p^i)

structure Weight where
  val : ℕ → ℚ
  unit : val 1 = 1
  mul : ∀ {r s : ℕ}, r.Coprime s → val (r*s) = val r * val s
  lower : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
    1/5 ≤ partialSum val p k ∧ 1-4/(p:ℚ) ≤ partialSum val p k
  minor : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ partialSum val p k
  major : ∀ {p : ℕ}, p.Prime → 32 ≤ p → ∀ T : ℕ,
    ∑ k ∈ range T, (2:ℚ)^(k+1) * |val (p^(k+1))| ≤ 1024/p

def pack (S : Finset ℕ) (K : ℕ → ℕ) := ∏ p ∈ S, p^(K p)
def mass (n : Weight) (S : Finset ℕ) (K : ℕ → ℕ) := ∏ p ∈ S, partialSum n.val p (K p)
def heavy (n : Weight) (d : ℕ) := (2:ℚ)^(cardFactors d) * |n.val d|

theorem heavy_nonneg (n : Weight) (d : ℕ) : 0 ≤ heavy n d := by unfold heavy; positivity

theorem pack_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) :
    0 < pack S K := prod_pos fun p h => pow_pos (hs p h).pos _

theorem pack_coprime {S T : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (hh : Disjoint S T) (K : ℕ → ℕ) : (pack S K).Coprime (pack T K) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs p hp) (ht q hq)).mpr
    (by rintro rfl; exact disjoint_left.mp hh hp hq))

theorem pack_bound {S : Finset ℕ} {B d : ℕ} {K : ℕ → ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ B) (hd : d ∈ (pack S K).divisors) :
    d ≤ B^(cardFactors d) := by
  obtain ⟨hd,he⟩ := Nat.mem_divisors.mp hd
  have ht := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero he)
  have hb (p : ℕ) (hp : p ∈ d.primeFactorsList) : p ≤ B := by
    obtain ⟨hp,hp'⟩ := (Nat.mem_primeFactorsList ht.ne').mp hp
    by_contra! hl
    have hc : p.Coprime (pack S K) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (hs q hq).1).mpr
        (ne_of_gt ((hs q hq).2.trans_lt hl))).pow_right _
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans hp' hd)
  have h := List.prod_le_pow_card d.primeFactorsList B hb
  rwa [Nat.prod_primeFactorsList ht.ne'] at h

theorem divisors_mass {f : ℕ → ℚ} (h₁ : f 1 = 1)
    (hf : ∀ x y, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x * f y)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) :
    ∑ d ∈ (pack S K).divisors, f d =
      ∏ p ∈ S, ∑ i ∈ range (K p+1), f (p^i) := by
  induction S using Finset.induction_on with
  | empty => simp [pack,h₁]
  | @insert p S hp ih =>
    have ht := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
    have hpr := hs p (mem_insert_self ..)
    have he : (p^(K p)).Coprime (pack S K) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpr (ht q hq)).mpr
        (by rintro rfl; contradiction))
    have hh : pack (insert p S) K = p^(K p) * pack S K := prod_insert hp
    rw [hh,divisor_product he,prod_insert hp,← ih ht,← Nat.sum_divisors_prime_pow hpr,sum_mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    obtain ⟨hx,hx'⟩ := Nat.mem_divisors.mp hx
    obtain ⟨hy,hy'⟩ := Nat.mem_divisors.mp hy
    exact hf _ _ (Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hx'))
      (Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hy')) (Nat.Coprime.of_dvd hx hy he)


theorem sum_b {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, n.val d = mass n S K :=
  divisors_mass (n.unit) (fun _ _ _ _ hc => n.mul hc) hs K

theorem mass_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    0 < mass n S K :=
  prod_pos fun p hp => lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/5) (n.lower (hs p hp) _).1

theorem sum_heavy {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, heavy n d =
    ∏ p ∈ S, ∑ i ∈ range (K p+1), heavy n (p^i) := by
  apply divisors_mass _ _ hs
  · simp [heavy,cardFactors_apply,n.unit]
  · intro x y hx hy hc
    rw [heavy,heavy,heavy,n.mul hc,cardFactors_mul hx.ne' hy.ne',abs_mul,pow_add]
    ring

theorem heavy_prime {p : ℕ} (hp : p.Prime) (hb : 32 ≤ p) (n : Weight) (k : ℕ) :
    ∑ i ∈ range (k+1), heavy n (p^i) ≤ (1+2048/(p:ℚ))*partialSum n.val p k := by
  rw [sum_range_succ']
  have he : heavy n (p^0) = 1 := by simp [heavy,cardFactors_apply,n.unit]
  rw [he]
  simp_rw [heavy,cardFactors_apply_prime_pow hp]
  have h₁ := n.major hp hb k
  have h₂ := (n.lower hp k).2
  have hp' : (32:ℚ) ≤ p := by exact_mod_cast hb
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ) ≤ 1+2048/p))
  apply le_trans (add_le_add_left h₁ 1)
  field_simp
  linarith

theorem band_cost {B : ℕ} {S : Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) :
    ∏ p ∈ S, (1+2048/(p:ℚ)) ≤ 2^12999 := by
  let N := B^2
  let x : ℚ := 1+1/N
  have hn : 0 < N := by unfold N; positivity
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have h (p : ℕ) (hp : p ∈ S) : 1+2048/(p:ℚ) ≤ x^(20*(B^2/p+1)*103) := by
    have hp' := (hs p hp).1.pos
    have he := weight_single hn hp' (k := 4) (by decide)
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) he 103)
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < (5:ℚ)*4/p by positivity]) _)
    push_cast
    field_simp; norm_num
  apply le_trans (prod_le_prod (fun _ _ => by positivity) h)
  rw [prod_pow_eq_pow_sum,← sum_mul]
  apply le_trans (pow_le_pow_right₀ hx (Nat.mul_le_mul_right _ (band_sum hb hs)))
  rw [mul_comm 60, mul_assoc, pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) (exp_le_four hn) (60*103))
  rw [show (4:ℚ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by decide)


set_option exponentiation.threshold 70000
theorem heavy_cost {B : ℕ} {S : Finset ℕ} (hb : 32 ≤ B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) (K : ℕ → ℕ) (n : Weight) :
    ∑ d ∈ (pack S K).divisors, heavy n d ≤ 2^13000 * mass n S K := by
  have hv (p : ℕ) (hp : p ∈ S) := (hs p hp).1
  rw [sum_heavy hv]
  have ha := prod_le_prod (fun p (_ : p ∈ S) => sum_nonneg fun i (_ : i ∈ range (K p+1)) =>
    heavy_nonneg n (p^i)) (fun p hp => heavy_prime (hv p hp) (hb.trans (hs p hp).2.1.le) n (K p))
  rw [prod_mul_distrib] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right ((band_cost (by omega) hs).trans
    (pow_le_pow_right₀ (by norm_num) (by decide : 12999 ≤ 13000))) (mass_pos hv K n).le)

def combine (r t : ℕ) (T : ℕ → Finset ℕ) :=
  ((r.divisors ×ˢ t.divisors).filter (fun z => z.2 ∈ T z.1)).image
    (fun z => z.1*z.2)

theorem mem_combine {r t d : ℕ} {T : ℕ → Finset ℕ} :
    d ∈ combine r t T ↔ ∃ x ∈ r.divisors, ∃ y ∈ t.divisors, y ∈ T x ∧ x*y = d := by
  simp only [combine,mem_image,mem_filter,mem_product,Prod.exists]
  grind

theorem combine_b {r t : ℕ} (hc : r.Coprime t) {T : ℕ → Finset ℕ}
    (ht : ∀ x ∈ r.divisors, T x ⊆ t.divisors) (n : Weight) :
    ∑ d ∈ combine r t T, n.val d =
      ∑ x ∈ r.divisors, n.val x * ∑ y ∈ T x, n.val y := by
  unfold combine
  rw [sum_image (hc.mul_injOn_divisors.mono (coe_subset.mpr (filter_subset ..))),
    sum_filter,sum_product]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ht x hx),mul_sum]
  refine sum_congr rfl fun y hy => ?_
  exact n.mul (Nat.Coprime.of_dvd (Nat.mem_divisors.mp hx).1
    (Nat.mem_divisors.mp (ht x hx hy)).1 hc)


theorem combine_error {B : ℕ} {U V : Finset ℕ} {K : ℕ → ℕ}
    (hb : 32 ≤ B) (hu : ∀ p ∈ U, p.Prime ∧ B < p ∧ p ≤ B^2)
    (hv : ∀ p ∈ V, p.Prime) (hc : (pack U K).Coprime (pack V K))
    {T : ℕ → Finset ℕ} (ht : ∀ x ∈ (pack U K).divisors, T x ⊆ (pack V K).divisors)
    (n : Weight) (s : ℕ)
    (he : ∀ x ∈ (pack U K).divisors,
      2^(13000+s)*|(∑ y ∈ T x, n.val y) - mass n V K| ≤ 2^(cardFactors x)*mass n V K) :
    2^s * |(∑ d ∈ combine (pack U K) (pack V K) T, n.val d) - mass n U K*mass n V K| ≤
      mass n U K*mass n V K := by
  have hU := fun p (hp : p ∈ U) => (hu p hp).1
  have hV := (mass_pos hv K n).le
  rw [combine_b hc ht,← sum_b hU,sum_mul,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^13000)
  rw [← mul_assoc,← pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right (heavy_cost hb hu K n) hV
  rw [← sum_mul,sum_b hU,mul_sum,← mul_assoc]
  apply le_trans _ h₁
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [abs_mul,heavy]
  rw [mul_left_comm,mul_comm _ |n.val x|,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he x hx) (abs_nonneg _)

def Fits (S : Finset ℕ) (K : ℕ → ℕ) (A Z L s : ℕ) (t : Finset ℕ) :=
  t ⊆ (pack S K).divisors ∧
  (∀ d ∈ (pack S K).divisors, d ≤ A → d ∈ t) ∧
  (∀ d ∈ t, d ≤ max 1 A * Z^256 * L^(65000+3*s)) ∧
  ∀ n : Weight, 2^s * |(∑ d ∈ t, n.val d) - mass n S K| ≤ mass n S K


theorem fits_size {x y A Z B s : ℕ} (hb : 1 ≤ B) (hx : x ≤ A ∨ x ≤ (B^2)^(13000+s))
    (hy : y ≤ max 1 (A/x) * Z^256 * B^(65000+3*(13000+s))) :
    x*y ≤ max 1 A * Z^256 * (B^2)^(65000+3*s) := by
  have he : x * max 1 (A/x) ≤ max 1 A * (B^2)^(13000+s) := by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le x),mul_one]
    have hh : A ≤ max 1 A * (B^2)^(13000+s) := (le_max_right _ _).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    exact max_le (hx.elim (fun h => h.trans hh)
      (fun h => h.trans (Nat.le_mul_of_pos_left _ (by positivity))))
      ((Nat.mul_div_le A x).trans hh)
  apply le_trans (Nat.mul_le_mul_left x hy)
  rw [← mul_assoc,← mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
  rw [mul_right_comm (max 1 A),mul_assoc, ← pow_mul, ← pow_mul,← pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hb (by omega)

theorem fits_base {Z L : ℕ} {S : Finset ℕ} {K : ℕ → ℕ} (hz : 1 ≤ Z) (hl : 1 ≤ L)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ L ∧ p^(K p) ≤ Z) (hb : L ≤ 256) (A s : ℕ) :
    Fits S K A Z L s (pack S K).divisors := by
  have hp := fun p (h : p ∈ S) => (hs p h).1
  refine ⟨Subset.rfl,fun _ h _ => h,?_,?_⟩
  · intro d hd
    have hc : S.card ≤ 256 := by
      apply le_trans (card_le_card (show S ⊆ Icc 1 256 from
        fun p h => mem_Icc.mpr ⟨(hp p h).pos,(hs p h).2.1.trans hb⟩))
      simp
    have hm : pack S K ≤ ∏ _p ∈ S, Z :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.2)
    rw [prod_const] at hm
    exact (Nat.le_of_dvd (pack_pos hp K) (Nat.mem_divisors.mp hd).1).trans
      ((hm.trans (Nat.pow_le_pow_right hz hc)).trans
       ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · intro n
    rw [sum_b hp,sub_self,abs_zero,mul_zero]
    exact (mass_pos hp K n).le


open scoped Pointwise in
theorem fits_step {Z B : ℕ} {U V : Finset ℕ} {K : ℕ → ℕ}
    (hb : 32 ≤ B) (hu : ∀ p ∈ U, p.Prime ∧ B < p ∧ p ≤ B^2)
    (hv : ∀ p ∈ V, p.Prime) (hc : Disjoint U V)
    (A s : ℕ) {F : ℕ → Finset ℕ} (hf : ∀ x, Fits V K (A/x) Z B (13000+s) (F x)) :
    ∃ t, Fits (U ∪ V) K A Z (B^2) s t := by
  let T (x : ℕ) := if x ≤ A ∨ x ≤ (B^2)^(13000+s) then F x else ∅
  have hp := fun p (h : p ∈ U) => (hu p h).1
  have ht (x : ℕ) (_ : x ∈ (pack U K).divisors) : T x ⊆ (pack V K).divisors := by
    unfold T
    split
    · exact (hf x).1
    · exact empty_subset _
  have hprod : pack (U ∪ V) K = pack U K * pack V K := prod_union hc
  refine ⟨combine (pack U K) (pack V K) T,?_,?_,?_,?_⟩
  · intro d hd
    rw [hprod,Nat.divisors_mul]
    obtain ⟨x,hx,y,hy,_,he⟩ := mem_combine.mp hd
    exact mem_mul.mpr ⟨x,hx,y,hy,he⟩
  · intro d hd h
    rw [hprod,Nat.divisors_mul] at hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hd
    have hx' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 (pack_pos hp K)
    have hy' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (pack_pos hv K)
    refine mem_combine.mpr ⟨x,hx,y,hy,?_,rfl⟩
    unfold T
    rw [if_pos (.inl ((Nat.le_mul_of_pos_right _ hy').trans h))]
    exact (hf x).2.1 y hy ((Nat.le_div_iff_mul_le hx').mpr (by rwa [mul_comm]))
  · intro d hd
    obtain ⟨x,hx,y,hy,he,rfl⟩ := mem_combine.mp hd
    unfold T at he
    split at he
    · rename_i h
      exact fits_size (by omega) h ((hf x).2.2.1 _ he)
    · simp at he
  · intro n
    rw [show mass n (U ∪ V) K = mass n U K * mass n V K from prod_union hc]
    apply combine_error hb hu hv (pack_coprime hp hv hc K) ht
    intro x hx
    unfold T
    split
    · exact ((hf x).2.2.2 n).trans
        (le_mul_of_one_le_left (mass_pos hv K n).le (one_le_pow₀ (by norm_num)))
    · rename_i h
      have hl : 13000+s ≤ cardFactors x := by
        by_contra! hlt
        exact h (.inr ((pack_bound (fun p hp => ⟨(hu p hp).1,(hu p hp).2.2⟩) hx).trans
          (Nat.pow_le_pow_right (by positivity) hlt.le)))
      rw [sum_empty,zero_sub,abs_neg,abs_of_pos (mass_pos hv K n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (mass_pos hv K n).le


theorem fits_exists {Z : ℕ} (hz : 1 ≤ Z) (j : ℕ) {S : Finset ℕ} {K : ℕ → ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z) (A s : ℕ) :
    ∃ t, Fits S K A Z (cutoff j) s t := by
  induction j generalizing S A s with
  | zero => exact ⟨_,fits_base hz (cutoff_le 0).le hs (by decide) A s⟩
  | succ j ih =>
    by_cases hb : 32 ≤ cutoff j
    · rw [cutoff_succ] at hs ⊢
      let V := {p ∈ S | p ≤ cutoff j}
      have ht : V ⊆ S := filter_subset ..
      have hv (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
        ⟨(hs p (ht hp)).1,(mem_filter.mp hp).2,(hs p (ht hp)).2.2⟩
      have hu (p : ℕ) (hp : p ∈ S \ V) : p.Prime ∧ cutoff j < p ∧ p ≤ cutoff j^2 := by
        obtain ⟨hp,he⟩ := mem_sdiff.mp hp
        exact ⟨(hs p hp).1,lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hp,h⟩)),(hs p hp).2.1⟩
      choose F hf using fun x => ih hv (A/x) (13000+s)
      have he := fits_step hb hu (fun p h => (hv p h).1) sdiff_disjoint A s hf
      rwa [sdiff_union_of_subset ht] at he
    · have hl : cutoff (j+1) ≤ 256 := by
        rw [cutoff_succ]
        have h : 2^j < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2^(2^j) < 2^5 from lt_of_not_ge hb)
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 2^j ≤ 4 by omega)) 2
      exact ⟨_,fits_base hz (cutoff_le _).le hs hl A s⟩

open Wave

def allP (Z : ℕ) := {p ∈ Icc 1 Z | p.Prime}

theorem mem_allP {p Z : ℕ} : p ∈ allP Z ↔ p.Prime ∧ p ≤ Z :=
  ⟨fun h => ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩,
    fun ⟨hp,h⟩ => mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h⟩,hp⟩⟩

theorem pack_full {d Z : ℕ} (hd : 0 < d) (hz : d ≤ Z) :
    d ∈ (pack (allP Z) (fun p => Nat.log p Z)).divisors := by
  let K := fun p => Nat.log p Z
  have hs := fun p (hp : p ∈ allP Z) => (mem_allP.mp hp).1
  have hm := pack_pos hs K
  have h : d.primeFactors ⊆ allP Z := by
    intro p hp
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_allP.mpr ⟨hp,(Nat.le_of_dvd hd hp').trans hz⟩
  refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => p^(K p)) h)
  have he : d = ∏ p ∈ d.primeFactors, p^d.factorization p :=
    (Nat.prod_factorization_pow_eq_self hd.ne').symm
  conv_lhs => rw [he]
  apply prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p (Nat.le_log_of_pow_le (Nat.mem_primeFactors.mp hp).1.one_lt
    ((Nat.le_of_dvd hd (Nat.ordProj_dvd d p)).trans hz))

theorem factor_loss {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ factor n p k := by
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.pos
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ hp',one_mul]
    exact_mod_cast (by unfold loss; split <;> omega : loss p ≤ p)
  by_cases h₂ : p = 2
  · subst p
    have h (i : ℕ) : factor n 2 i = 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [factor_succ,ih]
        have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
        simp [b,he]
    simp [loss,h]
  by_cases h₃ : p = 3
  · subst p
    cases k with
    | zero => norm_num [loss]
    | succ k =>
      have ht := split_factor hp h₂ (by decide) n k
      have hr : 0 ≤ ratio n 3 (k+1) := by unfold ratio; positivity
      norm_num [loss] at *
      linarith
  have he : loss p = 4 := by
    have := hp.eq_two_or_odd.resolve_left h₂
    have := hp.two_le
    rw [loss,if_neg h₂]
    omega
  rw [he]
  exact_mod_cast (factor_lower hp n k).2


theorem mass_lower (j : ℕ) (n : Weight) (K : ℕ → ℕ) :
    1 ≤ 2^(120*j) * mass n (allP (cutoff j)) K := by
  let S := allP (cutoff j)
  have hs (p : ℕ) (hp : p ∈ S.erase 2) :
      Valid residueSet p ∧ p ≠ 2 ∧ p ≤ cutoff j := by
    obtain ⟨h₂,hp⟩ := mem_erase.mp hp
    obtain ⟨hp,hl⟩ := mem_allP.mp hp
    refine ⟨⟨hp,?_,?_,?_⟩,h₂,hl⟩
    · simp [residueSet,loss,h₂]
    · simp only [residueSet,card_range,loss,if_neg h₂]
      have := hp.two_le
      omega
    · intro t ht
      have ht' := mem_range.mp ht
      unfold loss at ht'
      split at ht' <;> omega
  have h := density_lower j hs
  have he : Sift.density residueSet (S.erase 2) = Sift.density residueSet S := by
    unfold Sift.density
    by_cases ht : 2 ∈ S
    · conv_rhs => rw [← mul_prod_erase _ _ ht]
      simp [residueSet,loss]
    · rw [erase_eq_of_notMem ht]
  rw [he] at h
  apply le_trans h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Sift.density mass
  simp only [residueSet,card_range]
  exact prod_le_prod (fun p hp => (n.minor (mem_allP.mp hp).1 (K p)).1)
    (fun p hp => (n.minor (mem_allP.mp hp).1 (K p)).2)

theorem weights_positive (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : Weight, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, n.val d := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have hz : 1 ≤ Z := (cutoff_le j).le
  have hs (p : ℕ) (hp : p ∈ allP Z) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2,Nat.pow_log_le_self _ (by omega)⟩
  obtain ⟨t,ht,hf,hl,he⟩ := fits_exists hz j hs Z 1
  refine ⟨t,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_Icc.mp hd
    exact hf d (pack_full hd h) h
  · intro d hd
    have hh := hl d hd
    rw [max_eq_right hz,← pow_succ',← pow_add] at hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (ht hd),hh⟩
  · intro n
    have h₁ := he n
    rw [pow_one] at h₁
    have h₂ := neg_le_abs ((∑ d ∈ t, n.val d)-mass n (allP Z) K)
    rw [pow_succ,mul_assoc]
    exact (mass_lower j n K).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


def primitiveWeight (n : ℕ) : Weight where
  val := b n
  unit := b_one n
  mul h := b_mul h n
  lower hp := factor_lower hp n
  minor hp := factor_loss hp n
  major hp hb := weighted_sum hb (b n) (fun h => b_bound hp (by omega) n h)

theorem short_positive (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, b n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  exact ⟨t,ht,hs,fun n => h (primitiveWeight n)⟩

end
end Local


namespace Local
open Finset Wave Sift
open scoped ComplexConjugate
noncomputable section

theorem residue_perm {d c : ℕ} (hd : 0 < d) (hc : d.Coprime c) (t : ℕ)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD d] → f i = f j) :
    ∑ i ∈ range d, f (c*i+t) = ∑ i ∈ range d, f i := by
  let g (i : ℕ) := (c*i+t)%d
  have hm : Set.MapsTo g (range d) (↑(range d) : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
  have hi : Set.InjOn g (range d) := by
    intro x hx y hy h
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' t (show c*x+t ≡ c*y+t [MOD d] from h))).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le _ hm hi le_rfl
  exact sum_of_injOn g hi hm (fun _ h hn => (hn (hs h)).elim)
    (fun _ _ => hf _ _ (Nat.ModEq.symm (Nat.mod_mod ..)))

theorem ram_unit {d c : ℕ} (hd : 0 < d) (hc : d.Coprime c) (x y : ℕ) :
    ram d (c*x) (c*y) = ram d x y := by
  rw [ram_formula hd,ram_formula hd]
  refine sum_congr rfl fun e he => ?_
  have h := hc.of_dvd_left (Nat.mem_divisors.mp he).1
  have hv : c*x ≡ c*y [MOD e] ↔ x ≡ y [MOD e] :=
    ⟨Nat.ModEq.cancel_left_of_coprime h,fun hh => hh.mul_left _⟩
  simp only [hv]

theorem ram_congr {d x y u v : ℕ} (hx : x ≡ u [MOD d]) (hy : y ≡ v [MOD d]) :
    ram d x y = ram d u v := by
  by_cases hd : 0 < d
  · unfold ram
    apply sum_congr rfl
    intro a _
    rw [chord,chord,psi_eq hd (hx.mul_left a),psi_eq hd (hy.mul_left a)]
  · have : d = 0 := by omega
    simp [this,ram,red]

theorem ram_add {d : ℕ} (hd : 0 < d) (x y z : ℕ) :
    ram d (x+z) (y+z) = ram d x y := by
  rw [ram_formula hd,ram_formula hd]
  refine sum_congr rfl fun e _ => ?_
  have hv : x+z ≡ y+z [MOD e] ↔ x ≡ y [MOD e] :=
    ⟨Nat.ModEq.add_right_cancel' z,fun h => h.add_right z⟩
  simp only [hv]

def cubic (d n : ℕ) := ∑ x ∈ range d, ∑ i ∈ range d, ∑ z ∈ range d,
  ram d (poly x i z) n


theorem psi_two : psi 2 1 = -1 := by
  rw [psi,e,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem ram_flip {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    ram (2*m) (x+m) y = -ram (2*m) x y := by
  rw [ram,ram,← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have h := (mem_red.mp ha).2.of_dvd_left (dvd_mul_right 2 m)
  have ht : a%2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp h)
  have he : psi (2*m) (a*m) = -1 := by
    rw [mul_comm 2 m,mul_comm a m,psi_cancel hm]
    exact (psi_eq (by decide : 0 < 2) (show a ≡ 1 [MOD 2] from ht)).trans psi_two
  rw [chord,chord,mul_add,psi_add,he]
  ring

theorem cubic_even {d : ℕ} (hd : 0 < d) (h₂ : 2 ∣ d) (n : ℕ) : cubic d n = 0 := by
  obtain ⟨m,rfl⟩ := h₂
  have hm : 0 < m := by omega
  unfold cubic
  apply sum_eq_zero
  intro x _
  let f (i : ℕ) := ∑ z ∈ range (2*m), ram (2*m) (poly x i z) n
  have hf (i j : ℕ) (h : i ≡ j [MOD 2*m]) : f i = f j := by
    exact sum_congr rfl fun _ _ =>
      ram_congr (poly_congr (Nat.ModEq.refl _) h (Nat.ModEq.refl _)) (Nat.ModEq.refl _)
  have ht (i : ℕ) : f (1*i+m) = -f i := by
    unfold f
    rw [one_mul,← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    have hh : poly x (i+m) z ≡ poly x i z + m [MOD 2*m] := by
      rw [show poly x (i+m) z = poly x i z+m+2*m*(2*i+m+1) by unfold poly; ring]
      exact digit_mod ..
    exact (ram_congr hh (Nat.ModEq.refl _)).trans (ram_flip hm _ _)
  have he := residue_perm hd (Nat.coprime_one_right _) m f hf
  simp_rw [ht,sum_neg_distrib] at he
  change (∑ i ∈ range (2*m), f i) = 0
  linear_combination -he / 2


theorem cubic_odd {d : ℕ} (hd : 0 < d) (h : d%2 = 1) (n : ℕ) :
    cubic d n = coeff 2 (n+1) d (range d) := by
  have h₂ : d.Coprime 2 := coprime_c (.inr rfl) h
  have h₄ : d.Coprime 4 := h₂.pow_right 2
  have h₈ : d.Coprime 8 := h₂.pow_right 3
  let F (x i z : ℕ) := ram d (8*x^4 + i^2 + 2*z^2) (8*(n+1)+1)
  have he (x i z : ℕ) : ram d (poly x i z) n = F x (4*i+3) (2*z+0) := by
    unfold F
    rw [← ram_unit hd h₈,← ram_add hd _ _ 9]
    unfold poly
    ring_nf
  unfold cubic coeff
  simp_rw [he]
  have hz (x i : ℕ) := residue_perm hd h₂ 0 (F x i)
    (fun _ _ h => ram_congr (Nat.ModEq.add_left _ ((h.pow 2).mul_left 2)) (Nat.ModEq.refl _))
  have hi (x : ℕ) := residue_perm hd h₄ 3 (fun i => ∑ z ∈ range d, F x i z)
    (fun _ _ h => sum_congr rfl fun _ _ =>
      ram_congr (((h.pow 2).add_left _).add_right _) (Nat.ModEq.refl _))
  simp_rw [hz,hi]
  simp_rw [sum_mul]
  rw [sum_comm (s := red d)]
  refine sum_congr rfl fun x _ => ?_
  unfold F ram
  simp_rw [sum_comm (s := range d) (t := red d)]
  refine sum_congr rfl fun a _ => ?_
  unfold G
  rw [mul_assoc,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [chord,chord,mul_add,mul_add,psi_add,psi_add,← mul_assoc a 2]
  ring

theorem cubic_eval {d : ℕ} (hd : 0 < d) (n : ℕ) :
    cubic d n = (d:ℂ)^3 * b (n+1) d := by
  by_cases h : d%2 = 1
  · rw [cubic_odd hd h,coeff_full (.inr rfl) h,b,if_pos h]
    push_cast
    have ht : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · rw [cubic_even hd (by omega),b,if_neg h]
    simp


def waveR (d n x i z : ℕ) := (ram d (poly x i z) n).re

theorem waveR_le (d n x i z : ℕ) : |waveR d n x i z| ≤ d := by
  apply le_trans (Complex.abs_re_le_norm _)
  apply le_trans (norm_sum_le ..)
  simp only [chord,psi,_root_.norm_mul,RCLike.norm_conj,e_norm,one_mul]
  have h : (red d).card ≤ d := (card_filter_le ..).trans_eq (card_range _)
  simpa using (show ((red d).card:ℝ) ≤ d by exact_mod_cast h)

theorem waveR_sum {d : ℕ} (hd : 0 < d) (n x i z : ℕ) :
    ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d,
      waveR d n (x+a) (i+t) (z+u) = (d:ℝ)^3 * b (n+1) d := by
  let F (x i z : ℕ) := ram d (poly x i z) n
  have hz (x i : ℕ) : ∑ u ∈ range d, F x i (z+u) = ∑ u ∈ range d, F x i u := by
    simpa only [one_mul,add_comm _ z] using residue_perm hd (Nat.coprime_one_right d) z
      (F x i) (fun _ _ h => ram_congr (poly_congr (.refl _) (.refl _) h) (.refl _))
  have hi (x : ℕ) : ∑ t ∈ range d, ∑ u ∈ range d, F x (i+t) u =
      ∑ t ∈ range d, ∑ u ∈ range d, F x t u := by
    simpa only [one_mul,add_comm _ i] using residue_perm hd (Nat.coprime_one_right d) i
      (fun t => ∑ u ∈ range d, F x t u)
      (fun _ _ h => sum_congr rfl fun _ _ => ram_congr (poly_congr (.refl _) h (.refl _)) (.refl _))
  have hx : ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, F (x+a) t u = cubic d n := by
    simpa only [one_mul,add_comm _ x,cubic,F] using residue_perm hd (Nat.coprime_one_right d) x
      (fun a => ∑ t ∈ range d, ∑ u ∈ range d, F a t u)
      (fun _ _ h => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        ram_congr (poly_congr h (.refl _) (.refl _)) (.refl _))
  have he : ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, F (x+a) (i+t) (z+u) =
      (d:ℂ)^3 * b (n+1) d := by
    simp_rw [hz,hi,hx,cubic_eval hd]
  rw [show (d:ℂ)^3 * b (n+1) d = (((d:ℝ)^3 * b (n+1) d : ℝ):ℂ) by push_cast; rfl] at he
  simpa only [F,waveR,Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re he

end
end Local

namespace Local
open Finset Wave
noncomputable section

theorem cut_prefix {v : ℕ → ℕ} (hv : Monotone v) (L M : ℕ) :
    ∃ k, {x ∈ range L | v x < M} = range k := by
  induction L with
  | zero => exact ⟨0,by simp⟩
  | succ L ih =>
    by_cases h : v L < M
    · exact ⟨L+1,filter_true_of_mem fun x hx =>
        (hv (Nat.le_of_lt_succ (mem_range.mp hx))).trans_lt h⟩
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,?_⟩
    rw [← hk]
    ext x
    simp only [mem_filter,mem_range]
    by_cases e : x = L
    · subst x; simp [h]
    · omega

theorem abs_range {f : ℕ → ℝ} {B : ℝ} {L : ℕ} (hf : ∀ i < L, |f i| ≤ B) :
    |∑ i ∈ range L, f i| ≤ L*B := by
  apply le_trans (abs_sum_le_sum_abs ..)
  simpa only [sum_const,nsmul_eq_mul,card_range] using
    (sum_le_sum (s := range L) (g := fun _ => B) (f := fun i => |f i|)
      (fun i hi => hf i (mem_range.mp hi)))

theorem line_shift {f : ℕ → ℝ} {v : ℕ → ℕ} {d t : ℕ} (L M : ℕ)
    (hv : Monotone v) (hf : ∀ i, |f i| ≤ d) (ht : t < d) :
    |(∑ i ∈ range L, if v i < M then f (i+t) else 0) -
      (∑ i ∈ range L, if v i < M then f i else 0)| ≤ 2*(d:ℝ)^2 := by
  obtain ⟨k,hk⟩ := cut_prefix hv L M
  rw [← sum_filter,← sum_filter,hk]
  have he : ∑ i ∈ range k, f (i+t) - ∑ i ∈ range k, f i =
      (∑ i ∈ range t, f (k+i)) - ∑ i ∈ range t, f i := by
    simp_rw [add_comm _ t]
    have ha := sum_range_add f t k
    rw [add_comm, sum_range_add f k t] at ha
    linarith
  rw [he]
  apply le_trans (abs_sub _ _)
  have h₁ := abs_range (f := fun i => f (k+i)) (L := t) (fun _ _ => hf _)
  have h₂ := abs_range (L := t) (f := f) (fun _ _ => hf _)
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le : (t:ℝ) ≤ d) (Nat.cast_nonneg (α := ℝ) d)]


def box (H Q M i z : ℕ) :=
  {v ∈ range H ×ˢ range Q ×ˢ range Q | poly v.1 (i+v.2.1) (z+v.2.2) < M}

def roll (d n i z a t u : ℕ) (v : Arg) :=
  waveR d n (v.1+a) (i+v.2.1+t) (z+v.2.2+u)

def boxSum (H Q M d n i z a t u : ℕ) :=
  ∑ v ∈ box H Q M i z, roll d n i z a t u v

theorem box_eq (H Q M d n i z a t u : ℕ) :
    boxSum H Q M d n i z a t u =
    ∑ x ∈ range H, ∑ y ∈ range Q, ∑ w ∈ range Q,
      if poly x (i+y) (z+w) < M then waveR d n (x+a) (i+y+t) (z+w+u) else 0 := by
  simp only [boxSum,box,sum_filter,sum_product,roll]

theorem swap_three (H Q : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ range H, ∑ y ∈ range Q, ∑ w ∈ range Q, f x y w) =
    ∑ y ∈ range Q, ∑ w ∈ range Q, ∑ x ∈ range H, f x y w := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem box_x {d a : ℕ} (H Q M n i z t u : ℕ) (ha : a < d) :
    |boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 t u| ≤
      Q*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,swap_three,swap_three H,← sum_sub_distrib]
  apply abs_range
  intro y _
  rw [← sum_sub_distrib]
  apply abs_range
  intro w _
  exact line_shift (v := fun x => poly x (i+y) (z+w))
    (f := fun x => waveR d n x (i+y+t) (z+w+u)) H M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) ha

theorem box_i {d t : ℕ} (H Q M n i z u : ℕ) (ht : t < d) :
    |boxSum H Q M d n i z 0 t u - boxSum H Q M d n i z 0 0 u| ≤
      H*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,← sum_sub_distrib]
  apply abs_range
  intro x _
  rw [sum_comm,sum_comm (f := fun y w =>
    if poly x (i+y) (z+w) < M then waveR d n (x+0) (i+y+0) (z+w+u) else 0)]
  rw [← sum_sub_distrib]
  apply abs_range
  intro w _
  simpa only [add_assoc,add_zero] using line_shift (v := fun y => poly x (i+y) (z+w))
    (f := fun y => waveR d n x (i+y) (z+w+u)) Q M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) ht


theorem box_z {d u : ℕ} (H Q M n i z : ℕ) (hu : u < d) :
    |boxSum H Q M d n i z 0 0 u - boxSum H Q M d n i z 0 0 0| ≤
      H*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,← sum_sub_distrib]
  apply abs_range
  intro x _
  rw [← sum_sub_distrib]
  apply abs_range
  intro y _
  simpa only [add_assoc,add_zero] using line_shift (v := fun w => poly x (i+y) (z+w))
    (f := fun w => waveR d n x (i+y) (z+w)) Q M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) hu

theorem box_move {d a t u H Q : ℕ} (M n i z : ℕ) (hH : H ≤ Q)
    (ha : a < d) (ht : t < d) (hu : u < d) :
    |boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 0 0| ≤
      6*d^2*(Q:ℝ)^2 := by
  have h₁ := abs_le.mp (box_x H Q M n i z t u ha)
  have h₂ := abs_le.mp (box_i H Q M n i z u ht)
  have h₃ := abs_le.mp (box_z H Q M n i z hu)
  have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hH : (H:ℝ) ≤ Q)
    (by positivity : (0:ℝ) ≤ Q*(2*(d:ℝ)^2))
  rw [abs_le]
  constructor <;> linarith


theorem box_average {d : ℕ} (hd : 0 < d) (H Q M n i z : ℕ) :
    ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, boxSum H Q M d n i z a t u =
      (d:ℝ)^3 * (b (n+1) d * ((box H Q M i z).card:ℝ)) := by
  unfold boxSum roll
  simp_rw [sum_comm (s := range d) (t := box H Q M i z),waveR_sum hd]
  rw [sum_const,nsmul_eq_mul]
  ring

theorem box_discrepancy {d H Q : ℕ} (hd : 0 < d) (hH : H ≤ Q) (M n i z : ℕ) :
    |boxSum H Q M d n i z 0 0 0 - b (n+1) d * ((box H Q M i z).card:ℝ)| ≤
      6*d^2*(Q:ℝ)^2 := by
  have ht : |∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d,
      (boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 0 0)| ≤
      (d:ℝ)*(d*(d*(6*d^2*(Q:ℝ)^2))) :=
    abs_range (fun _ ha => abs_range (fun _ ht => abs_range (fun _ hu =>
      box_move M n i z hH ha ht hu)))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,box_average hd] at ht
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d^3 by positivity)
  rw [← abs_of_pos (by positivity : (0:ℝ) < d^3),← abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < d^3)]
  rw [abs_le] at ht ⊢
  constructor <;> linarith


abbrev Off := (ℕ × ℕ) × (ℕ × ℕ)
def offsets (Q : ℕ) := (range Q ×ˢ range Q) ×ˢ (range Q ×ˢ range Q)

def packed (v : Entry) : Off × Arg :=
  ((v.2.1.1,v.2.2.1),v.1,v.2.1.2,v.2.2.2)

def unpacked (v : Off × Arg) : Entry :=
  (v.2.1,(v.1.1,v.2.2.1),(v.1.2,v.2.2.2))

theorem box_split (H Q : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ region H Q, f (value v) =
      ∑ o ∈ offsets Q, ∑ v ∈ range H ×ˢ range Q ×ˢ range Q,
        f (poly v.1 (o.1.1+o.1.2+v.2.1) (o.2.1+o.2.2+v.2.2)) := by
  rw [← sum_product']
  apply sum_bij' (fun v _ => packed v) (fun v _ => unpacked v)
  · intro v hv
    simp only [packed,offsets,region,triples,mem_product] at hv ⊢
    tauto
  · intro v hv
    simp only [unpacked,offsets,region,triples,mem_product] at hv ⊢
    tauto
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro v _
    simp [packed,value,total,poly,pol]

def defect (d n m : ℕ) := (ram d m n).re - (b (n+1) d:ℝ)

theorem box_defect {H Q d : ℕ} (hH : H ≤ Q) (hd : 0 < d) (M n : ℕ) :
    |∑ v ∈ region H Q, if value v < M then defect d n (value v) else 0| ≤
      6*d^2*(Q:ℝ)^6 := by
  rw [box_split H Q (fun x => if x < M then defect d n x else 0)]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hc : (offsets Q).card = Q^4 := by simp [offsets]; ring
  rw [show 6*d^2*(Q:ℝ)^6 = ∑ _v ∈ offsets Q, 6*d^2*(Q:ℝ)^2 by
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow]; ring]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter]
  simp only [defect,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have he := box_discrepancy hd hH M n (v.1.1+v.1.2) (v.2.1+v.2.2)
  rw [mul_comm (b (n+1) d:ℝ)] at he
  exact he


theorem window_id {m n U N : ℕ} (hm : m < N) (hn : n+U ≤ N) (f : ℕ → ℝ) :
    (∑ t ∈ range U, if m ≡ n+t [MOD N] then f (n+t) else 0) =
    (if m < n+U then f m else 0) - (if m < n then f m else 0) := by
  by_cases h : n ≤ m
  · have ht : (∑ t ∈ range U, if m ≡ n+t [MOD N] then f (n+t) else 0) =
        ∑ t ∈ range U, if t = m-n then f m else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have h₁ := mem_range.mp ht
      have he : m ≡ n+t [MOD N] ↔ t = m-n :=
        ⟨fun h' => by have := h'.eq_of_lt_of_lt hm (by omega); omega,
          fun h' => by rw [show n+t=m by omega]⟩
      simp only [he]
      split
      · rw [show n+t=m by omega]
      · rfl
    rw [ht,sum_ite_eq',if_neg (by omega : ¬m < n),sub_zero]
    simp only [mem_range,show m-n < U ↔ m < n+U by omega]
  · rw [if_pos (by omega : m < n+U),if_pos (by omega : m < n),sub_self]
    refine sum_eq_zero fun t ht => if_neg ?_
    have := mem_range.mp ht
    exact fun h' => h (by rw [h'.eq_of_lt_of_lt hm (by omega)]; omega)

theorem window_sum {H Q N n U : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (f : ℕ → ℝ) :
    (∑ t ∈ range U, (W H Q N (n+t):ℝ)*f (n+t)) =
    (∑ v ∈ region H Q, if value v < n+U then f (value v) else 0) -
    (∑ v ∈ region H Q, if value v < n then f (value v) else 0) := by
  rw [← sum_sub_distrib]
  symm
  rw [sum_congr rfl (fun v hv => (window_id (value_lt he hh hv) hn f).symm),sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def kernel (T : Finset ℕ) (t : ℕ) := ∑ d ∈ T, (ram d t 0).re

theorem single_error {H Q N n U d : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (hd : 0 < d) :
    |∑ t ∈ range U, (W H Q N (n+t):ℝ) * ((ram d t 0).re - (b (n+1) d:ℝ))| ≤
      12*d^2*(Q:ℝ)^6 := by
  have hr (t : ℕ) : (ram d t 0).re - (b (n+1) d:ℝ) = defect d n (n+t) := by
    unfold defect
    rw [add_comm n t,← ram_add hd t 0 n,zero_add]
  simp_rw [hr]
  rw [window_sum he hh hn (defect d n)]
  have hH : H ≤ Q := hh ▸ Nat.le_self_pow (by decide) _
  exact (abs_sub _ _).trans (by linarith only [box_defect hH hd (n+U) n,box_defect hH hd n n])


def smoothed (H Q N n U : ℕ) (T : Finset ℕ) :=
  (∑ t ∈ range U, kernel T t * (W H Q N (n+t):ℝ)) - U*(W H Q N n:ℝ)

theorem smooth_error {H Q N n U Y : ℕ} {T : Finset ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (ht : T ⊆ Icc 1 Y) :
    |(∑ t ∈ range U, kernel T t * (W H Q N (n+t):ℝ)) -
      (∑ d ∈ T, (b (n+1) d:ℝ)) * (∑ t ∈ range U, (W H Q N (n+t):ℝ))| ≤ 12*Y^3*(Q:ℝ)^6 := by
  unfold kernel
  rw [mul_sum,← sum_sub_distrib]
  simp_rw [sum_mul,← sum_sub_distrib,← sub_mul]
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hc : T.card ≤ Y := by simpa using card_le_card ht
  have h (d : ℕ) (hd : d ∈ T) :
      |∑ t ∈ range U, ((ram d t 0).re - (b (n+1) d:ℝ)) * W H Q N (n+t)| ≤
        12*Y^2*(Q:ℝ)^6 := by
    obtain ⟨hd,hl⟩ := mem_Icc.mp (ht hd)
    simp_rw [mul_comm _ (W H Q N _:ℝ)]
    exact (single_error he hh hn hd).trans (by gcongr)
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  exact le_of_eq (by ring)


theorem raw_mass {n H Q K R : ℕ} (N : ℕ) (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hh : 8*K^2*1*R^3 ≤ H) (hn : 32*(Q/K)^2 ≤ n)
    (hn' : n < Q^2) :
    width Q 1 R * H * Q^4 ≤
    2^15*K^8*1 * ∑ t ∈ range (width Q 1 R), W H Q N (n+t*1) := by
  let D := 1
  let P := Q/(2*K)
  have hk' : 0 < K := by omega
  have hd : 0 < D := by decide
  have hQ : H ≤ Q := he ▸ Nat.le_self_pow (by decide) H
  have h₁ : K*D ≤ H := by
    apply le_trans _ hh
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h₂ : 2*K ≤ Q := by
    apply le_trans _ (hh.trans hQ)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    apply le_trans _ (Nat.le_mul_of_pos_right _ hd)
    nlinarith
  have h₃ : D*R^3 ≤ Q^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide) Q)
    apply le_trans _ (hh.trans hQ)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h₄ : width Q D R * (D*R^3) ≤ 2*Q^2 := by
    unfold width
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (Q^2) (D*R^3)
    simp only [show D = 1 by rfl, one_mul] at this h₃ ⊢
    omega
  have hp : 2*P ≤ Q/K := by
    rw [Nat.le_div_iff_mul_le hk',show 2*P*K = P*(2*K) by ring]
    exact Nat.div_mul_le_self ..
  exact mass_algebra (floor_half (by positivity) h₁) (floor_half (by positivity) (h₁.trans hQ))
    (floor_half (by positivity) (hh.trans hQ)) (floor_half (by positivity) h₂)
    h₄ (tab_lower (j := 0) (R := 0) (by decide) n) ((Nat.mul_le_mul_right (P^4)
      (many_points hd hr hk he (hh.trans hQ) hn hn')).trans
      (points_mass n H Q K D R N P hp)) hd hr (by omega)

theorem smooth_alg {H Q A E Y U R X C W F : ℝ}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hy : 1 ≤ Y) (hr : 1 ≤ R) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hc : 1 ≤ E*C) (hm : U*H*Q^4 ≤ A*W) (hs : H ≥ 32*A*E*Y^3*R^3)
    (hq : Q^2 ≤ U*R^3) (hx : X ≤ Q^4) (hf : |F-C*W| ≤ 12*Y^3*Q^6) :
    U*H*Q^4 ≤ 2*A*E*(F-U*X) := by
  have h₁ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A*W)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (by positivity : 0 ≤ A*E)
  have h₃ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ U*Q^4)
  have h₄ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ A*E*Y^3*Q^4)
  have h₅ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A*E*U)
  have h₆ := le_mul_of_one_le_right (by positivity : 0 ≤ A*E*U*Q^4)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy : 1 ≤ Y^3) (one_le_pow₀ hr : 1 ≤ R^3))
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hm,show 0 ≤ A*E*U*Q^4 by positivity]

theorem smooth_lower {H Q N n R K E Y : ℕ} {T : Finset ℕ}
    (he : N = 64*Q^2) (hh : Q = H^2) (hr : 0 < R) (hk : 16 ≤ K)
    (hy : 0 < Y) (ht : T ⊆ Icc 1 Y) (hc : 1 ≤ E * ∑ d ∈ T, b (n+1) d)
    (hs : 32*(2^15*K^8)*E*Y^3*R^3 ≤ H)
    (hn : n ∈ failures Q K) :
    (width Q 1 R:ℝ)*H*Q^4 ≤ 2*(2^15*(K:ℝ)^8)*E * smoothed H Q N n (width Q 1 R) T := by
  classical
  have hE : 0 < E := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hc
  obtain ⟨hn,hk',hf⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  have hs' : 8*K^2*1*R^3 ≤ H := by
    apply le_trans _ hs
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hy 3))
    apply le_trans _ (Nat.le_mul_of_pos_right _ hE)
    rw [mul_one,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hu : n + width Q 1 R ≤ N := by
    unfold width
    have := Nat.div_le_self (Q^2) (1*R^3)
    omega
  have hw := raw_mass N hr hk hh hs' hk' hn'
  simp only [mul_one] at hw
  have hq : Q^2 ≤ width Q 1 R * R^3 := by
    unfold width
    rw [one_mul,mul_comm]
    exact (Nat.lt_mul_div_succ _ (pow_pos hr 3)).le
  exact smooth_alg (R := R) (by positivity) (by positivity) (by exact_mod_cast (show 1 ≤ Y from hy)) (by exact_mod_cast (show 1 ≤ R from hr))
    (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (by exact_mod_cast hc) (by exact_mod_cast hw) (by exact_mod_cast (show H ≥ _ from hs)) (by exact_mod_cast hq)
    (by exact_mod_cast W_small he hh (by omega) hf) (smooth_error he hh hu ht)

end
end Local


namespace Smooth
open Wave Local Finset
open scoped ComplexConjugate
noncomputable section

abbrev Node := ℕ × ℕ
def nodes (T : Finset ℕ) := T.biUnion fun d => {d} ×ˢ red d
def freq (v : Node) : ℝ := (v.2:ℝ)/v.1

theorem mem_nodes {T : Finset ℕ} {v : Node} :
    v ∈ nodes T ↔ v.1 ∈ T ∧ v.2 < v.1 ∧ v.1.Coprime v.2 := by
  cases v
  simp [nodes,mem_red]

theorem node_bound {T : Finset ℕ} {Y : ℕ} (ht : T ⊆ Icc 1 Y) :
    (nodes T).card ≤ Y^2 := by
  have hs : nodes T ⊆ T ×ˢ range Y := by
    intro v hv
    obtain ⟨hd,ha,_⟩ := mem_nodes.mp hv
    exact mem_product.mpr ⟨hd,mem_range.mpr (ha.trans_le (mem_Icc.mp (ht hd)).2)⟩
  have hc : T.card ≤ Y := by simpa using card_le_card ht
  exact (card_le_card hs).trans (by rw [card_product,card_range,sq]; gcongr)

theorem sum_nodes (T : Finset ℕ) (f : Node → ℂ) :
    ∑ v ∈ nodes T, f v = ∑ d ∈ T, ∑ a ∈ red d, f (d,a) := by
  unfold nodes
  rw [sum_biUnion (by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro v hv hw
    apply hij
    exact (mem_singleton.mp (mem_product.mp hv).1).symm.trans
      (mem_singleton.mp (mem_product.mp hw).1))]
  exact sum_congr rfl (fun d _ => by rw [sum_product,sum_singleton])

theorem kernel_sum (T : Finset ℕ) (t : ℕ) :
    (kernel T t:ℂ) = ∑ v ∈ nodes T, e (t*freq v) := by
  rw [kernel,Complex.ofReal_sum,sum_nodes]
  refine sum_congr rfl fun d hd => ?_
  have he : ((ram d t 0).re:ℂ) = ram d t 0 := by
    by_cases h : d = 0
    · simp [h,ram,red]
    rw [ram_formula (Nat.pos_of_ne_zero h)]
    simp only [Complex.re_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  rw [he,ram]
  refine sum_congr rfl fun a _ => ?_
  simp [chord,psi,freq]
  ring_nf


theorem norm_chord (x y : ℝ) : ‖e x-e y‖ = ‖e (x-y)-1‖ := by
  rw [show e x-e y = (e (x-y)-1)*e y by rw [sub_mul,one_mul,← e_add,sub_add_cancel],
    _root_.norm_mul,e_norm,mul_one]

theorem centered {m : ℕ} (hm : 0 < m) (z : ℤ) (hz : |z| < (m:ℤ)) (hn : z ≠ 0) :
    4 ≤ (m:ℝ)*‖e ((z:ℝ)/m)-1‖ := by
  have he : (z.bmod m:ℝ) + m*(z.bdiv m:ℝ) = z := by exact_mod_cast Int.bmod_add_bdiv z m
  have h₁ : (z:ℝ)/m = (z.bmod m:ℝ)/m+z.bdiv m := by field_simp; linarith
  have h₂ : 2*|(z.bmod m:ℤ)| ≤ m := by
    have := Int.le_bmod (x := z) hm
    have := Int.bmod_le (x := z) hm
    rw [abs_eq_max_neg]
    omega
  have h₃ : 1 ≤ |(z.bmod m:ℤ)| := by
    by_contra! h
    have h₀ : z.bmod m = 0 := by have := abs_lt.mp h; omega
    have h' := Int.bmod_add_bdiv z m
    rw [h₀,zero_add] at h'
    have hg : (m:ℤ) ∣ z := ⟨_,h'.symm⟩
    exact hz.not_ge (by simpa using Int.le_of_dvd (abs_pos.mpr hn) (by simpa using ((abs_dvd_abs _ _).mpr hg) : (m:ℤ) ∣ |z|))
  have h₄ : 2*|(z.bmod m:ℝ)/m| ≤ 1 := by
    rw [abs_div,Nat.abs_cast]
    field_simp
    exact_mod_cast h₂
  rw [h₁,e_add,e_int,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (e_lower h₄) (Nat.cast_nonneg _))
  rw [abs_div,Nat.abs_cast]
  field_simp
  linarith [show (1:ℝ) ≤ |(z.bmod m:ℝ)| by exact_mod_cast h₃]

theorem spaced {T : Finset ℕ} {Y : ℕ} (ht : T ⊆ Icc 1 Y) {v w : Node}
    (hv : v ∈ nodes T) (hw : w ∈ nodes T) (he : v ≠ w) :
    4 ≤ (Y:ℝ)^2 * ‖e (freq v) - e (freq w)‖ := by
  rcases v with ⟨r,a⟩
  rcases w with ⟨s,b⟩
  simp only [mem_nodes] at hv hw
  obtain ⟨hr,ha,hra⟩ := hv
  obtain ⟨hs,hb,hsb⟩ := hw
  obtain ⟨hr,hr'⟩ := mem_Icc.mp (ht hr)
  obtain ⟨hs,hs'⟩ := mem_Icc.mp (ht hs)
  have h : a*s ≠ b*r := by
    intro eq
    have h₁ : r ∣ s := hra.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left ..)
    have h₂ : s ∣ r := hsb.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left ..)
    have ht := Nat.dvd_antisymm h₁ h₂
    subst s
    exact he (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hr eq))
  let z : ℤ := (a:ℤ)*s-b*r
  have hz : |z| < (↑(r*s):ℤ) := by
    unfold z
    rw [abs_lt]
    have h₁ := Nat.mul_lt_mul_of_pos_right ha hs
    have h₂ := Nat.mul_lt_mul_of_pos_right hb hr
    rw [mul_comm s r] at h₂
    omega
  have hn : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [norm_chord,show freq (r,a)-freq (s,b) = (z:ℝ)/(↑(r*s):ℝ) by
    simp only [freq,z]; push_cast; field_simp]
  apply (centered (by positivity) z hz hn).trans
  gcongr
  exact_mod_cast (show r*s ≤ Y^2 by rw [sq]; gcongr)


def lump (U : ℕ) (θ : ℝ) (v : Node) := Wave.G U (freq v-θ)
def mult (T : Finset ℕ) (U : ℕ) (θ : ℝ) :=
  (∑ v ∈ nodes T, lump U θ v) - U

theorem lump_norm (U : ℕ) (θ : ℝ) (v : Node) : ‖lump U θ v‖ ≤ U := by
  unfold lump Wave.G
  exact le_trans (norm_sum_le ..) (by simp)

theorem lump_far {Y : ℕ} {θ : ℝ} {v : Node}
    (hv : 2 ≤ (Y:ℝ)^2*‖e (freq v)-e θ‖) (U : ℕ) :
    ‖lump U θ v‖ ≤ (Y:ℝ)^2 := by
  rw [norm_chord] at hv
  have he : lump U θ v * (e (freq v-θ)-1) = e (U*(freq v-θ))-1 := by
    unfold lump Wave.G
    simp_rw [e_pow]
    exact geom_sum_mul ..
  have ht := norm_sub_le (e (U*(freq v-θ))) 1
  rw [e_norm,norm_one,← he,_root_.norm_mul] at ht
  linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg (lump U θ v)),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (Y:ℝ))]

theorem far_sum {Y U : ℕ} {T : Finset ℕ} {s : Finset Node} {θ : ℝ}
    (ht : T ⊆ Icc 1 Y) (hs : s ⊆ nodes T)
    (h : ∀ v ∈ s, 2 ≤ (Y:ℝ)^2*‖e (freq v)-e θ‖) :
    ‖∑ v ∈ s, lump U θ v‖ ≤ (Y:ℝ)^4 := by
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_sum (fun v hv => lump_far (h v hv) U))
  rw [sum_const,nsmul_eq_mul,show (Y:ℝ)^4 = (Y:ℝ)^2*Y^2 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans (node_bound ht)) (sq_nonneg _)

theorem except_near {Y U : ℕ} {T : Finset ℕ} {v : Node} {θ : ℝ}
    (ht : T ⊆ Icc 1 Y) (hv : v ∈ nodes T)
    (h : (Y:ℝ)^2*‖e (freq v)-e θ‖ ≤ 2) :
    ‖∑ w ∈ (nodes T).erase v, lump U θ w‖ ≤ (Y:ℝ)^4 := by
  apply far_sum ht (erase_subset ..)
  intro w hw
  obtain ⟨he,hw⟩ := mem_erase.mp hw
  have h₁ := spaced ht hw hv he
  have h₂ := norm_sub_le (e (freq w)-e θ) (e (freq v)-e θ)
  rw [sub_sub_sub_cancel_right] at h₂
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Y:ℝ))]

theorem mult_norm {Y U : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 Y) (hy : Y^4 ≤ U)
    (θ : ℝ) : ‖mult T U θ‖ ≤ 3*U := by
  have hh : (Y:ℝ)^4 ≤ U := by exact_mod_cast hy
  apply le_trans (norm_sub_le ..)
  rw [Complex.norm_natCast]
  by_cases h : ∃ v ∈ nodes T, (Y:ℝ)^2*‖e (freq v)-e θ‖ ≤ 2
  · obtain ⟨v,hv,h⟩ := h
    rw [← add_sum_erase _ _ hv]
    exact (add_le_add_left ((norm_add_le ..).trans
      (add_le_add (lump_norm ..) (except_near ht hv h))) _).trans (by linarith)
  · push Not at h
    exact (add_le_add_left (far_sum ht Subset.rfl (fun _ h' => (h _ h').le)) _).trans
      (by linarith)


theorem reduced {q : ℕ} (hq : 0 < q) (a : ℕ) :
    ∃ v : Node, 1 ≤ v.1 ∧ v.1 ≤ q ∧ v.2 < v.1 ∧ v.1.Coprime v.2 ∧
      e (freq v) = e ((a:ℝ)/q) := by
  let t := a%q
  let g := q.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have ht : t < q := Nat.mod_lt _ hq
  have h₁ := Nat.gcd_dvd_left q t
  have h₂ := Nat.gcd_dvd_right q t
  refine ⟨(q/g,t/g),Nat.div_pos (Nat.le_of_dvd hq h₁) hg,Nat.div_le_self ..,
    (Nat.div_lt_div_right hg.ne' h₂ h₁).mpr ht,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  change psi (q/g) (t/g) = psi q a
  rw [← psi_cancel hg,Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂]
  exact psi_eq hq (Nat.mod_mod ..)

theorem near_node {N R k : ℕ} {T : Finset ℕ} (hn : 0 < N)
    (ht : Icc 1 R ⊆ T) (hk : k ∈ major N R) :
    ∃ v ∈ nodes T, (N:ℝ)*‖e (freq v)-e ((k:ℝ)/N)‖ ≤ 8*R := by
  classical
  obtain ⟨q,hq,hk⟩ := mem_biUnion.mp hk
  obtain ⟨_,a,_,he⟩ := mem_filter.mp hk
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  obtain ⟨v,h₁,h₂,h₃,h₄,h₅⟩ := reduced hq a
  refine ⟨v,mem_nodes.mpr ⟨ht (mem_Icc.mpr ⟨h₁,h₂.trans hq'⟩),h₃,h₄⟩,?_⟩
  rw [h₅,norm_sub_rev]
  apply le_trans (mul_le_mul_of_nonneg_left (e_lip ..) (Nat.cast_nonneg _))
  have h : |(q:ℝ)*k-N*a| ≤ R := by exact_mod_cast he
  rw [show (k:ℝ)/N-a/q = (q*k-(N:ℝ)*a)/(N*q) by field_simp,
    abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  field_simp
  linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) R)
    (show (1:ℝ) ≤ q by exact_mod_cast hq)]


theorem lump_near {U N R : ℕ} {v : Node} {θ : ℝ} (hn : 0 < N)
    (hv : (N:ℝ)*‖e (freq v)-e θ‖ ≤ 8*R) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ‖lump U θ v-U‖ ≤ 8*U := by
  have h (t : ℕ) (ht : t ∈ range U) :
      (R:ℝ)^2 * ‖e ((t:ℝ)*(freq v-θ))-1‖ ≤ 8 := by
    have he : lump t θ v * (e (freq v-θ)-1) = e (t*(freq v-θ))-1 := by
      unfold lump Wave.G
      simp_rw [e_pow]
      exact geom_sum_mul ..
    rw [← he,_root_.norm_mul,← norm_chord]
    have ht' : (t:ℝ)*R^3 ≤ N := by exact_mod_cast hu _ (mem_range.mp ht)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (lump_norm ..) (norm_nonneg _)) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
    linarith only [ht',mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ R^2*t)]
  have he : lump U θ v-U = ∑ t ∈ range U, (e (t*(freq v-θ))-1) := by
    simp [lump,Wave.G,sum_sub_distrib]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _))
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul,card_range,mul_comm (U:ℝ)] using sum_le_sum h

theorem mult_major {T : Finset ℕ} {U N R Y k : ℕ} (hn : 0 < N)
    (ht : Icc 1 R ⊆ T) (ht' : T ⊆ Icc 1 Y) (hk : k ∈ major N R)
    (hy : Y^4*R^2 ≤ U) (hs : 4*R*Y^2 ≤ N) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ‖mult T U ((k:ℝ)/N)‖ ≤ 9*U := by
  obtain ⟨v,hv,he⟩ := near_node hn ht hk
  have h₁ : (Y:ℝ)^2*‖e (freq v)-e ((k:ℝ)/N)‖ ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (Y:ℝ)),
      show 4*(R:ℝ)*Y^2 ≤ N by exact_mod_cast hs]
  rw [mult,← add_sum_erase _ _ hv,add_sub_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _))
  have h₂ := lump_near hn he hu
  have h₃ := except_near (U := U) ht' hv h₁
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (R:ℝ)),
    show (Y:ℝ)^4*R^2 ≤ U by exact_mod_cast hy]


theorem mult_eq (T : Finset ℕ) (U : ℕ) (θ : ℝ) :
    mult T U θ = (∑ t ∈ range U, (kernel T t:ℂ)*e (-(θ*t))) - U := by
  unfold mult lump Wave.G
  simp_rw [kernel_sum,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [← e_add]
  congr 1
  ring

theorem smooth_transform {N : ℕ} (hn : 0 < N) (T : Finset ℕ) (U H Q n : ℕ) :
    Wave.inv N (fun k => amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N)) n =
      (smoothed H Q N n U T:ℂ)*N := by
  have hh (w : ℕ) : ∑ k ∈ range N, amp H Q ((k:ℝ)/N) * e (-((k:ℝ)/N*w)) =
      (W H Q N w:ℂ)*N := by
    have h := inversion (region H Q) value hn w
    simp_rw [signal_amp] at h
    exact h
  have ht (k : ℕ) :
      amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)*e (-((k:ℝ)/N*n)) =
      (∑ t ∈ range U, (kernel T t:ℂ)*(amp H Q ((k:ℝ)/N)*e (-((k:ℝ)/N*(↑(n+t:ℕ)))))) -
      U*(amp H Q ((k:ℝ)/N)*e (-((k:ℝ)/N*n))) := by
    rw [mult_eq,mul_sub,sub_mul,mul_sum,sum_mul,mul_right_comm _ (U:ℂ),mul_comm _ (U:ℂ)]
    refine congrArg (· - _) (sum_congr rfl fun t _ => ?_)
    rw [Nat.cast_add,mul_add,neg_add,e_add]
    ring
  unfold Wave.inv smoothed
  simp_rw [ht]
  rw [sum_sub_distrib,sum_comm]
  simp_rw [← mul_sum,hh]
  push_cast
  rw [sub_mul,sum_mul]
  simp only [mul_assoc]

theorem smooth_energy {N : ℕ} (hn : 0 < N) (T : Finset ℕ) (U H Q : ℕ) :
    (N:ℝ) * ∑ n ∈ range N, (smoothed H Q N n U T)^2 =
      ∑ k ∈ range N, ‖amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N)‖^2 := by
  have h := planch hn (fun k => amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N))
  apply mul_right_cancel₀ (by positivity : (N:ℝ) ≠ 0)
  rw [← h,mul_comm (N:ℝ),mul_assoc,← sq,sum_mul]
  apply sum_congr rfl
  intro n _
  rw [smooth_transform hn,_root_.norm_mul,Complex.norm_natCast,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]


theorem smooth_major {N H Q R Y U : ℕ} {T : Finset ℕ}
    (hn : 0 < N) (hn' : H^4 ≤ N) (hr : 0 < R)
    (ht : Icc 1 R ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hy : Y^4*R^2 ≤ U) (hs : 4*R*Y^2 ≤ N) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ∑ k ∈ major N R, ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2 ≤
      215460*U^2*(H:ℝ)^2*Q^12 := by
  have h₁ (k : ℕ) (hk : k ∈ major N R) :
      (R:ℝ)^4 * ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2
      ≤ 81*U^2*Q^12*‖A H ((k:ℝ)/N)‖^2 := by
    rw [_root_.norm_mul]
    have h := mul_le_mul (amp_size Q H ((k:ℝ)/N)) (mult_major hn ht ht' hk hy hs hu)
      (by positivity) (by positivity)
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  have h₂ := sum_le_sum h₁
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ := total_arc_bound (L := 1) (R := R) (by decide) (by simp)
    (by simpa using (show 1 ≤ R from hr)) hn' hn
  rw [Nat.cast_one,one_mul] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R^2)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 81*U^2*Q^12)]

def energyC : ℝ := 215460 + 18*constantK

theorem smooth_bound {N H Q h j Y U : ℕ} {T : Finset ℕ}
    (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1)
    (ht : Icc 1 (radius j) ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hy : Y^4*(radius j)^2 ≤ U) (hs : 4*(radius j)*Y^2 ≤ N)
    (hu : ∀ t < U, t*(radius j)^3 ≤ N) :
    (2:ℝ)^j * (N * ∑ n ∈ range N, (smoothed H Q N n U T)^2) ≤
      energyC * U^2 * H^2 * Q^12 := by
  have hn : 0 < N := he ▸ by positivity
  rw [smooth_energy hn]
  have hn' : H^4 ≤ N := by rw [he,hh,← pow_mul,show 2*2=4 by rfl]; omega
  let F (k : ℕ) := ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2
  have hr : (2:ℝ)^j ≤ (radius j:ℝ)^2 := by
    unfold radius
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (2:ℝ)^j * ∑ k ∈ major N (radius j), F k ≤ 215460*U^2*H^2*Q^12 :=
    le_trans (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun _ _ => sq_nonneg _)))
      (smooth_major hn hn' (radius_pos j) ht ht' hy hs hu)
  have hy' : Y^4 ≤ U := (Nat.le_mul_of_pos_right _ (pow_pos (radius_pos j) 2)).trans hy
  have h₂ : ∑ k ∈ minor N j, F k ≤ (3*(U:ℝ))^2 *
      ∑ k ∈ minor N j, ‖amp H Q ((k:ℝ)/N)‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    unfold F
    rw [_root_.norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (mult_norm ht' hy' _) 2) (sq_nonneg _)
  change (2:ℝ)^j * ∑ k ∈ range N, F k ≤ _
  rw [← sum_sdiff (major_subset N (radius j))]
  change (2:ℝ)^j * ((∑ k ∈ minor N j, F k) + _) ≤ _
  unfold energyC
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^j),
    mul_le_mul_of_nonneg_left (minor_bound he hq hh hH hj) (sq_nonneg (U:ℝ))]


theorem smooth_exception {H Q h j K E Y : ℕ} {T : Finset ℕ}
    (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1) (hk : 16 ≤ K)
    (ht : Icc 1 (radius j) ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hc : ∀ n : ℕ, 1 ≤ E * ∑ d ∈ T, b n d)
    (hs : 32*(2^15*K^8)*E*Y^3*(radius j)^3 ≤ H)
    (hy : 0 < Y) (hY : Y^4*(radius j)^5 ≤ H) :
    (2:ℝ)^j * (failures Q K).card ≤ (2*(2^15*(K:ℝ)^8)*E)^2 * energyC * Q^2 := by
  let R := radius j
  let N := 64*Q^2
  let U := width Q 1 R
  have hn : N = 64*Q^2 := rfl
  have h₀ : 0 < U := Nat.succ_pos _
  have hr : 0 < R := radius_pos j
  have hl : H ≤ Q^2 := (by rw [hh,← pow_mul]; exact Nat.le_self_pow (by decide) _)
  have ht₁ : Y^4*R^2 ≤ U := by
    have h : Y^4*R^2 ≤ Q^2/(1*R^3) := by
      rw [Nat.le_div_iff_mul_le (by positivity),one_mul,mul_assoc,← pow_add]
      exact hY.trans hl
    exact h.trans (Nat.le_succ _)
  have ht₂ : 4*R*Y^2 ≤ N := by
    rw [mul_assoc,mul_comm R]
    have h : Y^2*R ≤ Y^4*R^5 := Nat.mul_le_mul (Nat.pow_le_pow_right hy (by decide))
      (Nat.le_self_pow (by decide) _)
    exact Nat.mul_le_mul (by decide : 4 ≤ 64) (h.trans (hY.trans hl))
  have ht₃ (t : ℕ) (ht : t < U) : t*R^3 ≤ N := by
    have ht' := width_mul (D := 1) (by decide) hr (mem_range.mpr ht)
    rw [mul_one] at ht'
    unfold N
    omega
  have he := smooth_bound hn hq hh hH hj ht ht' ht₁ ht₂ ht₃
  let f (n : ℕ) := (smoothed H Q N n U T)^2
  have hsub : failures Q K ⊆ range N := by
    classical
    intro n h
    have := mem_range.mp (mem_filter.mp h).1
    exact mem_range.mpr (by unfold N; omega)
  have hv : (2:ℝ)^j * (N * ∑ n ∈ failures Q K, f n) ≤
      (U:ℝ)^2 * (energyC * H^2 * Q^12) := by
    apply le_trans _ (he.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)) (by positivity)
  have hg (n : ℕ) (hn' : n ∈ failures Q K) :
      (U:ℝ)^2*H^2*Q^8 ≤ (2*(2^15*(K:ℝ)^8)*E)^2 * f n := by
    have h := smooth_lower hn hh hr hk hy ht' (hc (n+1)) hs hn'
    have h' := pow_le_pow_left₀ (by positivity) h 2
    unfold f U
    linarith only [h']
  have hm := sum_le_sum hg
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hm
  have hp : 0 < H := hH ▸ radius_pos h
  apply exception_algebra (U := (U:ℝ)^2) (H := H) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hn) (by positivity)
    (by unfold energyC constantK; positivity) _ hv
  exact hm

end
end Smooth

namespace Smooth
open Finset Wave Local Sift
noncomputable section

theorem precision_le {j : ℕ} (hj : 12 ≤ j) :
    120*(j+11)+1 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

theorem size_params {w K E h : ℕ} (hw : 128 ≤ w) (hk : K = 2^w) (he : E ≤ K)
    (hh : 30000000*w ≤ h) :
    let Y := K^133652480
    let R := K^1344
    32*(2^15*K^8)*E*Y^3*R^3 ≤ radius h ∧ Y^4*R^5 ≤ radius h := by
  have hk' : 2^128 ≤ K := hk ▸ Nat.pow_le_pow_right (by decide) hw
  have h₁ : 32*(2^15*K^8)*E ≤ K^10 := by
    have h₂ : 32*2^15 ≤ K := (by decide : 32*2^15 ≤ 2^128).trans hk'
    rw [← mul_assoc]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₂) he)
    exact le_of_eq (by ring)
  have h₂ : K^630000000 ≤ radius h := by
    rw [hk,← pow_mul,radius]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < K := hk ▸ by positivity
  dsimp only
  constructor
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact (Nat.pow_le_pow_right hp (by decide)).trans h₂
  · rw [← pow_mul,← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right hp (by decide)).trans h₂

theorem scaled_bound {Q K E : ℕ} (hk : 2^128 ≤ K) (he : E ≤ K)
    (h : (K:ℝ)^64 * (failures Q K).card ≤ (2*(2^15*(K:ℝ)^8)*E)^2 * energyC * Q^2) :
    2*K*(failures Q K).card ≤ Q^2 := by
  have hk' : (2:ℝ)^128 ≤ K := by exact_mod_cast hk
  have hc : energyC ≤ K := by unfold energyC constantK; norm_num at hk' ⊢; linarith
  have hg : 2*(2^15*(K:ℝ)^8)*E ≤ (K:ℝ)^10 := by
    have h₁ : (2:ℝ)*2^15 ≤ K := by linarith
    rw [← mul_assoc]
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (show (E:ℝ) ≤ K by exact_mod_cast he) (by positivity) (by positivity))
    exact le_of_eq (by ring)
  have ht := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hg 2) hc
      (by unfold energyC constantK; positivity) (by positivity)) (sq_nonneg _))
  rw [← pow_mul,← pow_succ] at ht
  have hs : K^64 * (failures Q K).card ≤ K^21 * Q^2 := by exact_mod_cast ht
  have hp : 2 ≤ K := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < K^21)
  apply le_trans _ hs
  rw [← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
  rw [← pow_succ,← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)


theorem boost_start {Q K : ℕ} (hk : 64 ≤ K) (he : 2*K*(failures Q K).card ≤ Q^2) :
    K*(bad (Q^2)).card ≤ Q^2 := by
  classical
  have hs : bad (Q^2) ⊆ range (32*(Q/K)^2) ∪ failures Q K := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    by_cases e : n < 32*(Q/K)^2
    · exact mem_union_left _ (mem_range.mpr e)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,le_of_not_gt e,h⟩)
  have h₁ := (card_le_card hs).trans (card_union_le ..)
  rw [card_range] at h₁
  have h₂ := Nat.pow_le_pow_left (Nat.div_mul_le_self Q K) 2
  rw [mul_pow] at h₂
  linarith only [he,h₂,Nat.mul_le_mul_left K h₁,Nat.mul_le_mul_right (K*(Q/K)^2) hk]

theorem boosted_scale {h j : ℕ} (hj : 12 ≤ j) (hh : 30000000*2^j ≤ h) :
    cutoff j * (bad ((radius h)^4)).card ≤ (radius h)^4 := by
  let w := 2^j
  let K := cutoff j
  let E := 2^(120*(j+11)+1)
  let H := radius h
  let Q := H^2
  have hw : 128 ≤ w := by have := precision_le hj; unfold w; omega
  have hK : 2^128 ≤ K := Nat.pow_le_pow_right (by decide) hw
  have hE : E ≤ K := Nat.pow_le_pow_right (by decide) (precision_le hj)
  have hQ : 1 < Q := one_lt_pow₀ (show 1 < H by
    have := radius_big h; unfold H; unfold w at hw; omega) (by decide)
  have hr : radius (64*w) = K^1344 := by
    change 2^(21*(64*w)) = (2^w)^1344
    rw [← pow_mul,show 21*(64*w) = w*1344 by omega]
  have hZ : cutoff (j+11) = K^2048 := by
    unfold cutoff K
    rw [cutoff,pow_add,← pow_mul]
    rfl
  obtain ⟨T,ht,ht',hc⟩ := short_positive (j+11)
  rw [hZ] at ht ht'
  rw [← pow_mul] at ht'
  have hT : Icc 1 (radius (64*w)) ⊆ T := by
    rw [hr]
    exact Subset.trans (Icc_subset_Icc le_rfl (Nat.pow_le_pow_right (by omega) (by decide))) ht
  obtain ⟨h₁,h₂⟩ := size_params hw (show K = 2^w by rfl) hE hh
  rw [← hr] at h₁ h₂
  have he : ∀ n, 1 ≤ E * ∑ d ∈ T, b n d := by
    intro n
    unfold E
    push_cast
    exact hc n
  have h₃ := smooth_exception hQ rfl (show H = radius h by rfl) (show 64*w ≤ 2*h+1 by
    unfold w; omega) (show 16 ≤ K by omega) hT ht' he h₁ (by positivity) h₂
  rw [mul_comm 64,pow_mul,show (2:ℝ)^w = K by unfold K cutoff w; push_cast; rfl] at h₃
  have h₄ := boost_start (show 64 ≤ K by omega) (scaled_bound hK hE h₃)
  unfold Q H at h₄
  rw [← pow_mul] at h₄
  exact h₄


theorem scale_pow (h : ℕ) : (radius h)^4 = 2^(84*h) := by
  rw [radius,← pow_mul,show 21*h*4 = 84*h by omega]

theorem power_ineq {B X w m : ℕ} (hm : m = 10080000000) (hw : 168 ≤ w)
    (hb : 2^w * B ≤ 2^84 * X) (hx : X ≤ 2^(5040000000*w)) :
    B^(m) ≤ X^(m-1) := by
  by_cases h₀ : X = 0
  · rw [h₀,mul_zero] at hb
    have he := Nat.eq_zero_of_le_zero hb
    have : B = 0 := (mul_eq_zero.mp he).resolve_left (by positivity)
    rw [this,zero_pow (by omega)]
    omega
  have h₁ : 2^(w-84)*B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^84)
    rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  have h₂ := Nat.pow_le_pow_left h₁ m
  rw [mul_pow,← pow_mul] at h₂
  have h₃ : X ≤ 2^((w-84)*m) := hx.trans
    (Nat.pow_le_pow_right (by decide) (by rw [hm]; omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h₀)
  apply le_trans (Nat.mul_le_mul_right _ h₃)
  exact h₂.trans_eq (by conv_lhs => rw [show m = (m-1)+1 by omega,pow_succ'])

theorem power_saving :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^10080000000 ≤ X^10079999999 := by
  refine ⟨(radius (30000000*2^12))^4,?_⟩
  intro X hX
  have ht (h : ℕ) : h ≤ (radius h)^4 :=
    (radius_big h).le.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h,h₁,h₂,h₃⟩ := greedy_step _ ht hX
  have hu (j : ℕ) : j ≤ 30000000*2^j :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨j,hj,hl,hh⟩ := greedy_step _ hu (h₁.trans (Nat.le_succ h))
  have he := (Nat.mul_le_mul_left (cutoff j) (card_le_card (shrink_bad h₃.le))).trans
    (boosted_scale hj hl)
  have hv : 168 ≤ 2^j := by have := precision_le hj; omega
  apply power_ineq (m := 10080000000) rfl hv
  · apply le_trans he
    rw [radius_next,mul_pow,← pow_mul, show 21*4=84 by decide]
    exact Nat.mul_le_mul_left _ h₂
  · apply le_trans h₃.le
    rw [scale_pow]
    rw [pow_succ] at hh
    exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Smooth


namespace DivSum

theorem pell_norm {d r u w : ℕ} (ho : d%2 = 1) (hc : d.Coprime r)
    (he : d*r+u^2=2*w^2) : d%8 = 1 ∨ d%8 = 7 := by
  induction d using Nat.strong_induction_on generalizing u w with
  | h d ih =>
    by_cases ha : Allowed d 7
    · exact no_35 ha (by omega)
    unfold Allowed at ha
    push Not at ha
    obtain ⟨p,hp,hd,h₁,h₂⟩ := ha
    have hop := odd_dvd ho hd
    have hp' : Fact p.Prime := ⟨hp⟩
    have hn : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff (by omega)]
      tauto
    have he' := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast at he'
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add] at he'
    have hw : (w : ZMod p) = 0 := by
      by_contra hw
      apply hn
      refine ⟨(u : ZMod p)/w, ?_⟩
      field_simp
      linear_combination -he'
    have hu : (u : ZMod p) = 0 := by simpa [hw] using he'
    obtain ⟨a,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hu
    obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hw
    have hd' : p^2 ∣ d*r := by
      apply (Nat.dvd_add_iff_left (show p^2 ∣ (p*a)^2 by rw [mul_pow]; exact dvd_mul_right ..)).mpr
      rw [he,mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    obtain ⟨k,rfl⟩ := ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right hd'
    have hk := odd_dvd ho (show k ∣ p^2*k from dvd_mul_left ..)
    have hlt : k < p^2*k := by
      simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)) (show 0 < k by omega)
    have hh := ih k hlt hk hc.coprime_mul_left (u := a) (w := b) (by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      linear_combination he)
    have hs : p^2%8=1 := by have := square_cases p; omega
    rwa [Nat.mul_mod,hs,one_mul,Nat.mod_mod]


theorem pell_eight {u v t : ℕ} (he : u^2+v^2 = 8*t^2+1) (hv : v%2 = 0) : 8 ∣ v := by
  have h₁ := square_cases u
  have h₂ := square_cases v
  by_contra hn
  have hm : v%8=4 := by omega
  have hc : (v+1).Coprime (v-1) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have hd₂ : p ∣ 2 := by
      convert Nat.dvd_sub hd hd' using 1
      omega
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd₂
    subst p
    omega
  have h : (v+1)*(v-1)+u^2=2*(2*t)^2 := by
    have h₃ : v-1+1=v := by omega
    nlinarith
  have := pell_norm (by omega) hc h
  omega

def bright (z : Pt) := (8:ℤ) ∣ z.1 ∨ (8:ℤ) ∣ z.2

def lights (m : ℕ) := {z ∈ reps 1 m | bright z}

theorem pell_lights (t : ℕ) : lights (8*t^2+1) = reps 1 (8*t^2+1) := by
  ext z
  refine ⟨fun h => h.1, fun hz => ⟨hz,?_⟩⟩
  have h := quad_nat hz
  rw [one_mul] at h
  have := square_cases z.1.natAbs
  have := square_cases z.2.natAbs
  by_cases he : z.2.natAbs%2 = 0
  · exact .inr (Int.natCast_dvd.mpr (pell_eight h he))
  · rw [add_comm] at h
    exact .inl (Int.natCast_dvd.mpr (pell_eight h (by omega)))


theorem lights_size {m : ℕ} (hm : m%2 = 1) :
    (lights m).ncard = 2*(oriented m).ncard := by
  let s := Prod.swap '' oriented m
  have he : s = {z ∈ reps 1 m | (8:ℤ) ∣ z.1} := by
    ext z
    have h : z.swap ∈ reps 1 m ↔ z ∈ reps 1 m := by
      simp [reps,quad,add_comm]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h.mp hw.1,hw.2⟩
    · rintro ⟨hz,hw⟩
      exact ⟨z.swap,⟨h.mpr hz,hw⟩,rfl⟩
  have hd : Disjoint s (oriented m) := by
    rw [he,Set.disjoint_left]
    rintro z ⟨hz,hu⟩ ⟨_,hv⟩
    have h := quad_nat hz
    have hu' := (Int.natCast_dvd (m := 8)).mp hu
    have hv' := (Int.natCast_dvd (m := 8)).mp hv
    have h₁ := square_cases z.1.natAbs
    have h₂ := square_cases z.2.natAbs
    omega
  have hs : lights m = s ∪ oriented m := by
    rw [he]
    ext z
    simp [lights,oriented,bright,and_or_left]
  have hf : (oriented m).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  rw [hs,Set.ncard_union_eq hd (hf.image _) hf, two_mul]
  unfold s
  rw [Set.ncard_image_of_injective _ Prod.swap_injective]

theorem oriented_full (t : ℕ) :
    ((oriented (8*t^2+1)).ncard : ℤ) = 2*sigma 1 (8*t^2+1) := by
  have h := lights_size (show (8*t^2+1)%2=1 by omega)
  rw [pell_lights] at h
  have he := formula (.inl rfl) (show (8*t^2+1)%2=1 by omega)
  simp only [g, if_true] at he
  omega


theorem mod_five_pair {m : ℕ} (hm : m%8 = 5) {z : Pt} (hz : z ∈ reps 1 m) :
    (z.1%2=1 ∧ z.2%4=2) ∨ (z.2%2=1 ∧ z.1%4=2) := by
  obtain ⟨d,_,h⟩ := odd_swap hm hz
  cases d
  · exact .inl h
  · exact .inr h

theorem toggle {p m : ℕ} (hp : p%8 = 5) (hm : m%8 = 5) {a b : ℤ}
    (he : (a,b) ∈ reps 1 p) {z : Pt} (hz : z ∈ reps 1 m) :
    bright (act 1 a b z) ↔ ¬bright (act 1 a (-b) z) := by
  have h₁ := mod_five_pair hp he
  have h₂ := mod_five_pair hm hz
  have hmul {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
    rw [Int.mul_emod,ha,hb]
    decide
  have hmul' {a b : ℤ} (ha : a%4=2) (hb : b%4=2) : a*b%2=0 := by
    rw [Int.mul_emod,show a%2=0 by omega,zero_mul]; decide
  have hmul'' {a b : ℤ} (ha : a%4=2) (hb : b%2=1) : a*b%4=2 := by
    rw [mul_comm]; exact mod_four hb ha
  simp only [bright,act,Nat.cast_one,one_mul,neg_mul] at *
  rcases h₁ with ⟨ha,hb⟩|⟨hb,ha⟩ <;> rcases h₂ with ⟨hu,hv⟩|⟨hv,hu⟩
  · have := hmul ha hu
    have := hmul' hb hv
    have := mod_four ha hv
    have := hmul'' hb hu
    omega
  · have := hmul ha hv
    have := hmul' hb hu
    have := mod_four ha hu
    have := hmul'' hb hv
    omega
  · have := hmul hb hu
    have := hmul' ha hv
    have := mod_four hb hv
    have := hmul'' ha hu
    omega
  · have := hmul hb hv
    have := hmul' ha hu
    have := mod_four hb hu
    have := hmul'' ha hv
    omega


theorem light_common {p m : ℕ} (hp : p.Prime) (ho : p%2=1) :
    ({z ∈ reps 1 (p*m) | common p z} ∩ {z | bright z}).ncard =
      if p ∣ m then (lights (m/p)).ncard else 0 := by
  have hp' : (p:ℤ) ≠ 0 := by have := hp.pos; positivity
  have hc : Nat.Coprime 8 p := by
    exact (show Nat.Coprime 2 p from Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
  have hb (v : ℤ) : (8:ℤ) ∣ p*v ↔ (8:ℤ) ∣ v := by
    rw [show (8:ℤ) = ((8:ℕ):ℤ) by rfl, Int.natCast_dvd,Int.natAbs_mul,
      Int.natAbs_natCast,hc.dvd_mul_left,Int.natCast_dvd]
  have hb' (z : Pt) : bright (scale p z) ↔ bright z := by simp only [bright,scale,hb]
  have h (z : Pt) : scale p z ∈ reps 1 (p*m) ↔ (p:ℤ)*quad 1 z = m := by
    change ((p:ℤ)*z.1)^2 + (↑(1:ℕ):ℤ)*((p:ℤ)*z.2)^2 = ↑(p*m) ↔ _
    rw [Nat.cast_mul,show ((p:ℤ)*z.1)^2+(↑(1:ℕ):ℤ)*((p:ℤ)*z.2)^2 = p*(p*quad 1 z)
      by unfold quad; ring]
    exact mul_right_inj' hp'
  split
  · rename_i hd
    have h₁ (w : Pt) : scale p w ∈ reps 1 (p*m) ↔ w ∈ reps 1 (m/p) := by
      rw [h]
      change (p:ℤ)*quad 1 w = m ↔ quad 1 w = ↑(m/p)
      have he : (p:ℤ)*↑(m/p:ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [← mul_right_inj' hp' (b := quad 1 w) (c := ↑(m/p:ℕ)),he]
    have he : {z ∈ reps 1 (p*m) | common p z} ∩ {z | bright z} = scale p '' lights (m/p) := by
      ext z
      constructor
      · rintro ⟨⟨hz,⟨u,hu⟩,⟨v,hv⟩⟩,hs⟩
        have he : scale p (u,v) = z := Prod.ext hu.symm hv.symm
        exact ⟨_,⟨(h₁ (u,v)).mp (by rwa [he]),(hb' (u,v)).mp (by rw [he]; exact hs)⟩,he⟩
      · rintro ⟨w,⟨hw,hs⟩,rfl⟩
        exact ⟨⟨(h₁ w).mpr hw,dvd_mul_right ..,dvd_mul_right ..⟩,(hb' w).mpr hs⟩
    rw [he,Set.ncard_image_of_injective _ (scale_inj hp.pos)]
  · rename_i hd
    have he := common_size (c := 1) (m := m) hp
    rw [if_neg hd,Set.ncard_eq_zero ((reps_fin (by decide) _).subset (fun _ h => h.1))] at he
    simp [he]


theorem lights_rec {p m : ℕ} (hp : p.Prime) (hp₅ : p%8=5) (hm : m%8=5) :
    (lights (p*m)).ncard + (if p ∣ m then (lights (m/p)).ncard else 0) = g 1 m := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,hp₅])
  let L := {z | bright z}
  let A (v : ℤ) := reps 1 m ∩ act 1 a v ⁻¹' L
  have hf (v) : (A v).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  have hd : Disjoint (A b) (A (-b)) := by
    rw [Set.disjoint_left]
    exact fun _ hu hv => (toggle hp₅ hm he hu.1).mp hu.2 hv.2
  have hu : A b ∪ A (-b) = reps 1 m := by
    ext z
    refine ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun hz => ?_⟩
    by_cases h : bright (act 1 a (-b) z)
    · exact .inr ⟨hz,h⟩
    · exact .inl ⟨hz,(toggle hp₅ hm he hz).mpr h⟩
  have h := Set.ncard_union_add_ncard_inter (act 1 a b '' A b)
    (act 1 a (-b) '' A (-b)) ((hf b).image _) ((hf (-b)).image _)
  rw [Set.ncard_image_of_injective _ (act_inj hp.pos he),
    Set.ncard_image_of_injective _ (act_inj hp.pos (by rwa [neg_sq] :
      a^2+↑(1:ℕ)*(-b)^2 = (p:ℤ))),← Set.ncard_union_eq hd (hf _) (hf _), hu] at h
  unfold A at h
  rw [Set.image_inter_preimage, Set.image_inter_preimage,
    ← Set.union_inter_distrib_right,← Set.inter_inter_distrib_right,
    split_union hp he ha,split_inter hp (by omega) he ha,light_common hp (by omega)] at h
  exact h

theorem oriented_rec {p m : ℕ} (hp : p.Prime) (hp₅ : p%8=5) (hm : m%8=5) :
    ((oriented (p*m)).ncard:ℤ) + (if p ∣ m then ((oriented (m/p)).ncard:ℤ) else 0)
      = 2*sigma 1 m := by
  have ho : (p*m)%2=1 := by rw [Nat.mul_mod,show p%2=1 by omega,show m%2=1 by omega]
  have h := lights_rec hp hp₅ hm
  have hh := formula (.inl rfl) (show m%2=1 by omega)
  rw [if_pos rfl] at hh
  rw [lights_size ho] at h
  split
  · rename_i hd
    rw [if_pos hd,lights_size (odd_dvd (by omega : m%2=1) (Nat.div_dvd_of_dvd hd))] at h
    omega
  · rename_i hd
    rw [if_neg hd] at h
    omega


theorem oriented_sharp {m : ℕ} (hm : m%8=1) :
    |((oriented m).ncard:ℤ) - sigma 1 m| ≤ sigma 2 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have ho : m%2=1 := by omega
    by_cases hf : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%8=5
    · obtain ⟨p,hp,⟨a,rfl⟩,hp₅⟩ := hf
      have ha : a%8 = 5 := by rw [Nat.mul_mod,hp₅] at hm; omega
      have h₁ := oriented_rec hp hp₅ ha
      have h₂ := sigma_rec hp (by omega) (show a%2=1 by omega) 1
      have h₃ := sigma_rec hp (by omega) (show a%2=1 by omega) 2
      simp [chi,valid,hp₅] at h₂ h₃
      by_cases hd : p ∣ a
      · simp only [if_pos hd] at h₁ h₂ h₃
        have hlt : a < p*a := by nlinarith [hp.two_le,show 0 < a by omega]
        have he : a/p%8=1 := by
          have hh : p*(a/p)%8=5 := by rw [Nat.mul_div_cancel' hd,ha]
          rw [Nat.mul_mod,hp₅] at hh
          omega
        have hh := ih _ (lt_of_le_of_lt (Nat.div_le_self ..) hlt) he
        rw [abs_le] at hh ⊢
        omega
      · simp only [if_neg hd] at h₁ h₂ h₃
        rw [abs_le]
        omega
    · push Not at hf
      have h₁ := compare_sigma ho hf
      have h₂ := lights_size ho
      have h₃ := Set.ncard_le_ncard (show lights m ⊆ reps 1 m from fun _ h => h.1)
        (reps_fin (by decide) _)
      have h₄ := formula (.inl rfl) ho
      simp only [g,if_true] at h₄
      rw [abs_le]
      omega

end DivSum

namespace DivSum

def marks (N : ℕ) := (Prod.mk true '' reps 2 N) ∪ (Prod.mk false '' oriented N)

def rows (m : ℕ) := {y : ℕ | ∃ t : ℕ, y*(y+1)/2 + t^2 = m ∨ y*(y+1)/2 + 8*t^2 = m}

def label (k : Bool × Pt) := (k.2.1.natAbs/2, decide (0 ≤ k.2.1),
  if k.2.2 = 0 then k.1 else decide (0 ≤ k.2.2))

theorem mark_true {N : ℕ} {z : Pt} : (true,z) ∈ marks N ↔ z ∈ reps 2 N := by
  simp [marks]

theorem mark_false {N : ℕ} {z : Pt} : (false,z) ∈ marks N ↔ z ∈ oriented N := by
  simp [marks]

theorem marks_size (N : ℕ) : (marks N).ncard = g 2 N + (oriented N).ncard := by
  have hd : Disjoint (Prod.mk true '' reps 2 N) (Prod.mk false '' oriented N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
    simp at h
  have hf : (oriented N).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  rw [marks,Set.ncard_union_eq hd ((reps_fin (by decide) N).image _) (hf.image _),
    Set.ncard_image_of_injective _ (by simp [Function.Injective]),
    Set.ncard_image_of_injective _ (by simp [Function.Injective])]
  rfl

theorem tri_sq (y : ℕ) : (2*y+1)^2 = 8*(y*(y+1)/2)+1 := by
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  nlinarith

theorem label_mem {m : ℕ} {k : Bool × Pt} (hk : k ∈ marks (8*m+1)) :
    (label k).1 ∈ rows m ∧ k.2.1.natAbs%2=1 := by
  rcases k with ⟨b,z⟩
  change z.1.natAbs/2 ∈ rows m ∧ z.1.natAbs%2=1
  have hu := square_cases z.1.natAbs
  have hv := square_cases z.2.natAbs
  have hh := tri_sq (z.1.natAbs/2)
  cases b
  · obtain ⟨hz,hz'⟩ := mark_false.mp hk
    have h := quad_nat hz
    obtain ⟨t,ht⟩ := (Int.natCast_dvd (m := 8)).mp hz'
    rw [ht,mul_pow,one_mul] at h
    norm_num at h
    rw [show 2*(z.1.natAbs/2)+1 = z.1.natAbs by omega] at hh
    exact ⟨⟨t,.inr (by omega)⟩,by omega⟩
  · have h := quad_nat (mark_true.mp hk)
    have h₂ : z.2.natAbs = 2*(z.2.natAbs/2) := by omega
    rw [h₂,mul_pow] at h
    norm_num at h
    rw [show 2*(z.1.natAbs/2)+1 = z.1.natAbs by omega] at hh
    exact ⟨⟨_,.inl (show _ + (z.2.natAbs/2)^2 = _ by omega)⟩,by omega⟩


theorem label_same {m c : ℕ} (hc : 0 < c) {z w : Pt} {b : Bool}
    (hz : z ∈ reps c m) (hw : w ∈ reps c m) (hu : z.1.natAbs=w.1.natAbs)
    (he : label (b,z) = label (b,w)) : z=w := by
  have hz' := quad_nat hz
  have hw' := quad_nat hw
  rw [hu] at hz'
  have h := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel (hz'.trans hw'.symm)))
  simp only [label,Prod.mk.injEq,decide_eq_decide] at he
  apply Prod.ext
  · omega
  · by_cases h₁ : z.2 = 0
    · omega
    have h₂ : w.2 ≠ 0 := by omega
    rw [if_neg h₁,if_neg h₂,decide_eq_decide] at he
    omega

theorem label_cross {m : ℕ} {z w : Pt}
    (hz : z ∈ reps 2 m) (hw : w ∈ reps 1 m) (hu : z.1.natAbs=w.1.natAbs)
    (he : label (true,z) = label (false,w)) : False := by
  have hz' := quad_nat hz
  have hw' := quad_nat hw
  rw [hu] at hz'
  have h₁ : w.2 = 0 := by
    by_contra hn
    apply sq_ne_eight (show 0 < 2*w.2.natAbs by omega) z.2.natAbs
    rw [mul_pow]
    norm_num
    omega
  rw [h₁] at hw'
  simp at hw'
  have h₂ : z.2 = 0 := by
    have hh : z.2.natAbs^2 = 0 := by omega
    simpa using hh
  simp [label,h₁,h₂] at he

theorem label_inj (m : ℕ) : Set.InjOn label (marks (8*m+1)) := by
  rintro ⟨a,z⟩ hz ⟨b,w⟩ hw he
  have h₁ : z.1.natAbs%2=1 := (label_mem hz).2
  have h₂ : w.1.natAbs%2=1 := (label_mem hw).2
  have h₃ : z.1.natAbs/2=w.1.natAbs/2 := congrArg Prod.fst he
  have hu : z.1.natAbs=w.1.natAbs := by omega
  cases a <;> cases b
  · exact congrArg (Prod.mk false) (label_same (by decide) (mark_false.mp hz).1
      (mark_false.mp hw).1 hu he)
  · exact (label_cross (mark_true.mp hw) (mark_false.mp hz).1 hu.symm he.symm).elim
  · exact (label_cross (mark_true.mp hz) (mark_false.mp hw).1 hu he).elim
  · exact congrArg (Prod.mk true) (label_same (by decide) (mark_true.mp hz) (mark_true.mp hw) hu he)


def plusminus (b : Bool) (u : ℕ) : ℤ := if b then u else -(u:ℤ)

theorem plusminus_spec (b : Bool) (u : ℕ) (hu : 0<u) :
    (plusminus b u).natAbs = u ∧ decide (0 ≤ plusminus b u) = b ∧ plusminus b u ≠ 0 := by
  cases b <;> simp [plusminus,hu.ne']

theorem quad_iff {c m : ℕ} {z : Pt} :
    z ∈ reps c m ↔ z.1.natAbs^2+c*z.2.natAbs^2=m := by
  refine ⟨quad_nat, fun h => ?_⟩
  zify at h
  rw [sq_abs,sq_abs] at h
  exact h

theorem label_hit {m y : ℕ} (hy : y ∈ rows m) (a b : Bool) :
    (y,a,b) ∈ label '' marks (8*m+1) := by
  obtain ⟨t,ht⟩ := hy
  obtain ⟨hu,hs,_⟩ := plusminus_spec a (2*y+1) (by omega)
  have he := tri_sq y
  have hdiv : (2*y+1)/2 = y := by omega
  by_cases h : t=0
  · subst t
    have h₀ : y*(y+1)/2=m := by simpa using ht
    refine ⟨(b,plusminus a (2*y+1),0),?_,by simp [label,hu,hdiv,hs]⟩
    cases b
    · apply mark_false.mpr
      exact ⟨quad_iff.mpr (by simp [hu,he,h₀]),dvd_zero _⟩
    · exact mark_true.mpr (quad_iff.mpr (by simp [hu,he,h₀]))
  rcases ht with ht|ht
  · obtain ⟨hv,hb,hz⟩ := plusminus_spec b (2*t) (by omega)
    refine ⟨(true,plusminus a (2*y+1),plusminus b (2*t)),mark_true.mpr (quad_iff.mpr ?_),
      by simp [label,hu,hdiv,hs,hz,hb]⟩
    simp only [hu,hv,he]
    nlinarith
  · obtain ⟨hv,hb,hz⟩ := plusminus_spec b (8*t) (by omega)
    refine ⟨(false,plusminus a (2*y+1),plusminus b (8*t)),mark_false.mpr ⟨quad_iff.mpr ?_,?_⟩,
      by simp [label,hu,hdiv,hs,hz,hb]⟩
    · simp only [hu,hv,he]
      nlinarith
    · exact (Int.natCast_dvd (m := 8)).mpr ⟨_,hv⟩

theorem rows_formula (m : ℕ) :
    2*sigma 2 (8*m+1) + ((oriented (8*m+1)).ncard:ℤ) = 4*((rows m).ncard:ℤ) := by
  have h : label '' marks (8*m+1) = rows m ×ˢ Set.univ := by
    ext ⟨y,a,b⟩
    constructor
    · rintro ⟨k,hk,he⟩
      rw [← he]
      exact ⟨(label_mem hk).1,Set.mem_univ _⟩
    · exact fun hy => label_hit hy.1 a b
  have hc := congrArg Set.ncard h
  rw [Set.InjOn.ncard_image (label_inj _),marks_size,Set.ncard_prod,Set.ncard_univ,
    Nat.card_eq_fintype_card,show Fintype.card (Bool × Bool) = 4 by decide] at hc
  have := twice_sigma (by omega : (8*m+1)%2=1)
  omega


open Finset

def atX (n x : ℕ) := {y | P n x y}

theorem atX_fin (n x : ℕ) : (atX n x).Finite := by
  exact Set.Finite.preimage (f := Prod.mk x) (Function.Injective.injOn
    (by simp [Function.Injective])) (finitePairs n)

theorem atX_card (n x : ℕ) :
    (atX n x).ncard = {p ∈ (finitePairs n).toFinset | p.1=x}.card := by
  have h : Prod.mk x '' atX n x = ↑{p ∈ (finitePairs n).toFinset | p.1=x} := by
    ext ⟨u,v⟩
    simp [atX,eq_comm,and_comm]
    grind
  rw [← Set.ncard_image_of_injective (atX n x) (show Function.Injective (Prod.mk x : ℕ → ℕ × ℕ)
    by simp [Function.Injective]),h,Set.ncard_coe_finset]

theorem sum_atX (n : ℕ) (s : Finset ℕ) : ∑ x ∈ s, (atX n x).ncard ≤ a n := by
  simp_rw [atX_card]
  rw [sum_card_fiberwise_eq_card_filter]
  apply (card_filter_le _ _).trans
  exact le_of_eq (Set.ncard_eq_toFinset_card _ _).symm

open scoped Classical in
theorem rows_atX {n x : ℕ} (hx : x^4 < n) :
    (rows (n-x^4)).ncard = (atX n x).ncard +
      (if 0 ∈ rows (n-x^4) then 1 else 0) := by
  have he : ∀ y, y ∈ atX n x ↔ 0 < y ∧ y ∈ rows (n-x^4) := by
    intro y
    simp only [atX,P,rows,Set.mem_ofPred_eq]
    apply and_congr_right
    intro _
    exact exists_congr fun z => by omega
  split
  · rename_i h
    have hh : rows (n-x^4) = insert 0 (atX n x) := by
      ext y
      rw [Set.mem_insert_iff,he]
      by_cases hy : y=0
      · simp [hy,h]
      · simp [hy,Nat.pos_of_ne_zero hy]
    rw [hh,Set.ncard_insert_of_notMem (by simp [he]) (atX_fin _ _)]
  · rename_i h
    have hh : rows (n-x^4) = atX n x := by
      ext y
      rw [he]
      exact ⟨fun hy => ⟨Nat.pos_of_ne_zero (by rintro rfl; contradiction),hy⟩,And.right⟩
    simp [hh]


theorem atX_lower {n x : ℕ} (hx : x^4 < n) :
    sigma 1 (res n x) + sigma 2 (res n x) ≤ 4*((atX n x).ncard:ℤ) +
      if n-x^4 = 8*((n-x^4)/8).sqrt^2 then 4 else 0 := by
  unfold res
  have hh := rows_formula (n-x^4)
  have hc := rows_atX hx
  have hs := oriented_sharp (by omega : (8*(n-x^4)+1)%8=1)
  rw [abs_le] at hs
  split
  · split at hc <;> omega
  · rename_i h
    split at hc
    · rename_i h₀
      obtain ⟨t,ht⟩ := h₀
      simp only [zero_mul,Nat.zero_div,zero_add] at ht
      rcases ht with ht|ht
      · have he : ((oriented (8*(n-x^4)+1)).ncard:ℤ)=2*sigma 1 (8*(n-x^4)+1) :=
          by rw [← ht]; exact oriented_full t
        have hpos : 0<t := by by_contra! h'; rw [show t=0 by omega] at ht; simp at ht; omega
        have hx' : 0 < (atX n x).ncard :=
          (Set.ncard_pos (atX_fin n x)).mpr (square_pair hpos (by omega))
        omega
      · exfalso
        apply h
        rw [← ht,Nat.mul_div_cancel_left _ (by decide),
          (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self t)
            (by decide)⟩ : t = (t^2).sqrt).symm]
    · omega

theorem atX_upper {n x : ℕ} (hx : x^4 < n) :
    4*((atX n x).ncard:ℤ) ≤ sigma 1 (res n x) + 3*sigma 2 (res n x) := by
  unfold res
  have hh := rows_formula (n-x^4)
  have hc := rows_atX hx
  have hs := oriented_sharp (by omega : (8*(n-x^4)+1)%8=1)
  rw [abs_le] at hs
  split at hc <;> omega


theorem mass_bound (n : ℕ) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    (∑ x ∈ s, (sigma 1 (res n x) + sigma 2 (res n x))) ≤ 4*(a n:ℤ) := by
  have h : (∑ x ∈ s, (sigma 1 (res n x) + sigma 2 (res n x))) ≤
      ∑ x ∈ s, 4*((atX n x).ncard:ℤ) := by
    refine sum_le_sum fun x hx => ?_
    have hh := atX_lower (hs x hx).1
    rwa [if_neg ((hs x hx).2 _),add_zero] at hh
  rw [← mul_sum,← Nat.cast_sum] at h
  have := sum_atX n s
  omega

theorem score_bound (n : ℕ) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    2*score n s + ∑ x ∈ s, middle (res n x) ≤ 2*(a n:ℤ) := by
  have h := mass_bound n hs
  have he (x : ℕ) : sigma 1 (res n x) + sigma 2 (res n x) =
      2*(2*low (res n x)+middle (res n x)) := by
    rw [sigma_both (by unfold res; omega),fold (by unfold res; omega)]
  simp_rw [he] at h
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  rw [score_eq (fun _ h => (hs _ h).1)]
  omega

theorem via_sharp {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x)
    (he : 2 ≤ score n s) : GoalAt n := by
  by_contra h
  have h₁ := score_bound n hs
  have h₂ := middle_bound h (fun x hx => (hs x hx).1)
  exact h ⟨fun _ => by omega,fun _ => by omega⟩

theorem solve_sharp (hs : ∀ n : ℕ, 1000000 < n → 2 ≤ score n (pool n)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  · exact via_sharp (fun _ h => pool_spec.mp h) (hs n h)

end DivSum

namespace DivSum

theorem rec_dbl {p m : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1) (c : ℕ) :
    sigma c (p*(p*m)) + chi c p * sigma c m = (1+chi c p)*sigma c (p*m) := by
  have ha : (p*m)%2=1 := by rw [Nat.mul_mod,ho,hm]
  simpa only [if_pos (dvd_mul_right p m),Nat.mul_div_cancel_left _ hp.pos]
    using sigma_rec hp ho ha c

theorem sigma_at_fourth {p m : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1) (c : ℕ) :
    sigma c (p^4*m) = if valid c p then
      5*sigma c m - 4*(if p ∣ m then sigma c (m/p) else 0) else sigma c m := by
  have h₁ : (p*m)%2=1 := by rw [Nat.mul_mod,ho,hm]
  have h₂ : (p*(p*m))%2=1 := by rw [Nat.mul_mod,ho,h₁]
  have ha := sigma_rec hp ho hm c
  have hb := rec_dbl hp ho hm c
  have hc := rec_dbl hp ho h₁ c
  have hd := rec_dbl hp ho h₂ c
  rw [show p^4*m = p*(p*(p*(p*m))) by ring]
  by_cases h : valid c p
  · simp only [chi,if_pos h] at *
    omega
  · simp only [chi,if_neg h] at *
    omega

theorem sigma_fourth_min {p m c : ℕ} (hp : p.Prime) (ho : p%2=1) (hm : m%2=1)
    (hc : c=1 ∨ c=2) (hs : valid c p) (hd : ¬p^2 ∣ m) :
    3*sigma c m ≤ sigma c (p^4*m) := by
  rw [sigma_at_fourth hp ho hm,if_pos hs]
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := h
    have he : ¬p ∣ q := by rw [sq] at hd; exact fun h => hd (mul_dvd_mul_left _ h)
    have hr := sigma_rec hp ho (odd_dvd hm (dvd_mul_left ..)) c
    simp only [chi,if_pos hs,if_neg he] at hr
    rw [Nat.mul_div_cancel_left _ hp.pos]
    omega
  · have := sigma_nonneg hc hm
    omega


theorem sigma_prime {p : ℕ} (hp : p.Prime) (c : ℕ) : sigma c p = 1 + chi c p := by
  unfold sigma
  rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]),Finset.sum_singleton]
  simp [chi,valid]

set_option maxRecDepth 8192 in
theorem sigma_base {r : ℕ} (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) :
    sigma 1 r = 4 := by
  have h {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h₁ : p%8=5) (h₂ : q%8=5)
      (hne : p ≠ q) : sigma 1 (p*q) = 4 := by
    have he := sigma_rec hp (by omega) (by omega : q%2=1) 1
    have hd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    rw [sigma_prime hq] at he
    norm_num [chi,valid,h₁,h₂,hd] at he
    exact he
  rcases hr with rfl|rfl|rfl|rfl
  · exact h (p := 5) (q := 709) (by norm_num) (by norm_num) rfl rfl (by norm_num)
  · exact h (p := 5) (q := 3461) (by norm_num) (by norm_num) rfl rfl (by norm_num)
  · have he := rec_dbl (p := 3) (m := 5*1933) (by norm_num) rfl rfl 1
    change sigma 1 (3*(3*(5*1933))) = 4
    rw [h (p := 5) (q := 1933) (by norm_num) (by norm_num) rfl rfl (by norm_num)] at he
    rw [show chi 1 3 = -1 by decide] at he
    rw [show (1:ℤ) + -1=0 by decide,zero_mul,neg_one_mul] at he
    rw [add_neg_eq_zero] at he
    exact he
  · exact h (p := 509) (q := 797) (by norm_num) (by norm_num) rfl rfl (by norm_num)

theorem base_sq_free {r p : ℕ} (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673)
    (hp : p.Prime) (hc : valid 1 p) : ¬p^2 ∣ r := by
  have h : ∀ j : Fin 638, 1 < j.val → j.val ≠ 3 →
      ¬j.val^2 ∣ 3545 ∧ ¬j.val^2 ∣ 17305 ∧ ¬j.val^2 ∣ 86985 ∧ ¬j.val^2 ∣ 405673 := by
    decide +kernel
  have h₁ : p ≠ 3 := by rintro rfl; exact absurd hc (by decide)
  intro hd
  have h₂ := Nat.le_of_dvd (by omega : 0 < r) hd
  have h₃ : p < 638 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have := h ⟨p,h₃⟩ hp.one_lt h₁
  change ¬p^2 ∣ 3545 ∧ ¬p^2 ∣ 17305 ∧ ¬p^2 ∣ 86985 ∧ ¬p^2 ∣ 405673 at this
  rcases hr with rfl|rfl|rfl|rfl
  · exact this.1 hd
  · exact this.2.1 hd
  · exact this.2.2.1 hd
  · exact this.2.2.2 hd


theorem fourth_prime {p r : ℕ} (hp : p.Prime) (ho : p%2=1) (hr : r.Prime)
    (hr₀ : r%8=1) (hs : p%8 ≠ 7) :
    12 ≤ sigma 1 (p^4*r) + sigma 2 (p^4*r) := by
  have hv : valid 1 p ∨ valid 2 p := by simp [valid]; omega
  have h₁ : sigma 1 r = 2 := by rw [sigma_prime hr]; simp [chi,valid,hr₀]
  have h₂ : sigma 2 r = 2 := by rw [sigma_prime hr]; simp [chi,valid,hr₀]
  rw [sigma_at_fourth hp ho (by omega : r%2=1),sigma_at_fourth hp ho (by omega : r%2=1),h₁,h₂]
  by_cases hd : p ∣ r
  · have h := (Nat.prime_dvd_prime_iff_eq hp hr).mp hd
    subst r
    have ha : sigma 1 1 = 1 := by simp [sigma,chi,valid]
    have hb : sigma 2 1 = 1 := by simp [sigma,chi,valid]
    rw [Nat.div_self hp.pos,ha,hb]
    norm_num [valid,hr₀]
  · simp only [if_neg hd]
    split_ifs <;> norm_num1
    tauto

theorem fourth_unit {p : ℕ} (hp : p.Prime) (ho : p%2=1) (hs : p%8 ≠ 7) :
    6 ≤ sigma 1 (p^4*1) + sigma 2 (p^4*1) := by
  have hv : valid 1 p ∨ valid 2 p := by simp [valid]; omega
  have h₁ : sigma 1 1 = 1 := by simp [sigma,chi,valid]
  have h₂ : sigma 2 1 = 1 := by simp [sigma,chi,valid]
  rw [sigma_at_fourth hp ho (by decide : 1%2=1),sigma_at_fourth hp ho (by decide : 1%2=1),h₁,h₂]
  simp only [if_neg hp.not_dvd_one]
  split_ifs <;> norm_num
  tauto

theorem fourth_double {p r : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hr : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) (hs : valid 1 p) :
    12 ≤ sigma 1 (p^4*r) + sigma 2 (p^4*r) := by
  have hr' : r%2=1 := by omega
  have h₁ := sigma_fourth_min hp ho hr' (.inl rfl) hs (base_sq_free hr hp hs)
  rw [sigma_base hr] at h₁
  have h₂ : (p^4*r)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,ho,hr']
  have := sigma_nonneg (.inr rfl) h₂
  omega


theorem lifted_bound {p d n r x : ℕ} (hp : p.Prime) (hn : ¬GoalAt n)
    (he : 8*n+1=p^4*(8*d+1)) (hr : 8*d+1 = 8*x^4+r) (h₀ : 0<r) :
    sigma 1 (p^4*r)+sigma 2 (p^4*r) ≤ if r=1 then 4 else 8 := by
  rw [hr,mul_add,show p^4*(8*x^4) = 8*(p*x)^4 by ring] at he
  have hh := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by decide : 4 ≠ 0) p)
  have hh' := Nat.le_mul_of_pos_right (p^4) h₀
  have hx : (p*x)^4 < n := by omega
  have ha : a n ≤ 1 := by
    by_contra! h
    exact hn ⟨fun _ => by omega,fun _ => by omega⟩
  have hy : (atX n (p*x)).ncard ≤ 1 := by
    simpa using (sum_atX n {(p*x)}).trans ha
  have hu := atX_lower hx
  rw [show res n (p*x)=p^4*r by unfold res; omega] at hu
  by_cases h : r=1
  · rw [if_pos h]
    split at hu
    · rename_i ht
      let t := ((n-(p*x)^4)/8).sqrt
      have hsq : (p^2)^2=(8*t)^2+1 := by
        change n-(p*x)^4=8*t^2 at ht
        rw [h,mul_one] at he
        rw [← pow_mul,mul_pow]
        norm_num
        omega
      have hlt : 8*t < p^2 := by nlinarith
      have hle : 8*t+1 ≤ p^2 := by omega
      have hgt : 1<p^2 := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by decide) p)
      nlinarith [Nat.pow_le_pow_left hle 2]
    · omega
  · rw [if_neg h]
    split at hu <;> omega

def inertBase (p d : ℕ) :=
  p%8=7 ∨ p%8=3 ∧ (d=524 ∨ d=2164 ∨ d=14969 ∨ d=51334)

theorem must_inert {p d n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : ¬GoalAt n)
    (he : 8*n+1=p^4*(8*d+1)) (hd : d ∈ special) : inertBase p d := by
  rw [Nat.odd_iff] at ho
  unfold inertBase
  by_cases hs : p%8=7
  · exact .inl hs
  have h {r x : ℕ} (hr : 8*d+1=8*x^4+r) (hr' : r=3545 ∨ r=17305 ∨ r=86985 ∨ r=405673) :
      p%8=3 := by
    by_contra hc
    have h₁ := lifted_bound hp hn he hr (by omega)
    have h₂ := fourth_double hp ho hr' (by simp [valid]; omega)
    split at h₁ <;> omega
  simp only [special,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h₁ := lifted_bound (x:=0) (r:=1) hp hn he rfl (by decide)
    rw [if_pos rfl] at h₁
    have := fourth_unit hp ho hs
    omega
  · have h₁ := lifted_bound (x:=1) (r:=97) hp hn he rfl (by decide)
    have := fourth_prime (r:=97) hp ho (by norm_num) rfl hs
    split at h₁ <;> omega
  · have h₁ := lifted_bound (x:=0) (r:=3593) hp hn he rfl (by decide)
    have := fourth_prime (r:=3593) hp ho (by norm_num) rfl hs
    split at h₁ <;> omega
  · exact .inr ⟨h (x:=3) rfl (.inl rfl),by decide⟩
  · exact .inr ⟨h (x:=1) (r:=17305) rfl (by decide),by decide⟩
  · exact .inr ⟨h (x:=8) (r:=86985) rfl (by decide),by decide⟩
  · exact .inr ⟨h (x:=5) (r:=405673) rfl (by decide),by decide⟩

theorem least_sharp {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      8*n+1 = p^4*(8*d+1) := by
  rcases least_failure hn ih with h|⟨p,d,hp,ho,hd,he⟩
  · exact .inl h
  · exact .inr ⟨p,d,hp,hd,must_inert hp ho hn he hd,he⟩

end DivSum

namespace Arc
open Finset Local DivSum
noncomputable section

def char2 (k : ℕ) : ℝ := if k%2=1 then chi 2 k else 0
def kernelL (k : ℕ) : ℝ := char2 k / k
def series (t : ℕ) : ℝ := ∑ k ∈ Icc 1 t, kernelL k
def walk (t : ℕ) : ℝ :=
  if t%8 = 0 ∨ t%8 = 7 then 0 else if t%8 = 3 ∨ t%8 = 4 then 2 else 1

theorem char_mul (q k : ℕ) : char2 (q*k) = char2 q * char2 k := by
  by_cases hq : q%2=1
  · by_cases hk : k%2=1
    · have h : (q*k)%2=1 := by rw [Nat.mul_mod,hq,hk]
      simp [char2,hq,hk,h,chi_mul 2 hq hk]
    · have h : (q*k)%2=0 := by rw [Nat.mul_mod,show k%2=0 by omega]; simp
      simp [char2,hk,h]
  · have h : (q*k)%2=0 := by rw [Nat.mul_mod,show q%2=0 by omega]; simp
    simp [char2,hq,h]

theorem char_abs (k : ℕ) : |char2 k| ≤ 1 := by unfold char2 chi; split_ifs <;> norm_num

theorem kernel_mul (q k : ℕ) : kernelL (q*k) = kernelL q * kernelL k := by
  rw [kernelL,char_mul,Nat.cast_mul,kernelL,kernelL,div_mul_div_comm]

theorem walk_step (t : ℕ) : walk (t+1) = walk t + char2 (t+1) := by
  unfold walk char2 chi valid
  norm_num
  split_ifs <;> first | omega | norm_num

theorem walk_bounds (t : ℕ) : 0 ≤ walk t ∧ walk t ≤ 2 := by
  unfold walk
  split_ifs <;> norm_num

theorem series_step (t : ℕ) :
    series (t+1) - walk (t+1)/((t:ℝ)+1) = series t - walk t/((t:ℝ)+1) := by
  rw [series, sum_Icc_succ_top (by omega),kernelL,walk_step,series,Nat.cast_add,Nat.cast_one]
  ring


theorem series_sandwich {u v : ℕ} (h : u ≤ v) :
    series u - walk u/((u:ℝ)+1) ≤ series v ∧
    series v ≤ series u + (2-walk u)/((u:ℝ)+1) := by
  have h₁ : Monotone (fun t : ℕ => series t - walk t/((t:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [← series_step]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (walk_bounds _).1 (by positivity)
      (by push_cast; linarith)) _
  have h₂ : Antitone (fun t : ℕ => series t + (2-walk t)/((t:ℝ)+1)) := by
    apply antitone_nat_of_succ_le
    intro t
    have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr (walk_bounds (t+1)).2)
      (by positivity : 0 < (t:ℝ)+1) (show (t:ℝ)+1 ≤ ↑(t+1:ℕ)+1 by push_cast; linarith)
    apply le_trans (add_le_add_right hh (series (t+1)))
    rw [sub_div,sub_div]
    linarith [series_step t]
  constructor
  · exact (h₁ h).trans (sub_le_self _ (div_nonneg (walk_bounds _).1 (by positivity)))
  · exact le_trans (le_add_of_nonneg_right (div_nonneg
      (sub_nonneg.mpr (walk_bounds v).2) (by positivity))) (h₂ h)

theorem series_pos {u : ℕ} (hu : 1 ≤ u) : 1/2 ≤ series u := by
  apply le_trans _ (series_sandwich hu).1
  norm_num [series,walk,kernelL,char2,chi,valid]

theorem series_abs (u : ℕ) : |series u| ≤ 2 := by
  have h := series_sandwich (Nat.zero_le u)
  norm_num [series,walk] at h
  rw [abs_le]
  unfold series
  constructor <;> linarith

theorem series_diff {u v : ℕ} (h : u ≤ v) :
    |series v-series u| ≤ 2/((u:ℝ)+1) := by
  have he := series_sandwich h
  have ha := div_le_div_of_nonneg_right (walk_bounds u).2 (by positivity : (0:ℝ) ≤ u+1)
  have hb := div_le_div_of_nonneg_right (sub_le_self (2:ℝ) (walk_bounds u).1)
    (by positivity : (0:ℝ) ≤ u+1)
  rw [abs_le]
  constructor <;> linarith


theorem hyp_sum {M : Type} [AddCommMonoid M] (D : ℕ) (f : ℕ → ℕ → M) :
    ∑ d ∈ Icc 1 D, ∑ q ∈ d.divisors, f q (d/q) =
      ∑ q ∈ Icc 1 D, ∑ k ∈ Icc 1 (D/q), f q k := by
  rw [sum_sigma' _ (fun d => Nat.divisors d) (fun d q => f q (d/q)),
      sum_sigma' _ (fun q => Icc 1 (D/q)) f]
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,q⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at *
    obtain ⟨⟨hd,hD⟩,he,_⟩ := hz
    have hq := Nat.pos_of_dvd_of_pos he hd
    have h := Nat.le_of_dvd hd he
    exact ⟨⟨hq,h.trans hD⟩,Nat.div_pos h hq,Nat.div_le_div_right hD⟩
  · rintro ⟨q,k⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at *
    obtain ⟨⟨hq,_⟩,hk,he⟩ := hz
    have h := Nat.mul_pos hq hk
    exact ⟨⟨h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp he⟩,dvd_mul_right ..,h.ne'⟩
  · rintro ⟨d,q⟩ hz
    simp only [mem_sigma,Nat.mem_divisors] at hz
    simp only [show q*(d/q)=d from Nat.mul_div_cancel' hz.2.1]
  · rintro ⟨q,k⟩ hz
    simp only [mem_sigma,mem_Icc] at hz
    simp only [Nat.mul_div_cancel_left k hz.1.1]
  · intro _ _; rfl

def trace (n q x : ℕ) := kernelL q * (ram q (8*x^4) (8*n+1)).re
def cut (n x : ℕ) := Nat.sqrt (8*(n-x^4))
def segment (n q x : ℕ) := trace n q x * series (cut n x / q)

theorem expand_div {d n x : ℕ} (hd : 0 < d) :
    (∑ q ∈ d.divisors, trace n q x * kernelL (d/q)) =
    if 8*x^4 ≡ 8*n+1 [MOD d] then char2 d else 0 := by
  have he (q : ℕ) (hq : q ∈ d.divisors) :
      trace n q x * kernelL (d/q) = kernelL d * (ram q (8*x^4) (8*n+1)).re := by
    rw [trace,mul_right_comm,← kernel_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
  rw [sum_congr rfl he,← mul_sum,← Complex.re_sum,ram_all hd]
  split
  · rw [Complex.natCast_re,kernelL,div_mul_cancel₀ _ (by positivity)]
  · simp


theorem char_complement {m d : ℕ} (hm : m%8 = 1) (hd : d ∣ m) :
    char2 (m/d) = char2 d := by
  have hv : d*(m/d)%8 = 1 := by rw [Nat.mul_div_cancel' hd,hm]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → b.val = a.val := by decide
  have he := hh ⟨d%8,by omega⟩ ⟨m/d%8,by omega⟩ hv
  change m/d%8 = d%8 at he
  unfold char2 chi valid
  simp only [he,show m/d%2=d%2 by omega]

def below (m : ℕ) := ∑ d ∈ m.divisors, if d^2 < m then char2 d else 0
def midpoint (m : ℕ) := ∑ d ∈ m.divisors, if d^2 = m then char2 d else 0

theorem pair_fold {m : ℕ} (hm : m%8 = 1) : ∑ d ∈ m.divisors, char2 d = 2*below m + midpoint m := by
  have hm' : m ≠ 0 := by omega
  have he (d : ℕ) (hd : d ∈ m.divisors) : m/d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hm'⟩
  have hv (d : ℕ) (hd : d ∈ m.divisors) : m/(m/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm'
  have hh : (∑ d ∈ m.divisors, if (m/d)^2 < m then char2 (m/d) else 0) = below m := by
    exact sum_bij' (fun d _ => m/d) (fun d _ => m/d) he he hv hv (fun _ _ => rfl)
  rw [two_mul,← hh]
  conv_rhs => lhs; rhs; rw [hh]
  unfold below midpoint
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hm₁ := Nat.mul_div_cancel' hd'
  have hd₁ : 0 < d := Nat.pos_of_dvd_of_pos hd' (by omega)
  have hm₂ : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) hd') hd₁
  rw [char_complement hm hd']
  rcases lt_trichotomy d (m/d) with h|h|h
  · rw [if_neg (by nlinarith : ¬ (m/d)^2 < m),if_pos (by nlinarith : d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring
  · have he : d^2 = m := by nlinarith
    rw [← h,if_neg (not_lt.mpr he.ge),if_pos he]
    ring
  · rw [if_pos (by nlinarith : (m/d)^2 < m),if_neg (by nlinarith : ¬d^2 < m),
      if_neg (by nlinarith : ¬d^2=m)]
    ring


theorem below_exact {x n : ℕ} (hx : x^4 < n) {D : ℕ} (hD : cut n x ≤ D) :
    below (res n x) = ∑ q ∈ Icc 1 D, segment n q x := by
  have h : {d ∈ (res n x).divisors | d^2 < res n x} =
      {d ∈ Icc 1 (cut n x) | 8*x^4 ≡ 8*n+1 [MOD d]} := by
    ext d
    have hp : 0 < res n x := by unfold res; omega
    have hv : 8*x^4 ≡ 8*n+1 [MOD d] ↔ d ∣ res n x := by
      rw [Nat.modEq_iff_dvd' (by omega),show res n x=8*n+1-8*x^4 by unfold res; omega]
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,cut,Nat.le_sqrt',hv]
    unfold res at *
    refine ⟨fun ⟨⟨hd,_⟩,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hp,by omega⟩,hd⟩,
      fun ⟨⟨_,hl⟩,hd⟩ => ⟨⟨hd,hp.ne'⟩,by omega⟩⟩
  rw [below,← sum_filter,h,sum_filter]
  have he := hyp_sum (cut n x) (fun q k => trace n q x * kernelL k)
  simp_rw [← mul_sum] at he
  rw [sum_congr rfl (fun d hd => (expand_div (n:=n) (x:=x) (mem_Icc.mp hd).1).symm),he]
  apply sum_subset (Icc_subset_Icc_right hD)
  intro q hq hq'
  have hlt : cut n x < q := by simp only [mem_Icc] at *; omega
  simp [Nat.div_eq_of_lt hlt]


theorem pair_sigma {m : ℕ} (hm : m%8=1) :
    (sigma 2 m:ℝ) = 2*below m + midpoint m := by
  rw [← pair_fold hm,sigma,Int.cast_sum]
  exact sum_congr rfl fun d hd => by
    rw [char2,if_pos (odd_dvd (by omega : m%2=1) (Nat.mem_divisors.mp hd).1)]

theorem midpoint_low (m : ℕ) : -1 ≤ midpoint m := by
  unfold midpoint
  rw [← sum_filter]
  have h : #{d ∈ m.divisors | d^2=m} ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₁ := sum_le_sum (s := {d ∈ m.divisors | d^2=m})
    (f := fun _ => (-1:ℝ)) (g := char2) (fun d _ => (abs_le.mp (char_abs d)).1)
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((#{d ∈ m.divisors | d^2=m}):ℝ) ≤ 1 := by exact_mod_cast h
  linarith

theorem mid_pair {n x : ℕ} (hx : x^4 < n) (hm : midpoint (res n x) ≠ 0) :
    ∃ y, P n x y := by
  have hs : ∃ d, d^2 = res n x := by
    by_contra! h
    exact hm (sum_eq_zero fun d _ => if_neg (h d))
  obtain ⟨d,hd⟩ := hs
  unfold res at hd
  have h₀ := square_cases d
  have h₁ : 3 ≤ d := by
    by_contra! h
    interval_cases d <;> omega
  exact ⟨_,p_of_odd (x := x) (z := 0) (Nat.odd_iff.mpr (by omega : d%2=1)) h₁ (by omega)⟩

theorem mid_sum {n : ℕ} (h : ¬GoalAt n) {s : Finset ℕ} (hs : ∀ x ∈ s, x^4 < n) :
    -1 ≤ ∑ x ∈ s, midpoint (res n x) := by
  by_cases hz : ∃ x ∈ s, midpoint (res n x) ≠ 0
  · obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy⟩ := mid_pair (hs x hx) he
    rw [sum_eq_single_of_mem x hx]
    · exact midpoint_low _
    · intro u hu hne
      by_contra hc
      obtain ⟨v,hv⟩ := mid_pair (hs u hu) hc
      exact h (ofTwo hv hy (.inl hne))
  · push Not at hz
    rw [sum_eq_zero hz]
    norm_num

def part (H n : ℕ) (T : Finset ℕ) := ∑ q ∈ T, ∑ x ∈ range H, segment n q x

theorem part_bound {n H D : ℕ} (hn : ¬GoalAt n) (hh : H^4 ≤ n) (hd : (8*n).sqrt ≤ D) :
    part H n (Icc 1 D) ≤ 5/2 := by
  have hx : ∀ x ∈ range H, x^4 < n := fun x h =>
    lt_of_lt_of_le (Nat.pow_lt_pow_left (mem_range.mp h) (by decide)) hh
  have h₁ := first_bound hn hx
  have h₂ := mid_sum hn hx
  have h₃ : (∑ x ∈ range H, (sigma 2 (res n x):ℝ)) ≤ 4 := by
    rw [← Int.cast_sum]
    exact_mod_cast h₁
  have hq (x : ℕ) : cut n x ≤ D := (Nat.sqrt_le_sqrt (by omega : 8*(n-x^4) ≤ 8*n)).trans hd
  simp_rw [fun x => pair_sigma (by unfold res; omega : res n x%8=1)] at h₃
  rw [sum_add_distrib,← mul_sum,sum_congr rfl (fun x h => below_exact (hx x h) (hq x)),
    sum_comm] at h₃
  unfold part
  linarith

end
end Arc

namespace Arc
open Finset Local DivSum Wave
noncomputable section

theorem ram_bound (q u v : ℕ) : |(ram q u v).re| ≤ q := by
  apply le_trans (Complex.abs_re_le_norm _)
  apply le_trans (norm_sum_le ..)
  simp only [chord,psi,_root_.norm_mul,RCLike.norm_conj,e_norm,one_mul]
  have h : (red q).card ≤ q := (card_filter_le ..).trans_eq (card_range _)
  simpa using (show ((red q).card:ℝ) ≤ q by exact_mod_cast h)

theorem trace_abs (n q x : ℕ) : |trace n q x| ≤ 1 := by
  by_cases h : q=0
  · simp [trace,kernelL,h]
  rw [trace,abs_mul,kernelL,abs_div,Nat.abs_cast]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right (char_abs q) (by positivity))
    (ram_bound _ _ _) (abs_nonneg _) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]

theorem trace_mean {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ range q, trace n q x = (q:ℝ) * (b n q:ℝ) := by
  have ht := congrArg Complex.re (trace_full hq n)
  simp only [traceR,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.intCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at ht
  unfold trace
  rw [← mul_sum,ht,kernelL,char2,b]
  split
  · push_cast
    ring
  · simp

theorem trace_period {q : ℕ} (hq : 0 < q) (n x : ℕ) :
    ∑ t ∈ range q, trace n q (x+t) = (q:ℝ) * (b n q:ℝ) := by
  rw [← trace_mean hq n]
  let F (i : ℕ) := ram q (8*i^4) (8*n+1)
  have h : ∑ t ∈ range q, F (x+t) = ∑ t ∈ range q, F t := by
    simpa only [one_mul,add_comm _ x] using residue_perm hq (Nat.coprime_one_right q) x F
      (fun _ _ he => ram_congr ((he.pow 4).mul_left _) (.refl _))
  unfold trace
  rw [← mul_sum,← mul_sum,← Complex.re_sum,← Complex.re_sum]
  exact congrArg (fun z : ℂ => kernelL q * z.re) h

theorem trace_err {q : ℕ} (hq : 0 < q) (H n : ℕ) :
    |∑ x ∈ range H, trace n q x - (H:ℝ)*(b n q:ℝ)| ≤ 2*q := by
  have h (t) (ht : t ∈ range q) :
      |(∑ x ∈ range H, trace n q x) - ∑ x ∈ range H, trace n q (x+t)| ≤ 2*(q:ℝ) := by
    rw [abs_sub_comm]
    have hh := sum_range_add (trace n q) t H
    rw [add_comm, sum_range_add (trace n q) H t] at hh
    simp_rw [add_comm t] at hh
    have h₁ := abs_range (L:=t) (f:=fun i => trace n q (H+i)) (fun _ _ => trace_abs _ _ _)
    have h₂ := abs_range (L:=t) (f:=trace n q) (fun _ _ => trace_abs _ _ _)
    have ht' : (t:ℝ) < q := by exact_mod_cast mem_range.mp ht
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hs := (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s := range q) (t := range H)] at hs
  simp_rw [trace_period hq n] at hs
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,
    mul_left_comm (H:ℝ),← mul_sub,abs_mul,Nat.abs_cast] at hs
  exact le_of_mul_le_mul_left hs (by positivity)


theorem cut_small {H n x : ℕ} (hn : H^4 ≤ n) (hx : x < H) :
    H ≤ cut n x := by
  apply Nat.le_sqrt'.mpr
  have h : x+1 ≤ H := hx
  have hu : x^4 + H^2 ≤ H^4 := by
    have hv : (x^2+1) ≤ H^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (H^2) hv]
  omega

theorem segment_close {H n q D : ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (hq : 0 < q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, segment n q x) - (∑ x ∈ range H, trace n q x) * series D| ≤ 2*q := by
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (b := (H:ℝ) * (2*(q:ℝ)/H))
  · apply abs_range
    intro i hi
    rw [segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd' : cut n i / q ≤ D := (Nat.div_le_self ..).trans
      ((Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n)).trans hd)
    apply le_trans (mul_le_mul (trace_abs _ _ _) (series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (H:ℝ) < q * (↑(cut n i / q:ℕ) + (1:ℝ)) := by
      exact_mod_cast (cut_small hn hi).trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  · field_simp
    exact le_rfl

theorem segment_est {H n q D : ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (hq : 0 < q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, segment n q x) - (H:ℝ) * (b n q:ℝ) * series D| ≤ 6*q := by
  have h₁ := segment_close hn hH hq hd
  have h₂ := mul_le_mul (trace_err hq H n) (series_abs D) (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem part_est {H n Y D : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hd : (8*n).sqrt ≤ D) :
    |part H n T - (H:ℝ) * (∑ q ∈ T, (b n q:ℝ)) * series D| ≤ 6*(Y:ℝ)^2 := by
  rw [part,mul_sum,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _q ∈ T, 6*(Y:ℝ))
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hq)
    apply le_trans (segment_est hn hH hl hd)
    gcongr
  · rw [sum_const,nsmul_eq_mul,sq,mul_left_comm (T.card:ℝ)]
    have h : T.card ≤ Y := by simpa using card_le_card ht
    gcongr


theorem small_pos {H n E Y : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hb : (1:ℚ) ≤ E * ∑ q ∈ T, b n q)
    (hs : 32*E*Y^2 ≤ H) :
    (H:ℝ) ≤ 4*E*part H n T := by
  have hd : 1 ≤ (8*n).sqrt := by
    rw [Nat.le_sqrt']
    have : 0 < H^4 := by positivity
    omega
  have h₁ := (abs_le.mp (part_est hn hH ht (le_refl (8*n).sqrt))).1
  have h₂ := series_pos hd
  have h₃ : (1:ℝ) ≤ E * ∑ q ∈ T, (b n q:ℝ) := by exact_mod_cast hb
  have h₄ := mul_le_mul h₃ h₂ (by norm_num) (by linarith)
  have h₅ : 32*(E:ℝ)*Y^2 ≤ H := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) E),
    mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) H)]

theorem tail_bound {H n E Y D : ℕ} {T : Finset ℕ} (hn : H^4 ≤ n) (hH : 0 < H)
    (ht : T ⊆ Icc 1 Y) (hb : (1:ℚ) ≤ E * ∑ q ∈ T, b n q)
    (hs : 32*E*Y^2 ≤ H) (hy : 1 ≤ Y) (hd : (8*n).sqrt ≤ D) (hf : ¬GoalAt n) :
    8*(E:ℝ)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  have h₀ : 0 < E := by by_contra! h; simp [show E=0 by omega] at hb; norm_num at hb
  have he : 32*E ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos hy 2)).trans hs
  have hg : Y ≤ D := by
    have h₁ : Y^2 ≤ H := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
    apply le_trans _ hd
    rw [Nat.le_sqrt']
    have h₂ := Nat.le_self_pow (by decide : 4 ≠ 0) H
    omega
  have hq : part H n (Icc 1 D \ T) + part H n T = part H n (Icc 1 D) :=
    sum_sdiff (ht.trans (Icc_subset_Icc_right hg))
  have hp := part_bound hf hn hd
  have h₁ := small_pos hn hH ht hb hs
  have h₂ : 32*(E:ℝ) ≤ H := by exact_mod_cast he
  rw [← hq] at hp
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) E)]

theorem thin_tail (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (Sift.cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((Sift.cutoff j)^65260) ∧
      ∀ n H D : ℕ, H^4 ≤ n → 32*2^(120*j+1)*((Sift.cutoff j)^65260)^2 ≤ H →
        (8*n).sqrt ≤ D → ¬GoalAt n →
        8*(2:ℝ)^(120*j+1)*part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  obtain ⟨T,hT,ht,hb⟩ := short_positive j
  refine ⟨T,hT,ht,?_⟩
  intro n H D hn hs hd hf
  have hy : 1 ≤ (Sift.cutoff j)^65260 := Nat.one_le_pow _ _ (Sift.cutoff_le j).le
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hs
  have h := tail_bound (E := 2^(120*j+1)) hn hH ht (by push_cast; exact hb n) hs hy hd hf
  push_cast at h
  exact h

end
end Arc

namespace Mesh
open Finset Wave Local Smooth
open scoped ComplexConjugate
noncomputable section

variable {α : Type*}

def tone (q t u : ℕ) : ℂ := e (-((t:ℝ)*u/q))

theorem tone_pair {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    ∑ t ∈ range q, tone q t u * conj (tone q t v) =
      if u ≡ v [MOD q] then (q:ℂ) else 0 := by
  simp only [show (u ≡ v [MOD q]) = (v ≡ u [MOD q]) by exact propext ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩]
  rw [← ortho hq v u]
  refine sum_congr rfl fun t _ => ?_
  rw [tone,tone,← e_sub]
  congr 1
  ring

theorem gram {q : ℕ} (hq : 0 < q) (S : Finset α) (r : α → ℕ) (z : α → ℂ) :
    (∑ t ∈ range q, ((‖∑ x ∈ S, z x * tone q t (r x)‖^2:ℝ):ℂ)) =
    ∑ x ∈ S, ∑ y ∈ S, z x * conj (z y) *
      (if r x ≡ r y [MOD q] then (q:ℂ) else 0) := by
  simp_rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← tone_pair hq,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [map_mul]
  ring

theorem gram_inj {q : ℕ} (hq : 0 < q) {S : Finset α} {r : α → ℕ}
    (hr : ∀ x ∈ S, r x < q) (hi : Set.InjOn r ↑S) (z : α → ℂ) :
    ∑ t ∈ range q, ‖∑ x ∈ S, z x * tone q t (r x)‖^2 =
      (q:ℝ) * ∑ x ∈ S, ‖z x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,gram hq,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx]
  · rw [if_pos (Nat.ModEq.refl _),Complex.sq_norm,← Complex.mul_conj,mul_comm]
  · intro y hy hne
    rw [if_neg (fun h => hne (hi hy hx (h.symm.eq_of_lt_of_lt (hr y hy) (hr x hx)))),mul_zero]


def thick (M : ℕ) (w : Node × ℕ) := w.1.2*(M/w.1.1)+w.2

theorem thick_repr {T : Finset ℕ} {M D L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) {v : Node × ℕ}
    (h : v ∈ nodes T ×ˢ range L) :
    thick M v*v.1.1 = v.1.2*M+v.2*v.1.1 ∧ thick M v < M := by
  obtain ⟨hn,hj⟩ := mem_product.mp h
  obtain ⟨hd',ha,_⟩ := mem_nodes.mp hn
  obtain ⟨hq,hq'⟩ := mem_Icc.mp (ht hd')
  have hj := mem_range.mp hj
  have he : v.1.1 ∣ M := (Nat.dvd_factorial hq hq').trans hd
  have hr : thick M v*v.1.1 = v.1.2*M+v.2*v.1.1 := by
    rw [thick,add_mul,mul_assoc,Nat.div_mul_cancel he]
  refine ⟨hr, Nat.lt_of_mul_lt_mul_right (a:=v.1.1) ?_⟩
  have h₁ : v.2*v.1.1 < M := by
    apply lt_of_lt_of_le _ hv
    rw [mul_comm v.2]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj hq)
      (Nat.mul_le_mul_right _ (hq'.trans (Nat.le_self_pow (by decide) _)))
  have h₂ := Nat.mul_le_mul_right M ha
  rw [Nat.succ_mul] at h₂
  rw [hr,mul_comm M]
  omega

theorem thick_inj {T : Finset ℕ} {M D L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) :
    Set.InjOn (thick M) ↑(nodes T ×ˢ range L) := by
  have aux {v w : Node × ℕ} (h : v ∈ nodes T ×ˢ range L) (g : w ∈ nodes T ×ˢ range L)
      (he : thick M v = thick M w) : w.1.2*v.1.1 ≤ v.1.2*w.1.1 := by
    have hh := (thick_repr ht hd hv h).1
    have gg := (thick_repr ht hd hv g).1
    rw [he] at hh
    have h₁ := mem_Icc.mp (ht (mem_nodes.mp (mem_product.mp h).1).1)
    have h₂ := mem_Icc.mp (ht (mem_nodes.mp (mem_product.mp g).1).1)
    have h₃ := mem_range.mp (mem_product.mp h).2
    have hl : v.1.1*w.1.1*v.2 < M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃ (Nat.mul_pos h₁.1 h₂.1))
        ((Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul h₁.2 h₂.2 :
          v.1.1*w.1.1 ≤ D^2)).trans hv)
    by_contra! hh'
    have hh'' := Nat.mul_le_mul_right M hh'
    rw [Nat.succ_mul] at hh''
    nlinarith only [hl,hh'',congrArg (· * w.1.1) hh,congrArg (· * v.1.1) gg,
      Nat.zero_le (v.1.1*w.1.1*w.2)]
  rintro ⟨⟨r,a⟩,j⟩ h ⟨⟨s,b⟩,k⟩ g he
  have eq : a*s=b*r := le_antisymm (aux g h he.symm) (aux h g he)
  obtain ⟨hr,_,hra⟩ := mem_nodes.mp (mem_product.mp h).1
  obtain ⟨_,_,hsb⟩ := mem_nodes.mp (mem_product.mp g).1
  have h₁ : r ∣ s := hra.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left ..)
  have h₂ : s ∣ r := hsb.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left ..)
  have h₃ := Nat.dvd_antisymm h₁ h₂
  subst s
  have h₄ : a=b := Nat.eq_of_mul_eq_mul_right (mem_Icc.mp (ht hr)).1 eq
  subst b
  simpa [thick] using he


def packet (T : Finset ℕ) (z : Node → ℂ) (t : ℕ) :=
  ∑ v ∈ nodes T, z v * tone v.1 t v.2

def thickSum (M L : ℕ) (T : Finset ℕ) (z : Node → ℂ) (t : ℕ) :=
  ∑ w ∈ nodes T ×ˢ range L, z w.1 * tone M t (thick M w)

theorem thick_eq {T : Finset ℕ} {D M L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) (hm : 0 < M) (z : Node → ℂ) (t : ℕ) :
    thickSum M L T z t = packet T z t * ∑ j ∈ range L, tone M t j := by
  rw [thickSum,packet,sum_mul_sum,Finset.sum_product]
  apply sum_congr rfl
  intro v h
  apply sum_congr rfl
  intro j hj
  have hh := (thick_repr (v:=(v,j)) ht hd hv (mem_product.mpr ⟨h,hj⟩)).1
  have hh' : (thick M (v,j):ℝ)*v.1 = v.2*(M:ℝ)+j*(v.1:ℝ) := by exact_mod_cast hh
  have hp : 0 < v.1 := (mem_Icc.mp (ht (mem_nodes.mp h).1)).1
  rw [mul_assoc]
  simp only [tone,← e_add]
  congr 2
  field_simp
  nlinarith only [congrArg (· * (t:ℝ)) hh']

theorem booster {U L M t : ℕ} (hm : M=16*U*L) (hu : 0 < U) (hl : 0 < L) (ht : t < U) :
    (L:ℝ) ≤ 2 * ‖∑ j ∈ range L, tone M t j‖ := by
  have hp : 0 < M := by rw [hm]; positivity
  have h (j : ℕ) (hj : j ∈ range L) : ‖tone M t j - 1‖ ≤ 1/2 := by
    have hh := e_lip (-((t:ℝ)*j/M)) 0
    rw [e_zero,sub_zero,abs_neg,abs_of_nonneg (by positivity)] at hh
    apply hh.trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show 8*(t*j)*2 ≤ M from by
      rw [hm,show 8*(t*j)*2=16*t*j by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (mem_range.mp hj).le)
  have hh := (norm_sum_le ..).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  have h₁ := norm_sub_norm_le (L:ℂ) (∑ j ∈ range L, tone M t j)
  rw [norm_sub_rev,Complex.norm_natCast] at h₁
  linarith


theorem mesh_bound {T : Finset ℕ} {D U : ℕ} (ht : T ⊆ Icc 1 D) (hu : 0 < U)
    (hD : D^2 ≤ U) (z : Node → ℂ) :
    ∑ t ∈ range U, ‖packet T z t‖^2 ≤ 64*(U:ℝ)*∑ v ∈ nodes T, ‖z v‖^2 := by
  let L := D.factorial
  let M := 16*U*L
  have hl : 0 < L := Nat.factorial_pos D
  have hm : 0 < M := by unfold M; positivity
  have hd : D.factorial ∣ M := dvd_mul_left ..
  have hv : D^2*L ≤ M := Nat.mul_le_mul_right _ (by omega)
  have hu' : U ≤ M := le_trans (show U ≤ 16*U by omega) (Nat.le_mul_of_pos_right _ hl)
  have he : ∑ t ∈ range M, ‖thickSum M L T z t‖^2 =
      (M:ℝ) * (L * ∑ v ∈ nodes T, ‖z v‖^2) := by
    have hh := gram_inj hm (fun w h => (thick_repr ht hd hv h).2) (thick_inj ht hd hv)
      (fun w => z w.1)
    conv_rhs at hh => rw [sum_product]; simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
    exact hh
  have hb (t) (h : t ∈ range U) :
      (L:ℝ)^2*‖packet T z t‖^2 ≤ 4*‖thickSum M L T z t‖^2 := by
    rw [thick_eq ht hd hv hm,_root_.norm_mul,← mul_pow]
    have hh := mul_le_mul_of_nonneg_right (booster (M:=M) rfl hu hl (mem_range.mp h))
      (norm_nonneg (packet T z t))
    have h₁ := pow_le_pow_left₀ (by positivity) hh 2
    nlinarith only [h₁]
  have h₁ := sum_le_sum hb
  rw [← mul_sum,← mul_sum] at h₁
  have h₂ := sum_le_sum_of_subset_of_nonneg (range_mono hu')
    (fun t _ _ => sq_nonneg ‖thickSum M L T z t‖)
  rw [he] at h₂
  have h₃ : (M:ℝ)=16*U*(L:ℝ) := by unfold M; push_cast; rfl
  rw [h₃] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  linarith

end
end Mesh

namespace Mesh
open Finset Wave Local Smooth
open scoped ComplexConjugate
noncomputable section

def snap (i n : ℕ) := (n/2^i)*2^i

def incr (A : ℕ → Node → ℂ) (i j : ℕ) (v : Node) :=
  A ((2*j+1)*2^i) v - A ((2*j)*2^i) v

def step (T : Finset ℕ) (A : ℕ → Node → ℂ) (i n : ℕ) :=
  packet T (A (snap i n)) (8*n+1) - packet T (A (snap (i+1) n)) (8*n+1)

theorem step_sum (T : Finset ℕ) {A : ℕ → Node → ℂ} (ha : ∀ v, A 0 v=0)
    {n b : ℕ} (hn : n < 2^b) :
    ∑ i ∈ range b, step T A i n = packet T (A n) (8*n+1) := by
  rw [show (∑ i ∈ range b, step T A i n) =
        packet T (A (snap 0 n)) (8*n+1) - packet T (A (snap b n)) (8*n+1)
      from sum_range_sub' (fun i => packet T (A (snap i n)) (8*n+1)) b]
  simp [snap,Nat.div_eq_of_lt hn,packet,ha]

theorem step_one (T : Finset ℕ) (A : ℕ → Node → ℂ) (i n : ℕ) :
    step T A i n = 0 ∨
    step T A i n = packet T (incr A i (n/2^(i+1))) (8*n+1) := by
  have hr : n/2^(i+1) = n/2^i/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  have he : snap (i+1) n = 2*(n/2^(i+1))*2^i := by
    rw [snap,pow_succ]
    ring
  have hd : n/2^i = 2*(n/2^(i+1)) ∨ n/2^i = 2*(n/2^(i+1))+1 := by omega
  rcases hd with h|h
  · left
    rw [step,he,snap,h,sub_self]
  · right
    rw [step,he,snap,h,packet,packet,packet,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    rw [incr,sub_mul]

theorem sample_energy {T : Finset ℕ} {D U N : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (z : Node → ℂ) :
    ∑ n ∈ range N, ‖packet T z (8*n+1)‖^2 ≤
      64*(U:ℝ)*∑ v ∈ nodes T, ‖z v‖^2 := by
  let f (n : ℕ) := 8*n+1
  have hi : Set.InjOn f ↑(range N) := by
    intro a _ b _ he
    unfold f at he
    omega
  have hs : (range N).image f ⊆ range U := by
    intro t ht
    obtain ⟨n,h,rfl⟩ := mem_image.mp ht
    have := mem_range.mp h
    rw [mem_range]; unfold f
    omega
  apply le_trans _ (mesh_bound ht hu hD z)
  exact (sum_image hi (f := fun t => ‖packet T z t‖^2)).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))


theorem step_energy {T : Finset ℕ} {D U N : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (A : ℕ → Node → ℂ) (i : ℕ) :
    ∑ n ∈ range N, ‖step T A i n‖^2 ≤
      64*(U:ℝ)*∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr A i j v‖^2 := by
  apply le_trans (b := ∑ n ∈ range N, ∑ j ∈ range N, ‖packet T (incr A i j) (8*n+1)‖^2)
  · apply sum_le_sum
    intro n h
    rcases step_one T A i n with he|he
    · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · rw [he]
      exact single_le_sum (f := fun j => ‖packet T (incr A i j) (8*n+1)‖^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self ..) (mem_range.mp h)))
  rw [sum_comm, sum_comm (s:=nodes T),mul_sum]
  exact sum_le_sum fun j _ => sample_energy ht hu hD hn (incr A i j)

theorem maximal {T : Finset ℕ} {D U N b : ℕ} (ht : T ⊆ Icc 1 D)
    (hu : 0 < U) (hD : D^2 ≤ U) (hn : 8*N ≤ U) (hb : N ≤ 2^b)
    {A : ℕ → Node → ℂ} (ha : ∀ v, A 0 v=0) {B : ℝ}
    (he : ∀ i < b, ∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr A i j v‖^2 ≤ B) :
    ∑ n ∈ range N, ‖packet T (A n) (8*n+1)‖^2 ≤
      (b:ℝ)^2 * (64*U*B) := by
  apply le_trans (b := ∑ n ∈ range N, (b:ℝ)*∑ i ∈ range b, ‖step T A i n‖^2)
  · refine sum_le_sum fun n h => ?_
    rw [← step_sum T ha ((mem_range.mp h).trans_le hb),← card_range b]
    simpa using norm_cauchy (range b) (fun i => step T A i n)
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b := ∑ _i ∈ range b, 64*(U:ℝ)*B)
  · exact sum_le_sum fun i h => (step_energy ht hu hD hn A i).trans
      (mul_le_mul_of_nonneg_left (he i (mem_range.mp h)) (by positivity))
  · rw [sum_const,card_range,nsmul_eq_mul]

end
end Mesh

namespace Mesh
open Finset Wave Local Smooth Arc
open scoped ComplexConjugate
noncomputable section

def har (d : ℕ) := ∑ k ∈ range d, 1/((k:ℝ)+1)

theorem har_mono : Monotone har := by
  apply monotone_nat_of_le_succ
  intro d
  rw [har,har,sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem har_pow (b : ℕ) : har (2^b) ≤ (b:ℝ)+1 := by
  induction b with
  | zero => simp [har]
  | succ b ih =>
    rw [har,pow_succ,mul_two,sum_range_add]
    unfold har at ih
    have h : (∑ i ∈ range (2^b), 1/((↑(2^b+i:ℕ):ℝ)+1)) ≤ 1 := by
      apply le_trans (b := ∑ _i ∈ range (2^b:ℕ), 1/(↑(2^b:ℕ):ℝ))
      · apply sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      · rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    push_cast at *
    linarith

theorem kernel_abs {q : ℕ} (hq : 0 < q) : |kernelL q| ≤ 1/(q:ℝ) := by
  rw [kernelL,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (char_abs _) (by positivity)

theorem series_var {u v : ℕ} (h : u ≤ v) :
    |series v-series u| ≤ har v - har u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    have hh : |series (v+1)-series v| ≤ 1/((v:ℝ)+1) := by
      rw [series,series,sum_Icc_succ_top (by omega),add_sub_cancel_left]
      simpa using kernel_abs (Nat.succ_pos v)
    have he : har (v+1) = har v + 1/((v:ℝ)+1) := sum_range_succ _ _
    rw [abs_le] at hh ih ⊢
    constructor <;> linarith

def cap (q x n : ℕ) := cut n x/q
def jump (q i j x : ℕ) := series (cap q x ((2*j+1)*2^i)) - series (cap q x (2*j*2^i))

theorem cap_mono (q x : ℕ) : Monotone (cap q x) := by
  intro m n h
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (by omega : 8*(m-x^4) ≤ 8*(n-x^4)))

theorem jump_abs (q i j x : ℕ) : |jump q i j x| ≤ 4 := by
  unfold jump
  exact (abs_sub ..).trans ((add_le_add (series_abs _) (series_abs _)).trans (by norm_num))


theorem jump_var {N i b : ℕ} (hn : N ≤ 2^b) (hi : i < b) (q x : ℕ) :
    ∑ j ∈ range N, |jump q i j x| ≤ (b:ℝ)+3 := by
  let g (j : ℕ) := har (cap q x (2*j*2^i))
  have he (j : ℕ) : |jump q i j x| ≤ g (j+1)-g j := by
    apply (series_var (cap_mono q x (Nat.mul_le_mul_right (2^i) (Nat.le_succ (2*j))))).trans
    exact sub_le_sub (har_mono (cap_mono q x (Nat.mul_le_mul_right (2^i)
      (show 2*j+1 ≤ 2*(j+1) by omega)))) le_rfl
  apply (sum_le_sum (s:=range N) (fun j _ => he j)).trans
  rw [sum_range_sub,show g 0=0 by simp [g,cap,cut,har],sub_zero]
  have h₁ : 2*N*2^i ≤ 2^b*2^b := by
    rw [mul_comm 2 N,mul_assoc,← pow_succ']
    exact Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) hi)
  have h₂ : cap q x (2*N*2^i) ≤ 2^(b+2) := by
    apply (Nat.div_le_self ..).trans
    apply Nat.le_of_lt
    rw [cut,Nat.sqrt_lt',pow_add,mul_pow]
    have h₃ : 0 < (2:ℕ)^b := by positivity
    nlinarith [Nat.sub_le (2*N*2^i) (x^4)]
  apply (har_mono h₂).trans
  apply (har_pow _).trans
  push_cast
  linarith

theorem jump_product {N i b : ℕ} (hn : N ≤ 2^b) (hi : i < b) (q x y : ℕ) :
    ∑ j ∈ range N, jump q i j x * jump q i j y ≤ 4*((b:ℝ)+3) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (jump_var hn hi q y) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (jump_abs ..) (abs_nonneg _)

end
end Mesh

namespace Mesh
open Finset Wave Local Smooth Arc
open scoped ComplexConjugate
noncomputable section

def linear (H q a : ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ range H, (w x:ℂ)*psi q (a*(8*x^4))

def amp (H n : ℕ) (v : Node) :=
  (kernelL v.1 : ℂ)*linear H v.1 v.2 (fun x => series (cap v.1 x n))

theorem amp_zero (H : ℕ) (v : Node) : amp H 0 v = 0 := by
  simp [amp,linear,cap,cut,series]

theorem incr_amp (H i j q a : ℕ) :
    incr (amp H) i j (q,a) = (kernelL q:ℂ) * linear H q a (jump q i j) := by
  simp only [incr,amp,linear,← mul_sub,← sum_sub_distrib,jump,Complex.ofReal_sub,sub_mul]

theorem ram_real {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    ((ram q u v).re:ℂ) = ram q u v := by
  rw [ram_formula hq]
  simp only [Complex.re_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem packet_re {T : Finset ℕ} (ht : ∀ d ∈ T, 0 < d) (H n : ℕ) :
    packet T (amp H n) (8*n+1) = (Arc.part H n T:ℂ) := by
  rw [packet,sum_nodes,Arc.part,Complex.ofReal_sum]
  apply sum_congr rfl
  intro q hq
  simp only [amp,linear,mul_sum,sum_mul,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Arc.segment,Arc.trace,Complex.ofReal_mul,Complex.ofReal_mul,ram_real (ht _ hq),ram,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have he : tone q (8*n+1) a = conj (psi q (a*(8*n+1))) := by
    rw [tone,psi,e_neg,Nat.cast_mul,mul_comm (a:ℝ)]
  rw [he,chord,cap]
  ring

theorem linear_gram (H : ℕ) {q : ℕ} (hq : 0 < q) (w : ℕ → ℝ) :
    ∑ a ∈ range q, ‖linear H q a w‖^2 =
    ∑ x ∈ range H, ∑ y ∈ range H,
      if 8*x^4 ≡ 8*y^4 [MOD q] then (q:ℝ)* (w x * w y) else 0 := by
  have h (a : ℕ) :
      ‖linear H q a w‖ = ‖∑ x ∈ range H, (w x:ℂ)*tone q a (8*x^4)‖ := by
    rw [← RCLike.norm_conj (linear H q a w),linear,map_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [map_mul,Complex.conj_ofReal,tone,e_neg,psi,Nat.cast_mul]
  simp_rw [h]
  apply Complex.ofReal_injective
  have he := gram hq (range H) (fun x => 8*x^4) (fun x => (w x:ℂ))
  rw [Complex.ofReal_sum,he]
  simp only [Complex.conj_ofReal,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> simp [mul_comm]


def meet (H q : ℕ) : ℝ :=
  ∑ x ∈ range H, ∑ y ∈ range H, if 8*x^4 ≡ 8*y^4 [MOD q] then 1 else 0

theorem meet_pos (H q : ℕ) : 0 ≤ meet H q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem linear_cost {N i b q : ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ red q, ∑ j ∈ range N, ‖linear H q a (jump q i j)‖^2) ≤
      (q:ℝ)* (4*((b:ℝ)+3))*meet H q := by
  rw [sum_comm]
  apply le_trans (b := ∑ j ∈ range N, ∑ a ∈ range q, ‖linear H q a (jump q i j)‖^2)
  · apply sum_le_sum
    intro j _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  simp_rw [linear_gram H hq]
  rw [sum_comm,meet,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases he : 8*x^4 ≡ 8*y^4 [MOD q]
  · simp only [if_pos he,← mul_sum,mul_one]
    exact mul_le_mul_of_nonneg_left (jump_product hn hi q x y) (by positivity)
  · simp [he]

theorem amp_cost {N i b q : ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ red q, ∑ j ∈ range N, ‖incr (amp H) i j (q,a)‖^2) ≤
      4*((b:ℝ)+3)*(meet H q / q) := by
  simp_rw [incr_amp,_root_.norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,← mul_sum]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (kernel_abs hq) 2)
    (linear_cost hn hi hq H)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_eq
  field_simp


theorem packet_cost {N i b D : ℕ} {T : Finset ℕ} (hn : N ≤ 2^b) (hi : i < b)
    (ht : T ⊆ Icc 1 D) (H : ℕ) :
    (∑ v ∈ nodes T, ∑ j ∈ range N, ‖incr (amp H) i j v‖^2) ≤
      4*((b:ℝ)+3)*∑ q ∈ T, meet H q / q := by
  have he : ∀ f : Node → ℝ, ∑ v ∈ nodes T, f v =
      ∑ q ∈ T, ∑ a ∈ red q, f (q,a) := by
    intro f
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    exact sum_nodes T (fun v => (f v:ℂ))
  rw [he,mul_sum]
  exact sum_le_sum fun _ h => amp_cost hn hi (mem_Icc.mp (ht h)).1 H

theorem tail_square {N b D U : ℕ} {T : Finset ℕ} (hn : N ≤ 2^b)
    (ht : T ⊆ Icc 1 D) (hu : 0 < U) (hD : D^2 ≤ U) (hs : 8*N ≤ U) (H : ℕ) :
    ∑ n ∈ range N, (Arc.part H n T)^2 ≤
      (b:ℝ)^2 * (64*U*(4*((b:ℝ)+3)*∑ q ∈ T, meet H q / q)) := by
  have h := maximal ht hu hD hs hn (amp_zero H)
    (fun i hi => packet_cost hn hi ht H)
  simp only [packet_re (fun d h => (mem_Icc.mp (ht (show d ∈ T from h))).1),
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  exact h

end
end Mesh

namespace Mesh
open Finset
noncomputable section

def tax (k : ℕ) := (k^k)^(2^k)

theorem tau_local {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) (a : ℕ) :
    (a+1)^k ≤ (if p < 2^k then k^k else 1)*p^a := by
  split
  · have hh : a+1 ≤ k*2^(a/k) := by
      have h := Nat.lt_mul_div_succ a hk
      exact le_trans h (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
    apply (Nat.pow_le_pow_left hh k).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self ..)))
  · rename_i h
    rw [one_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self : a+1 ≤ 2^a) k).trans
    rw [← pow_mul,mul_comm a k,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) _

theorem tau_bound {k : ℕ} (hk : 0 < k) (r : ℕ) : r.divisors.card^k ≤ tax k*r := by
  by_cases hr : r=0
  · simp [hr,zero_pow hk.ne']
  rw [Nat.card_divisors hr,← prod_pow]
  apply (prod_le_prod' (s:=r.primeFactors)
    (fun p hp => tau_local (Nat.prime_of_mem_primeFactors hp).two_le hk (r.factorization p))).trans
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hr,← prod_filter,prod_const]
  have hs : {p ∈ r.primeFactors | p < 2^k} ⊆ range (2^k) := fun _ h =>
    mem_range.mpr (mem_filter.mp h).2
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
    ((card_le_card hs).trans_eq (card_range _)))

theorem har_eq (D : ℕ) : har D = ∑ q ∈ Icc 1 D, 1/(q:ℝ) := by
  induction D with
  | zero => simp [har]
  | succ D ih =>
    rw [har,sum_range_succ,sum_Icc_succ_top (by omega),← ih,Nat.cast_add,Nat.cast_one,har]

def dupl (T : Finset ℕ) (x y : ℕ) :=
  ∑ q ∈ T, ((if 8*x^4 ≡ 8*y^4 [MOD q] then 1 else 0):ℝ)/q

theorem dupl_self {T : Finset ℕ} {D : ℕ} (ht : T ⊆ Icc 1 D) (x : ℕ) :
    dupl T x x ≤ har D := by
  rw [har_eq]
  simp only [dupl,if_pos (Nat.ModEq.refl _)]
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)

theorem dupl_off {T : Finset ℕ} {Z : ℕ} (hz : 0 < Z)
    (ht : ∀ q ∈ T, Z ≤ q) {x y : ℕ} (hxy : x ≠ y) :
    dupl T x y ≤ ((Int.natAbs ((8:ℤ)*y^4-8*x^4)).divisors.card:ℝ)/Z := by
  let m := Int.natAbs ((8:ℤ)*y^4-8*x^4)
  have h₀ : m ≠ 0 := by
    have h : 8*y^4 ≠ 8*x^4 := by
      exact fun he => hxy ((Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he.symm))
    unfold m
    exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
  let S := {q ∈ T | 8*x^4 ≡ 8*y^4 [MOD q]}
  have hs : S ⊆ m.divisors := by
    intro q hq
    have h := (mem_filter.mp hq).2.dvd
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (by push_cast at h; exact h),h₀⟩
  have he : dupl T x y = ∑ q ∈ S, 1/(q:ℝ) := by
    rw [dupl,show S = _ from rfl,sum_filter]
    apply sum_congr rfl
    intro q _
    split <;> simp
  rw [he]
  apply le_trans (b := ∑ _q ∈ S, 1/(Z:ℝ))
  · exact sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast ht q (mem_filter.mp hq).1)
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)


theorem meet_sum {T : Finset ℕ} {D Z V H : ℕ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hv : ∀ r ≤ 8*H^4, (Nat.divisors r).card ≤ V) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + (H:ℝ)^2*(V/(Z:ℝ)) := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + V/(Z:ℝ)))
  · refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    split
    · rename_i hxy
      subst y
      exact (dupl_self ht x).trans (le_add_of_nonneg_right (by positivity))
    · rename_i hxy
      rw [zero_add]
      have h₁ := Nat.pow_le_pow_left (mem_range.mp hx).le 4
      have h₂ := Nat.pow_le_pow_left (mem_range.mp hy).le 4
      have hh : Int.natAbs ((8:ℤ)*y^4-8*x^4) ≤ 8*H^4 := by
        have h₃ : (x:ℤ)^4 ≤ (H:ℤ)^4 := by exact_mod_cast h₁
        have h₄ : (y:ℤ)^4 ≤ (H:ℤ)^4 := by exact_mod_cast h₂
        have h₅ : (0:ℤ) ≤ (x:ℤ)^4 := by positivity
        have h₆ : (0:ℤ) ≤ (y:ℤ)^4 := by positivity
        have h₇ : |(8:ℤ)*y^4-8*x^4| ≤ 8*(H:ℤ)^4 := abs_le.mpr (by constructor <;> linarith)
        rw [← Int.natCast_natAbs] at h₇
        exact_mod_cast h₇
      exact (dupl_off hz hT hxy).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hv _ hh)) (by positivity))
  · simp_rw [sum_add_distrib,sum_ite_eq]
    simp [sum_const,card_range,nsmul_eq_mul]
    rw [sum_congr rfl (fun _ hx => if_pos (mem_range.mp hx)),sum_const,card_range,nsmul_eq_mul]
    ring_nf
    exact le_rfl

theorem meet_tax {T : Finset ℕ} {D Z V H k : ℕ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hk : 0 < k) (hv : tax k*(8*H^4) ≤ V^k) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + (H:ℝ)^2*(V/(Z:ℝ)) := by
  apply meet_sum ht hz hT
  intro r hr
  by_contra! h
  exact (Nat.pow_lt_pow_left h hk.ne').not_ge
    ((tau_bound hk _).trans ((Nat.mul_le_mul_left _ hr).trans hv))

end
end Mesh

namespace Moment
open Finset Wave Local Sift DivSum
noncomputable section

theorem depth_ex {q : ℕ} (hq : 0 < q) : ∃ t : ℕ, 0 < t ∧ q ∣ t^4 :=
  ⟨q,hq,dvd_pow_self _ (by decide)⟩

def height (q : ℕ) := if hq : 0 < q then Nat.find (depth_ex hq) else 1

theorem height_spec {q : ℕ} (hq : 0 < q) : 0 < height q ∧ q ∣ (height q)^4 := by
  rw [height,dif_pos hq]
  exact Nat.find_spec (depth_ex hq)

theorem height_le {q t : ℕ} (hq : 0 < q) (ht : 0 < t) (h : q ∣ t^4) : height q ≤ t := by
  rw [height,dif_pos hq]
  exact Nat.find_min' _ ⟨ht,h⟩

theorem height_sub {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    height q*d ≤ height d*q := by
  obtain ⟨s,rfl⟩ := hd
  have hs := Nat.pos_of_mul_pos_left hq
  have h₁ := height_spec (Nat.pos_of_mul_pos_right hq)
  have he : height (d*s) ≤ height d*s :=
    height_le hq (Nat.mul_pos h₁.1 hs) (by
      rw [mul_pow]; exact mul_dvd_mul h₁.2 (dvd_pow_self _ (by decide)))
  exact (Nat.mul_le_mul_right _ he).trans_eq (by ring)

theorem height_prime {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : p ∣ height q) :
    p ∣ q := by
  by_contra hn
  obtain ⟨k,hk⟩ := hd
  obtain ⟨h₁,h₂⟩ := height_spec hq
  rw [hk] at h₁
  rw [hk,mul_pow] at h₂
  have h₃ := Nat.pos_of_mul_pos_left h₁
  have he := height_le hq h₃ (((hp.coprime_iff_not_dvd.mpr hn).pow_left 4).symm.dvd_of_dvd_mul_left h₂)
  rw [hk] at he
  nlinarith [hp.two_le]

theorem height_roots {q : ℕ} (ho : q%2=1) (n : ℕ) :
    height q * (blocked n q).card ≤ q.divisors.card^2*q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero =>
      simp only [pow_zero,blocked_one,mul_one,Nat.divisors_one,card_singleton,one_pow]
      exact height_le (by decide) (by decide) (by decide)
    | succ k =>
      have h₂ := odd_dvd ho (dvd_pow_self p (Nat.succ_ne_zero k))
      have he := root_bound (k:=k+1) hp (by omega) n (k/4) (by omega)
      have ht : height (p^(k+1)) ≤ p^(k/4+1) := by
        apply height_le (by have := hp.pos; positivity) (by have := hp.pos; positivity)
        rw [← pow_mul]
        exact pow_dvd_pow p (by omega)
      apply (Nat.mul_le_mul ht he).trans
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega),Nat.divisors_prime_pow hp,
        card_map,card_range]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ k+1+1 by omega) 2)
  | coprime a b ha hb hc ih ih' =>
    have h₁ : 0 < a := by omega
    have h₂ : 0 < b := by omega
    have h₃ := height_spec h₁
    have h₄ := height_spec h₂
    have h₅ : height (a*b) ≤ height a*height b :=
      height_le (by positivity) (Nat.mul_pos h₃.1 h₄.1) (by rw [mul_pow]; exact mul_dvd_mul h₃.2 h₄.2)
    rw [blocked_mul h₁ h₂ hc,hc.card_divisors_mul]
    apply (Nat.mul_le_mul_right _ h₅).trans
    rw [mul_mul_mul_comm]
    exact (Nat.mul_le_mul (ih (odd_dvd ho (dvd_mul_right ..)))
      (ih' (odd_dvd ho (dvd_mul_left ..)))).trans_eq (by ring)


theorem class_total {e H : ℕ} (he : 0 < e) (hH : e ≤ H) (n : ℕ) :
    e*(rootsOn (range H) n e).card ≤ 2*H*(blocked n e).card := by
  let S := rootsOn (range H) n e
  let m := H/e+1
  have hs : ∀ x ∈ S, x%e ∈ blocked n e := by
    intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),?_⟩
    have hm : x%e ≡ x [MOD e] := Nat.mod_mod x e
    exact ((hm.pow 4).mul_left 8).trans (mem_filter.mp hx).2
  have hc : S.card ≤ ∑ _r ∈ blocked n e, m := by
    have ha : S.card = ∑ r ∈ blocked n e, #{x ∈ S | x%e=r} := by
      rw [sum_card_fiberwise_eq_card_filter S _ (fun x => x%e),filter_true_of_mem hs]
    rw [ha]
    apply sum_le_sum
    intro r _
    apply class_size he
    · intro x hx
      exact (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).trans (Nat.lt_mul_div_succ _ he)
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [sum_const,smul_eq_mul,mul_comm] at hc
  have hh : e*m ≤ 2*H := by
    rw [show e*m=e*(H/e)+e by unfold m; ring]
    have := Nat.mul_div_le H e
    omega
  exact (Nat.mul_le_mul_left _ hc).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hh)

theorem depth_div {e q H : ℕ} (ho : q%2=1) (hH : q ≤ H) (he : e ∈ q.divisors) (n : ℕ) :
    height q * (e*(rootsOn (range H) n e).card) ≤ q*(2*H*q.divisors.card^2) := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hq
  have h₁ := Nat.pos_of_dvd_of_pos hd hp
  have h₂ := height_sub hp hd
  have h₃ := height_roots (odd_dvd ho hd) n
  have h₄ := class_total h₁ ((Nat.le_of_dvd hp hd).trans hH) n
  have h₅ := Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hq hd)) 2
  apply Nat.le_of_mul_le_mul_left _ h₁
  calc
    _ = (height q*e)*(e*(rootsOn (range H) n e).card) := by ring
    _ ≤ (height e*q)*(2*H*(blocked n e).card) := Nat.mul_le_mul h₂ h₄
    _ = (height e*(blocked n e).card)*(q*(2*H)) := by ring
    _ ≤ (q.divisors.card^2*e)*(q*(2*H)) := Nat.mul_le_mul_right _ (h₃.trans (Nat.mul_le_mul_right _ h₅))
    _ = _ := by ring


def mass (H q n : ℕ) := ∑ x ∈ range H, Arc.trace n q x

theorem mass_eq (H q n : ℕ) :
    mass H q n = Arc.kernelL q * (traceR (range H) n q).re := by
  simp only [mass,Arc.trace,traceR,Complex.re_sum,mul_sum]

theorem mass_bound {H q : ℕ} (hq : 0 < q) (hH : q ≤ H) (n : ℕ) :
    (height q:ℝ) * |mass H q n| ≤ 2*H*((q.divisors.card:ℝ)^3) := by
  rw [mass_eq,abs_mul]
  by_cases ho : q%2=1
  swap
  · simp only [Arc.kernelL,Arc.char2,if_neg ho,zero_div,abs_zero,zero_mul,mul_zero]
    positivity
  have hs : (height q:ℝ) * ‖traceR (range H) n q‖ ≤
      q*(2*H*((q.divisors.card:ℝ)^3)) := by
    rw [trace_eq _ n hq]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
    rw [mul_sum]
    apply le_trans (b := ∑ _e ∈ q.divisors, (q:ℝ)*(2*H*(q.divisors.card:ℝ)^2))
    · apply sum_le_sum
      intro e he
      have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
      rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
        (by positivity : (0:ℝ) ≤ e * ((rootsOn (range H) n e).card:ℝ))) (by positivity))
      rw [one_mul]
      exact_mod_cast depth_div ho hH he n
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Mesh.kernel_abs hq)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_left_comm,one_div,inv_mul_le_iff₀ (by positivity)]
  exact hs

end
end Moment

namespace Moment
open Finset Wave Local
open scoped ComplexConjugate
noncomputable section

theorem rect (s d : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range (s*d), f k = ∑ u ∈ range s, ∑ j ∈ range d, f (u+s*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    simp_rw [add_comm (s*d)]

theorem mass_congr {q n m : ℕ} (hm : n ≡ m [MOD q]) (H : ℕ) :
    mass H q n = mass H q m := by
  unfold mass
  apply sum_congr rfl
  intro x _
  rw [Arc.trace,Arc.trace,ram_congr (Nat.ModEq.refl _) ((hm.mul_left _).add_right _)]

theorem ram_progress {q s : ℕ} (ho : q%2=1) (hs : ¬q ∣ s) (u t : ℕ) :
    ∑ j ∈ range q, ram q t (8*(u+s*j)+1) = 0 := by
  unfold ram
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  have hc : q.Coprime (a*8) :=
    (mem_red.mp ha).2.mul_right
      ((show q.Coprime 2 from (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right 3)
  have hd : ¬q ∣ a*8*s := fun h => hs (hc.dvd_of_dvd_mul_left h)
  have he (j : ℕ) : chord q a t (8*(u+s*j)+1) =
      chord q a t (8*u+1)*conj (psi q (j*(a*8*s))) := by
    rw [chord,chord,show a*(8*(u+s*j)+1)=a*(8*u+1)+j*(a*8*s) by ring,
      psi_add,map_mul]
    ring
  simp_rw [he]
  rw [← mul_sum,← map_sum,psi_ortho (by omega),if_neg hd,map_zero,mul_zero]

theorem mass_progress {q s : ℕ} (_hq : 0 < q) (hs : ¬q ∣ s) (u H : ℕ) :
    ∑ j ∈ range q, mass H q (u+s*j) = 0 := by
  by_cases ho : q%2=1
  · simp_rw [mass_eq,traceR]
    rw [← mul_sum,← Complex.re_sum,sum_comm]
    simp_rw [ram_progress ho hs u]
    simp
  · simp [mass_eq,Arc.kernelL,Arc.char2,ho]


variable {α : Type} [DecidableEq α]

def term (I : Finset α) (H : ℕ) (q : α → ℕ) (n : ℕ) := ∏ i ∈ I, mass H (q i) n

def paired (I : Finset α) (q : α → ℕ) := ∀ i ∈ I, q i ∣ ∏ j ∈ I.erase i, q j

omit [DecidableEq α] in
theorem term_congr {I : Finset α} {q : α → ℕ} {n m : ℕ} (he : n ≡ m [MOD I.prod q])
    (H : ℕ) : term I H q n = term I H q m :=
  prod_congr rfl fun _ hi => mass_congr (he.of_dvd (dvd_prod_of_mem q hi)) _

theorem term_zero {I : Finset α} {q : α → ℕ} (hq : ∀ i ∈ I, 0 < q i)
    (hn : ¬paired I q) (H : ℕ) :
    ∑ n ∈ range (I.prod q), term I H q n = 0 := by
  unfold paired at hn
  push Not at hn
  obtain ⟨i,hi,hd⟩ := hn
  let s := (I.erase i).prod q
  rw [← prod_erase_mul _ _ hi,rect]
  apply sum_eq_zero
  intro u _
  have he (j : ℕ) :
      term I H q (u+s*j) = term (I.erase i) H q u * mass H (q i) (u+s*j) := by
    have h : u+s*j ≡ u [MOD s] := by rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    rw [term,← prod_erase_mul _ _ hi]
    exact congrArg (· * mass H (q i) (u+s*j)) (term_congr (I:=I.erase i) (q:=q) h H)
  change ∑ j ∈ range (q i), term I H q (u+s*j) = 0
  simp_rw [he]
  rw [← mul_sum,mass_progress (hq i hi) hd,mul_zero]

theorem term_segment {I : Finset α} {q : α → ℕ} (hq : ∀ i ∈ I, 0 < q i)
    (hn : ¬paired I q) (H N : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, term I H q n ≤ B) :
    ∑ n ∈ range N, term I H q n ≤ (↑(I.prod q):ℝ)*B := by
  let P := I.prod q
  have hp : 0 < P := prod_pos hq
  conv_lhs => rw [← Nat.div_add_mod N P,sum_range_add,rect]
  have he (u j : ℕ) : term I H q (u+P*j) = term I H q u :=
    term_congr (show u+P*j ≡ u [MOD P] by rw [Nat.ModEq,Nat.add_mul_mod_self_left]) _
  simp_rw [he]
  rw [sum_comm,sum_eq_zero (f:=fun _ => ∑ u ∈ range P, term I H q u)
    (fun _ _ => term_zero hq hn _),zero_add]
  apply le_trans (sum_le_sum (g:=fun _ => B) (fun i _ => h _))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hp).le) hb


theorem half {R : ℕ} (hR : 0 < R) (h : ∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R) :
    ∃ s : ℕ, 0 < s ∧ s^2 ≤ R ∧ R ∣ s^3 := by
  induction R using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k=0
    · exact ⟨1,by simp [hk]⟩
    have h₂ := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (h p hp (dvd_pow_self _ hk))
    refine ⟨p^(k/2),pow_pos hp.pos _,?_,?_⟩
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    · rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
  | coprime a b ha hb hc ih ih' =>
    obtain ⟨u,hu,he,hd⟩ := ih (by omega) (fun p hp h₁ =>
      ((hc.of_dvd_left h₁).pow_left _).dvd_of_dvd_mul_right
        (h p hp (dvd_mul_of_dvd_left h₁ _)))
    obtain ⟨v,hv,hf,hg⟩ := ih' (by omega) (fun p hp h₁ =>
      ((hc.symm.of_dvd_left h₁).pow_left _).dvd_of_dvd_mul_left
        (h p hp (dvd_mul_of_dvd_right h₁ _)))
    exact ⟨u*v,Nat.mul_pos hu hv,by rw [mul_pow]; exact Nat.mul_le_mul he hf,
      by rw [mul_pow]; exact mul_dvd_mul hd hg⟩

theorem paired_cover {I : Finset α} {q : α → ℕ} {B r : ℕ}
    (hk : I.card = 2*r) (hq : ∀ i ∈ I, 0 < q i)
    (hb : ∀ i ∈ I, height (q i) ≤ B) (hm : paired I q) :
    ∃ s ∈ Icc 1 (B^r), ∀ i ∈ I, q i ∣ s^12 := by
  let g (i : α) := height (q i)
  have hg : 0 < I.prod g := prod_pos fun i hi => (height_spec (hq i hi)).1
  have hh : ∀ p : ℕ, p.Prime → p ∣ I.prod g → p^2 ∣ I.prod g := by
    intro p hp hd
    obtain ⟨i,hi,he⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
    have h₁ := height_prime hp (hq i hi) he
    obtain ⟨j,hj,h₂⟩ := (hp.prime.dvd_finsetProd_iff q).mp (h₁.trans (hm i hi))
    have h₃ : p ∣ g j := hp.dvd_of_dvd_pow
      (h₂.trans (height_spec (hq j (mem_of_mem_erase hj))).2)
    rw [sq,← prod_erase_mul _ g hi]
    exact mul_dvd_mul (h₃.trans (dvd_prod_of_mem _ hj)) he
  obtain ⟨s,hs,hs',hd⟩ := half hg hh
  have hlt : I.prod g ≤ (B^r)^2 := by
    apply (prod_le_prod' hb).trans
    rw [prod_const,hk,mul_comm 2,pow_mul]
  have hs'' : s ≤ B^r := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge (hs'.trans hlt)
  refine ⟨s,mem_Icc.mpr ⟨hs,hs''⟩,fun i hi => ?_⟩
  rw [show 12=3*4 by decide,pow_mul]
  exact (height_spec (hq i hi)).2.trans (pow_dvd_pow_of_dvd ((dvd_prod_of_mem g hi).trans hd) _)

end
end Moment

namespace Moment
open Finset
noncomputable section
open scoped Classical

def tuples (k : ℕ) (S : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => S)

theorem tuples_card (k : ℕ) (S : Finset ℕ) : (tuples k S).card = S.card^k := by
  simp [tuples,Fintype.card_piFinset]

theorem tuples_mem {k : ℕ} {S : Finset ℕ} {q : Fin k → ℕ} :
    q ∈ tuples k S ↔ ∀ i, q i ∈ S := Fintype.mem_piFinset

theorem band_size {S : Finset ℕ} {B V : ℕ} (hs : ∀ q ∈ S, 0 < q)
    (hb : ∀ q ∈ S, height q ≤ B) (hv : ∀ d ≤ B^4, (Nat.divisors d).card ≤ V) :
    S.card ≤ B*V := by
  have hh : S ⊆ (Icc 1 B).biUnion (fun t => (t^4).divisors) := by
    intro q hq
    obtain ⟨hp,hd⟩ := height_spec (hs q hq)
    exact mem_biUnion.mpr ⟨height q,mem_Icc.mpr ⟨hp,hb q hq⟩,
      Nat.mem_divisors.mpr ⟨hd,(pow_pos hp _).ne'⟩⟩
  apply ((card_le_card hh).trans card_biUnion_le).trans
  apply le_trans (b:=∑ _t ∈ Icc 1 B, V)
  · exact sum_le_sum fun _ h => hv _ (Nat.pow_le_pow_left (mem_Icc.mp h).2 4)
  · simp

theorem paired_size {S : Finset ℕ} {B V r : ℕ} (hs : ∀ q ∈ S, 0 < q)
    (hb : ∀ q ∈ S, height q ≤ B) (hv : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    #{q ∈ tuples (2*r) S | paired univ q} ≤ B^r*V^(2*r) := by
  have hh : {q ∈ tuples (2*r) S | paired univ q} ⊆
      (Icc 1 (B^r)).biUnion (fun t => tuples (2*r) (t^12).divisors) := by
    intro q hq
    obtain ⟨hq,hp⟩ := mem_filter.mp hq
    have h := tuples_mem.mp hq
    obtain ⟨t,ht,hd⟩ := paired_cover (r:=r) (by simp : (univ : Finset (Fin (2*r))).card = _)
      (fun i _ => hs _ (h i)) (fun i _ => hb _ (h i)) hp
    have h₀ : 0 < t := (mem_Icc.mp ht).1
    exact mem_biUnion.mpr ⟨t,ht,tuples_mem.mpr fun i =>
      Nat.mem_divisors.mpr ⟨hd i (mem_univ _),(pow_pos h₀ _).ne'⟩⟩
  apply ((card_le_card hh).trans card_biUnion_le).trans
  apply le_trans (b:=∑ _t ∈ Icc 1 (B^r), V^(2*r))
  · apply sum_le_sum
    intro t h
    rw [tuples_card]
    exact Nat.pow_le_pow_left (hv _ (Nat.pow_le_pow_left (mem_Icc.mp h).2 12)) _
  · simp

def band (H : ℕ) (S : Finset ℕ) (n : ℕ) := ∑ q ∈ S, mass H q n

theorem band_expand (H k : ℕ) (S : Finset ℕ) (n : ℕ) :
    band H S n ^ k = ∑ q ∈ tuples k S, term univ H q n := by
  simpa only [band,tuples,term,prod_const,card_univ,Fintype.card_fin] using
    (prod_univ_sum (fun _ : Fin k => S) (fun _ q => mass H q n))


theorem term_max {H k : ℕ} {S : Finset ℕ} {M : ℝ} (hm : ∀ d ∈ S, ∀ n, |mass H d n| ≤ M)
    {q : Fin k → ℕ} (hq : q ∈ tuples k S) (n : ℕ) : term univ H q n ≤ M^k := by
  apply (le_abs_self _).trans
  rw [term,Finset.abs_prod]
  apply le_trans (b:= ∏ _i : Fin k, M)
  · exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hm _ (tuples_mem.mp hq i) _
  · simp

theorem band_moment {H N r Q B V : ℕ} {S : Finset ℕ} {M : ℝ} (hm₀ : 0 ≤ M)
    (hm : ∀ d ∈ S, ∀ n, |mass H d n| ≤ M)
    (hs : S ⊆ Icc 1 Q) (hb : ∀ q ∈ S, height q ≤ B)
    (hv : ∀ d ≤ B^4, (Nat.divisors d).card ≤ V)
    (hw : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    (∑ n ∈ range N, band H S n ^ (2*r)) ≤
      ((B:ℝ)^r*V^(2*r)*N + (B*V:ℝ)^(2*r)*Q^(2*r))*M^(2*r) := by
  have h₀ : ∀ q ∈ S, 0 < q := fun _ h => (mem_Icc.mp (hs h)).1
  let A := {q ∈ tuples (2*r) S | paired univ q}
  have h₁ : A.card ≤ B^r*V^(2*r) := paired_size h₀ hb hw
  have h₂ : (tuples (2*r) S).card ≤ (B*V)^(2*r) := by
    rw [tuples_card]; exact Nat.pow_le_pow_left (band_size h₀ hb hv) _
  simp_rw [band_expand]
  rw [sum_comm]
  apply le_trans (b := ∑ q ∈ tuples (2*r) S,
    ((if paired univ q then (N:ℝ) else 0) + (Q:ℝ)^(2*r))*M^(2*r))
  · refine sum_le_sum fun q hq => ?_
    split
    · apply le_trans (sum_le_sum (s:=range N) fun n _ => term_max hm hq n)
      rw [sum_const,nsmul_eq_mul,card_range]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · rename_i hp
      rw [zero_add]
      apply (term_segment (fun i _ => h₀ _ (tuples_mem.mp hq i)) hp H N
        (by positivity) (term_max hm hq)).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : (∏ i, q i) ≤ ∏ _i : Fin (2*r), Q :=
        prod_le_prod' fun i _ => (mem_Icc.mp (hs (tuples_mem.mp hq i))).2
      simp at h
      exact_mod_cast h
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : (A.card:ℝ) ≤ (B:ℝ)^r*V^(2*r) := by exact_mod_cast h₁
  have hh' : ((tuples (2*r) S).card:ℝ) ≤ (B*V:ℝ)^(2*r) := by exact_mod_cast h₂
  exact add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right hh' (by positivity))

end
end Moment

namespace Moment
open Finset
noncomputable section

def order (i : ℕ) := 399999999/(i+1)+1
def tier (i : ℕ) := min (4*(i+1)) 400000000

theorem order_bounds {i : ℕ} (hi : 512 ≤ i) (hi' : i ≤ 400000000) :
    1 ≤ order i ∧ order i ≤ 800000 ∧
    400000000 ≤ (i+1)*order i ∧ (i+1)*order i ≤ 800000000 ∧
    tier i*(2*order i) ≤ 4000000000 := by
  have hr := Nat.lt_mul_div_succ 399999999 (Nat.succ_pos i)
  have hs := Nat.mul_div_le 399999999 (i+1)
  have hu : (i+1)*order i ≤ 399999999+(i+1) := by
    unfold order
    rw [Nat.mul_succ]
    omega
  change 399999999 < (i+1)*order i at hr
  refine ⟨Nat.succ_pos _,?_,hr,by omega,?_⟩
  · have hh := Nat.mul_le_mul_right (399999999/(i+1)) (show 513 ≤ i+1 by omega)
    unfold order
    omega
  · by_cases h : order i ≤ 5
    · apply le_trans (Nat.mul_le_mul (min_le_right ..) (Nat.mul_le_mul_left 2 h))
      decide
    · have hh := Nat.mul_le_mul_left (i+1) (show 6 ≤ order i by omega)
      have hl : i+1 ≤ 100000000 := by omega
      apply le_trans (Nat.mul_le_mul_right _ (min_le_left ..))
      rw [show 4*(i+1)*(2*order i) = 8*((i+1)*order i) by ring]
      omega

theorem band_alg {K H N : ℝ} {i r m : ℕ} (hk : 2 ≤ K) (hn : K^4400000000 ≤ N)
    (hh : 0 < H) (hr : r ≤ 800000) (hl : 400000000 ≤ (i+1)*r)
    (hm : m*(2*r) ≤ 4000000000) :
    K^380000000 * ((K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^m)^(2*r)) *
      (H*K^4/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : 380000001+(i+1)*r+2*r+9*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have hb : 380000001+(i+2)*(2*r)+m*(2*r)+9*(2*r) ≤ 4400000000 + i*(2*r) := by
    rw [add_mul i 2]
    omega
  have h₁ : K^380000001*(K^(i+1))^r*K^(2*r)*(K^9)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have h₂ : K^380000001*(K^(i+1)*K)^(2*r)*(K^m)^(2*r)*(K^9)^(2*r) ≤ N*(K^i)^(2*r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (K^i)^(2*r)))
    rw [← pow_succ]
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' hb
  have hn' : 0 ≤ N := (by positivity : 0 ≤ K^4400000000).trans hn
  let A := (K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^m)^(2*r)
  have hc : K^380000000 * A * (K^9)^(2*r) ≤ N*(K^i)^(2*r) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ hn'
    have h₄ := mul_le_mul_of_nonneg_right hk
      (by unfold A; positivity : 0 ≤ K^380000000*A*(K^9)^(2*r))
    rw [show K^380000001=K*K^380000000 from pow_succ' K _] at h₂ h₃
    unfold A at *
    linarith only [h₂,h₃,h₄]
  change K^380000000*A*_ ≤ _
  rw [show H*K^4/K^i=K^9/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


def taxOK (K : ℕ) := ∀ d ≤ K^20000000000, (Nat.divisors d).card ≤ K

theorem tax_late {K : ℕ} (h : Mesh.tax 20000000001 ≤ K) : taxOK K := by
  intro r hr
  have hh := (Mesh.tau_bound (by decide : 0 < 20000000001) r).trans (Nat.mul_le_mul h hr)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by decide : 20000000001 ≠ 0)).not_ge hh

theorem band_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 2 ≤ K) (hx : taxOK K) (hn : K^4400000000 ≤ N)
    (hh : 0 < H) (hi : 512 ≤ i) (hi' : i ≤ 400000000)
    (hs : S ⊆ Icc 1 (K^(tier i))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^380000000*W.card ≤ N := by
  let r := order i
  have hk' : 0 < K := by omega
  obtain ⟨_,hr,hl,hu,ht⟩ := order_bounds hi hi'
  have hv : ∀ d ≤ (K^(i+1))^4, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^4/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (le_trans (min_le_right ..) (by decide))))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ height d by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    apply (mass_bound hd₀ (hs' _ hd) _).trans
    rw [show (H:ℝ)*K^4=K*H*(K:ℝ)^3 by ring]
    gcongr; exact_mod_cast hk
  have hu' := band_moment (N:=N) (by positivity) hm hs (fun d h => (hb d h).2) hv hv'
  have hr' := band_alg (by exact_mod_cast hk : (2:ℝ) ≤ K)
    (by exact_mod_cast hn : (K:ℝ)^4400000000 ≤ N) (by positivity : (0:ℝ) < H) hr hl ht
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^380000000))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc

end
end Moment

namespace Moment
open Finset
noncomputable section
open scoped Classical

def levels := Icc 512 400000000
def pile (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K (height q)=i}

theorem level_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^400000000) :
    Nat.log K (height q) ∈ levels := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  have hd := Nat.le_of_dvd (pow_pos (height_spec hq).1 4) (height_spec hq).2
  have he : K^512 ≤ height q := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    rw [← pow_mul] at h'
    exact h'.not_ge (hl.trans hd)
  have hh : height q ≤ q := height_le hq hq (dvd_pow_self _ (by decide))
  exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk he,(Nat.log_mono_right (hh.trans hu)).trans_eq
    (Nat.log_pow hk _)⟩

theorem pile_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^400000000) (hq : q ∈ pile K S i) :
    q ∈ Icc 1 (K^tier i) ∧ K^i ≤ height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  have h₀ := height_spec hp
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk (height q)).le
  refine ⟨mem_Icc.mpr ⟨hp,?_⟩,Nat.pow_log_le_self _ h₀.1.ne',hh⟩
  have he := (Nat.le_of_dvd (pow_pos h₀.1 4) h₀.2).trans (Nat.pow_le_pow_left hh 4)
  rw [← pow_mul,mul_comm _ 4] at he
  unfold tier
  rcases le_total (4*(Nat.log K (height q)+1)) 400000000 with h₁|h₁
  · rwa [min_eq_left h₁]
  · rw [min_eq_right h₁]
    exact (hs _ h).2

theorem levels_card {K : ℕ} (hk : 400000001 ≤ K) : levels.card ≤ K := by
  rw [levels,Nat.card_Icc]
  omega

theorem multi_rare {K H N : ℕ} {S : Finset ℕ}
    (hk : 400000001 ≤ K) (hx : taxOK K) (hn : K^4400000000 ≤ N)
    (hh : K^400000000 ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^400000000) :
    ∃ W : Finset ℕ, K^379999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (pile K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ levels) : K^380000000*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply band_rare (S:=pile K S i) hk' hx hn hp h₁ h₂
    · exact fun _ h => (pile_bounds hk' hs h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
    · exact fun _ h => (pile_bounds hk' hs h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨levels.biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (levels_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ levels) : |band H (pile K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ levels, band H (pile K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K (height q))
      (fun q h => level_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (levels.card:ℝ) ≤ K by exact_mod_cast levels_card hk) (by positivity))
  apply le_of_eq
  field_simp


theorem unweight_one {n H q : ℕ} (hn : 2*H^4 ≤ n) (hh : 0 < H) (hq : 0 < q) :
    |(∑ x ∈ range H, Arc.segment n q x)-mass H q n * Arc.series (8*n).sqrt|
      ≤ 2*(q:ℝ)/H := by
  rw [mass,sum_mul,← sum_sub_distrib]
  apply le_trans (b := (H:ℝ) * (2*(q:ℝ)/H^2))
  · apply Local.abs_range
    intro i hi
    rw [Arc.segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd : H^2 ≤ Arc.cut n i := by
      have := Nat.pow_le_pow_left hi.le 4
      rw [Arc.cut,Nat.le_sqrt',← pow_mul,show 2*2=4 by decide]
      omega
    have hd' : Arc.cut n i / q ≤ (8*n).sqrt := (Nat.div_le_self ..).trans
      (Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n))
    apply le_trans (mul_le_mul (Arc.trace_abs _ _ _) (Arc.series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (H:ℝ)^2 < q * (↑(Arc.cut n i / q:ℕ) + (1:ℝ)) := by
      exact_mod_cast hd.trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  · exact le_of_eq (by field_simp)

theorem unweight {n H R : ℕ} {S : Finset ℕ} (hn : 2*H^4 ≤ n) (hh : 0 < H)
    (hs : S ⊆ Icc 1 R) :
    |Arc.part H n S - band H S n * Arc.series (8*n).sqrt| ≤ 2*(R:ℝ)^2/H := by
  rw [Arc.part,band,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ _q ∈ S, 2*(R:ℝ)/H)
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hq)
    apply (unweight_one hn hh hl).trans
    gcongr
  rw [sum_const,nsmul_eq_mul,show 2*(R:ℝ)^2/H = R*(2*(R:ℝ)/H) by ring]
  have hc : S.card ≤ R := by simpa using card_le_card hs
  gcongr

theorem unweight_small {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : H=K^1000000000)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^400000000)) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := by rw [hh]; positivity
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^400000000):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hh]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by decide)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith

end
end Moment

namespace Moment
open Finset
noncomputable section

theorem outer_alg {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^400000000 ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^400000000)) :
    K^380000000 * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^400000000).trans hh
  have ht : H*K ≤ H^2*(K/K^400000000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^400000000) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^380000000 * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^400000000)))) ) := by gcongr
    _ = (K^380000000*K^10*8192/K^400000000)*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^380000000*K^10)).trans
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ hk' (by decide)
    _ = _ := one_mul _

theorem outer_rare {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : taxOK K)
    (hh : H=K^1000000000) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^400000000 ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^380000000*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := by rw [hh]; positivity
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^380000000)
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    rw [hh,← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by decide)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^400000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right kp (by decide)
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_alg (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h


theorem tail_clear {H K E : ℕ} {x y : ℝ} (hk : 400000001 ≤ K)
    (hh : 0 < H) (he : E ≤ K)
    (hx : |x| ≤ 3*H/(K:ℝ)^4) (hy : |y| ≤ (H:ℝ)/K^3) :
    -(H:ℝ) < 8*E*(x+y) := by
  have hp : 0 < (K:ℝ) := by positivity
  have h : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have h₀ : 1 ≤ (K:ℝ) := by linarith
  have he' : (E:ℝ) ≤ K := by exact_mod_cast he
  have ht : 3*(H:ℝ)/K^4 ≤ (H:ℝ)/K^3 := by
    field_simp
    linarith
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hy).1
  have hh' : (0:ℝ) < H := by positivity
  have h₃ : 8*(K:ℝ)*(2*(H/K^3)) < H := by
    field_simp
    nlinarith
  apply lt_of_lt_of_le (b:=8*(E:ℝ)*(-(2*(H/(K:ℝ)^3))))
  · have h₄ := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2*(H/(K:ℝ)^3))
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem collect {K H N : ℕ} {W V S : Finset ℕ}
    (hk : 400000001 ≤ K) (hh : H=K^1000000000) (hn : K^4400000000 ≤ N)
    (hw : K^379999999*W.card ≤ N) (hv : K^380000000*V.card ≤ N)
    (hs : ∀ n ∈ S, n ∉ W → n ∉ V → n < 2*H^4) :
    K^370000000*S.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : S ⊆ (range (2*H^4) ∪ W) ∪ V := by
    intro n h
    simp only [mem_union,mem_range]
    by_cases h₁ : n ∈ W
    · tauto
    by_cases h₂ : n ∈ V
    · tauto
    exact .inl (.inl (hs n h h₁ h₂))
  have h₁ := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_range] at h₁
  have h₂ : 4*K^370000000*(2*H^4) ≤ N := by
    rw [hh,← pow_mul,show 4*K^370000000*(2*K^(1000000000*4)) =
      8*(K^370000000*K^(1000000000*4)) by ring,← pow_add]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 8 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ : 4*K^370000000 ≤ K^379999999 := by
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₄ := h₃.trans (Nat.pow_le_pow_right hp (show 379999999 ≤ 380000000 by decide))
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hw
  have h₆ := (Nat.mul_le_mul_right _ h₄).trans hv
  linarith only [h₂,h₅,h₆,Nat.mul_le_mul_left (4*K^370000000) h₁,Nat.zero_le N]

end
end Moment

namespace Moment
open Finset Sift
noncomputable section
open scoped Classical

theorem size_j {j : ℕ} (hj : 12 ≤ j) :
    120*(j+12)+1 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem starter {w K H : ℕ} (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : H=K^1000000000) :
    ∃ T : Finset ℕ, ∃ E ≤ K, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → ¬GoalAt n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Arc.thin_tail (j+12)
  refine ⟨T,_,he,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [hh,← pow_mul,← pow_mul,← sq K,← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  intro n D hn hd hf
  push_cast
  exact ht' n H D hn hsize hd hf


theorem mass_count {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K) (hx : taxOK K)
    (hh : H=K^1000000000) (hn : K^4400000000 ≤ N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^370000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK hk hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^400000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^400000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hS' : S ⊆ Icc 1 (K^400000000) := by
    intro q h
    exact mem_Icc.mpr ⟨(Nat.one_le_pow 2048 _ hp).trans (hS q h).1,(hS q h).2⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^400000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  obtain ⟨W,hW,h₁⟩ := multi_rare hk hx hn
    (show K^400000000 ≤ H by rw [hh]; exact Nat.pow_le_pow_right hp (by decide)) hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^380000000*V.card ≤ N := outer_rare (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply collect hk hh hn hW hv
  intro n hf' hnW hnV
  obtain ⟨hn₁,hn₂⟩ := hf n hf'
  by_contra! h
  have h₂ := unweight_small (by omega : 2 ≤ K) hh h hS' (h₁ n (mem_range.mpr hn₁) hnW)
  have h₃ : |Arc.part H n L| ≤ (H:ℝ)/K^3 :=
    le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
  have h₄ := tail_clear hk hp' he h₂ h₃
  have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
    sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
  rw [h₅] at h₄
  have hd₁ : (8*n).sqrt ≤ D := by
    have hh' := Nat.sqrt_le (8*n)
    by_contra! hlt
    have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [sq (8*n).sqrt] at hlt'
    omega
  exact h₄.not_ge (hT n D (by omega) hd₁ hn₂)

end
end Moment

namespace Moment
open Finset Wave

theorem param_big {w : ℕ} (hw : 4096 ≤ w) :
    4400000000*(w+1)+3 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide +kernel
  | succ w _ ih =>
    rw [pow_succ]
    omega

theorem count_dyadic {X w b T : ℕ} (ht : Mesh.tax 20000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4400000000*w ≤ b) (hb' : b < 4400000000*(w+1)) (hx : X < 2^b) :
    (2^w)^370000000*(bad X).card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param_big hw
  have hk : 400000001 ≤ K := by unfold K; omega
  have ht'' : taxOK K := tax_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4400000000 ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let F := (bad X).image Nat.succ
  have hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact ⟨lt_of_le_of_lt (mem_range.mp hm) hx,h⟩
  have he := mass_count hw (show K=2^w from rfl) hk ht'' rfl h₁
    (show N ≤ 2^b from le_rfl) (by unfold K; omega) h₂
    (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hf
  unfold F at he
  rwa [card_image_of_injective _ Nat.succ_injective] at he

theorem finish_twelfth {B X w b : ℕ} (hw : 4096 ≤ w)
    (hb : b < 4400000000*(w+1)) (hx : 2^b ≤ 2*X)
    (hX : X < 2^b) (h : (2^w)^370000000*B ≤ 2^b) :
    B^12 ≤ X^11 := by
  have hx' : X ≤ 2^((w*370000000-1)*12) :=
    hX.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₀ : 2^(w*370000000-1)*B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    exact h.trans hx
  have h₁ := Nat.pow_le_pow_left h₀ 12
  rw [mul_pow,← pow_mul] at h₁
  have hp : 0 < X := by
    have : 0 < 2^b := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact ((Nat.mul_le_mul_right _ hx').trans h₁).trans_eq (pow_succ' X 11)

theorem exceptional_twelfth :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^12 ≤ X^11 := by
  obtain ⟨T,hT,hT'⟩ : ∃ T : ℕ, Mesh.tax 20000000001 ≤ T ∧ 4096 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4400000000*T),?_⟩
  intro X hx
  let b := Nat.log 2 X+1
  let w := b/4400000000
  have hl : 4400000000*T ≤ b := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have ht : T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4400000000*w ≤ b := Nat.mul_div_le _ _
  have hb' : b < 4400000000*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2^b ≤ 2*X := by
    rw [show b = _+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by
      exact (lt_of_lt_of_le (by positivity) hx).ne'))
  exact finish_twelfth (hT'.trans ht) hb' h₂ h₁
    (count_dyadic hT (hT'.trans ht) ht hb hb' h₁)
end Moment


namespace Repeat
open Finset Local Sift Moment DivSum
noncomputable section

theorem unramified {p n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hn : ¬ p ∣ 8*n+1) (k : ℕ) :
    (blocked n (p^(k+1))).card ≤ 4 := by
  induction k with
  | zero => simpa using root_bound (k:=1) hp h₂ n 0 (by decide)
  | succ k ih =>
    rw [pow_succ _ (k+1),unique_lift hp h₂ hn (dvd_pow_self _ (by omega)) (pow_pos hp.pos _)]
    exact ih

theorem split_root {d : ℕ} (ho : d%2=1) (n : ℕ) :
    ∃ s ∈ d.divisors, (∀ p : ℕ, p.Prime → p ∣ s → p ∣ 8*n+1) ∧
      height s*(blocked n d).card ≤ d.divisors.card^2*s := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hn : p ∣ 8*n+1
    · refine ⟨p^k,Nat.mem_divisors.mpr ⟨dvd_refl _,(pow_pos hp.pos _).ne'⟩,
        fun q hq hd => ?_,height_roots ho n⟩
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]
      exact hn
    have h₁ : height 1 ≤ 1 := height_le (by decide) (by decide) (by decide)
    refine ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(pow_pos hp.pos _).ne'⟩,
      fun q hq hd => (hq.not_dvd_one hd).elim,?_⟩
    rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_one]
    cases k with
    | zero => simpa using h₁
    | succ k =>
      have := odd_dvd ho (dvd_pow_self p (Nat.succ_ne_zero k))
      exact (Nat.mul_le_mul h₁ (unramified hp (by omega) hn k)).trans
        (Nat.pow_le_pow_left (show 2 ≤ k+1+1 by omega) 2)
  | coprime a b ha hb hc ih ih' =>
    obtain ⟨s,hs,h₁,h₂⟩ := ih (odd_dvd ho (dvd_mul_right ..))
    obtain ⟨t,ht,h₃,h₄⟩ := ih' (odd_dvd ho (dvd_mul_left ..))
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    have hu := (Nat.mem_divisors.mp hs).1
    have hv := (Nat.mem_divisors.mp ht).1
    refine ⟨s*t,Nat.mem_divisors.mpr ⟨mul_dvd_mul hu hv,by positivity⟩,
      fun p hp hd => (hp.dvd_mul.mp hd).elim (h₁ p hp) (h₃ p hp),?_⟩
    have h₅ := Nat.pos_of_dvd_of_pos hu ha'
    have h₆ := Nat.pos_of_dvd_of_pos hv hb'
    have h₇ := height_spec h₅
    have h₈ := height_spec h₆
    have h₉ : height (s*t) ≤ height s*height t :=
      height_le (by positivity) (Nat.mul_pos h₇.1 h₈.1) (by rw [mul_pow]; exact mul_dvd_mul h₇.2 h₈.2)
    rw [blocked_mul ha' hb' hc,hc.card_divisors_mul]
    apply (Nat.mul_le_mul_right _ h₉).trans
    rw [mul_mul_mul_comm]
    exact (Nat.mul_le_mul h₂ h₄).trans_eq (by ring)


theorem support {s M A : ℕ} (hs : 0 < s) (ha : 0 < A)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ M) :
    ∃ v : ℕ, 0 < v ∧ v^A ≤ s ∧ s ∣ (M*v)^A := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k=0
    · subst k
      exact ⟨1,by simp⟩
    have hd := h p hp (dvd_pow_self _ hk)
    refine ⟨p^(k/A),pow_pos hp.pos _,?_,?_⟩
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self ..)
    · have hv := pow_dvd_pow_of_dvd (mul_dvd_mul_right hd (p^(k/A))) A
      apply dvd_trans _ hv
      rw [← pow_succ',← pow_mul,mul_comm _ A]
      exact pow_dvd_pow _ (Nat.lt_mul_div_succ k ha).le
  | coprime a b ha' hb' hc ih ih' =>
    obtain ⟨u,hu,hu',hd⟩ := ih (by omega) (fun p hp hh => h p hp (dvd_mul_of_dvd_left hh _))
    obtain ⟨v,hv,hv',he⟩ := ih' (by omega) (fun p hp hh => h p hp (dvd_mul_of_dvd_right hh _))
    refine ⟨u*v,Nat.mul_pos hu hv,by rw [mul_pow]; exact Nat.mul_le_mul hu' hv',?_⟩
    exact hc.mul_dvd_of_dvd_of_dvd
      (hd.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left M (dvd_mul_right u v)) A))
      (he.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left M (dvd_mul_left v u)) A))

def ample (K : ℕ) := ∀ d ≤ K^10000000000000000000, (Nat.divisors d).card ≤ K

def listS (K n : ℕ) :=
  (Icc 1 K).biUnion fun v => (((8*n+1)*v)^1000000000).divisors

theorem list_size {K n : ℕ} (hk : 10 ≤ K) (hx : ample K) (hn : n < K^4860000000) :
    (listS K n).card ≤ K^2 := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _v ∈ Icc 1 K, K)
  · apply sum_le_sum
    intro v hv
    have hp : 0 < K := by omega
    have hh : 8*n+1 ≤ K^4860000001 := by
      rw [pow_succ]
      exact (show 8*n+1 ≤ K^4860000000*10 by omega).trans (Nat.mul_le_mul_left _ hk)
    apply hx
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul hh (mem_Icc.mp hv).2) 1000000000).trans
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  · simp [sq]

theorem list_pos {K n s : ℕ} (hs : s ∈ listS K n) : 0 < s := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hs
  exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)

theorem list_contains {K n s : ℕ} (hs : 0 < s) (hv : s ≤ K^1000000000)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ 8*n+1) : s ∈ listS K n := by
  obtain ⟨v,hv',he,hd⟩ := support hs (by decide : 0 < 1000000000) h
  have hv₁ : v ≤ K := le_of_not_gt fun h => (Nat.pow_lt_pow_left h
    (by decide : 1000000000 ≠ 0)).not_ge (he.trans hv)
  exact mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨hv',hv₁⟩,Nat.mem_divisors.mpr ⟨hd,by positivity⟩⟩


def budget (K n q : ℕ) := K^60 + ∑ s ∈ listS K n, if s ∣ q then s else 0

theorem root_charge {q e K : ℕ} (_hk : 0 < K) (hq : q ≤ K^1000000000)
    (ho : q%2=1) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (blocked n e).card ≤ budget K n q * q.divisors.card^2 := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  obtain ⟨s,hs,h₁,h₂⟩ := split_root (odd_dvd ho hd) n
  have hd' := (Nat.mem_divisors.mp hs).1.trans hd
  have hp := Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hq')
  obtain ⟨hv,hw⟩ := height_spec hp
  have ha : K^12*s ≤ height s * budget K n q := by
    by_cases hl : s ≤ K^48
    · apply (Nat.mul_le_mul_left _ hl).trans
      rw [← pow_add]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hv)
    have hh : K^12 ≤ height s := by
      by_contra! hh
      have h₀ := Nat.pow_lt_pow_left hh (by decide : 4 ≠ 0)
      rw [← pow_mul] at h₀
      exact hl ((Nat.le_of_dvd (pow_pos hv 4) hw).trans h₀.le)
    have hm := list_contains hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq') hd').trans hq) h₁
    apply Nat.mul_le_mul hh
    apply le_trans _ (Nat.le_add_left _ _)
    have h₀ := single_le_sum (f:=fun a : ℕ => if a ∣ q then a else 0)
      (fun _ _ => Nat.zero_le _) hm
    rwa [if_pos hd'] at h₀
  have ht := Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hq' hd)) 2
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    _ = K^12*(height s * (blocked n e).card) := by ring
    _ ≤ K^12*(e.divisors.card^2*s) := Nat.mul_le_mul_left _ h₂
    _ = (K^12*s)*e.divisors.card^2 := by ring
    _ ≤ (height s * budget K n q)*q.divisors.card^2 := Nat.mul_le_mul ha ht
    _ = _ := by ring

theorem term_charge {q H e K : ℕ} (hk : 0 < K) (hq : q ≤ K^1000000000)
    (ho : q%2=1) (hH : q ≤ H) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (e*(rootsOn (range H) n e).card) ≤ budget K n q * (2*H*q.divisors.card^2) := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hq'
  have h₁ := class_total (Nat.pos_of_dvd_of_pos hd hp) ((Nat.le_of_dvd hp hd).trans hH) n
  apply (Nat.mul_le_mul_left _ h₁).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (root_charge hk hq ho he n)).trans_eq (by ring)
theorem charged {H q K : ℕ} (hk : 0 < K) (hh : q ≤ K^1000000000) (hq : 0 < q) (hH : q ≤ H) (n : ℕ) :
    (K:ℝ)^12 * |mass H q n| ≤ budget K n q*(2*H*((q.divisors.card:ℝ)^3))/q := by
  rw [mass_eq,abs_mul]
  by_cases ho : q%2=1
  swap
  · simp only [Arc.kernelL,Arc.char2,if_neg ho,zero_div,abs_zero,zero_mul,mul_zero]
    positivity
  have hs : (K:ℝ)^12 * ‖traceR (range H) n q‖ ≤
      budget K n q*(2*H*((q.divisors.card:ℝ)^3)) := by
    rw [trace_eq _ n hq]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
    rw [mul_sum]
    apply le_trans (b := ∑ _e ∈ q.divisors, (budget K n q:ℝ)*(2*H*(q.divisors.card:ℝ)^2))
    · apply sum_le_sum
      intro e he
      have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
      rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
        (by positivity : (0:ℝ) ≤ e * ((rootsOn (range H) n e).card:ℝ))) (by positivity))
      rw [one_mul]
      exact_mod_cast term_charge hk hh ho hH he n
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Mesh.kernel_abs hq)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_left_comm,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

end
end Repeat

namespace Repeat
open Finset Moment
noncomputable section

theorem multiple_sum {T : Finset ℕ} {R s : ℕ} (ht : T ⊆ Icc 1 R) (hs : 0 < s) :
    ∑ q ∈ T, ((if s ∣ q then (s:ℝ) else 0)/q) ≤ Mesh.har R := by
  have hq : {q ∈ T | s ∣ q} ⊆ (Icc 1 R).image (s*·) := by
    intro q h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨hp,hu⟩ := mem_Icc.mp (ht h)
    exact mem_image.mpr ⟨q/s,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hs,
      (Nat.div_le_self ..).trans hu⟩,Nat.mul_div_cancel' hd⟩
  have he : (∑ q ∈ T, (if s ∣ q then (s:ℝ) else 0)/q) =
      ∑ q ∈ T with s ∣ q, (s:ℝ)/q := by
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split <;> simp
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity)).trans
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hs h),Mesh.har_eq]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [Nat.cast_mul]; field_simp)

theorem square_sum {T : Finset ℕ} {R j : ℕ} (ht : T ⊆ Icc 1 R) (hj : 0 < j) :
    ∑ q ∈ T, (if j^2 ∣ q then 1/(q:ℝ) else 0) ≤ Mesh.har R/(j:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_of_eq_of_le _ (multiple_sum ht (pow_pos hj 2))
  apply sum_congr rfl
  intro q _
  split <;> simp; ring

theorem reciprocal_sum {L R : ℕ} (hl : 0 < L) :
    ∑ j ∈ Icc L R, 1/(j:ℝ)^2 ≤ 2/(L:ℝ) := by
  have h (j : ℕ) (hj : j ∈ Icc L R) : 1/(j:ℝ)^2 ≤ 2/j - 2/((j:ℝ)+1) := by
    have hp : (1:ℝ) ≤ j := by exact_mod_cast hl.trans_le (mem_Icc.mp hj).1
    have : 0 < (j:ℝ) := by linarith
    field_simp
    nlinarith
  by_cases he : R < L
  · rw [Icc_eq_empty_of_lt he,sum_empty]; positivity
  apply (sum_le_sum h).trans
  let f (i : ℕ) := 2/((L+i:ℕ):ℝ)
  rw [show Icc L R = Ico L (R+1) from (Ico_succ_right_eq_Icc L R).symm,sum_Ico_eq_sum_range]
  have hh (i : ℕ) : 2/((L+i:ℕ):ℝ)-2/(((L+i:ℕ):ℝ)+1) = f i - f (i+1) := by
    simp [f,add_assoc]
  simp_rw [hh]
  rw [sum_range_sub']
  simpa [f] using (sub_le_self (f 0) (by unfold f; positivity : 0 ≤ f (R+1-L)))

theorem heavy_square {K q : ℕ} (hq : 0 < q) (h : ¬q ≤ K^128*height q) :
    ∃ j ∈ Icc (K^64) q, j^2 ∣ q := by
  obtain ⟨a,j,hj,ha⟩ := Nat.sq_mul_squarefree q
  have hd : j^2 ∣ q := ⟨a,hj.symm⟩
  have ha' : a ∣ q := hj ▸ dvd_mul_left ..
  have hh := height_spec hq
  have hu := Nat.le_of_dvd hh.1 (ha.isRadical 4 _ (ha'.trans hh.2))
  have hl : K^64 ≤ j := by
    by_contra! hlt
    apply h
    rw [← hj] at *
    have he : j^2 ≤ K^128 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hlt.le 2
    exact Nat.mul_le_mul he hu
  exact ⟨j,mem_Icc.mpr ⟨hl,(Nat.le_self_pow (by decide) _).trans (Nat.le_of_dvd hq hd)⟩,hd⟩


theorem bad_sum {K R : ℕ} {T : Finset ℕ} (hk : 0 < K) (ht : T ⊆ Icc 1 R)
    (hb : ∀ q ∈ T, ¬q ≤ K^128*height q) :
    ∑ q ∈ T, 1/(q:ℝ) ≤ Mesh.har R*(2/(K:ℝ)^64) := by
  have hh : 0 ≤ Mesh.har R := sum_nonneg fun _ _ => by positivity
  apply le_trans (b := ∑ q ∈ T, ∑ j ∈ Icc (K^64) R, if j^2 ∣ q then 1/(q:ℝ) else 0)
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hq)
    obtain ⟨j,hj,hd⟩ := heavy_square hl (hb q hq)
    have hj' := Icc_subset_Icc_right hu hj
    apply le_trans _ (single_le_sum
      (f:=fun j : ℕ => if j^2 ∣ q then 1/(q:ℝ) else 0)
      (fun _ _ => by split <;> positivity) hj')
    rw [if_pos hd]
  rw [sum_comm]
  have he := reciprocal_sum (R:=R) (pow_pos hk 64)
  rw [Nat.cast_pow] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he hh)
  rw [mul_sum]
  refine sum_le_sum fun j h => ?_
  rw [mul_one_div]
  exact square_sum ht ((pow_pos hk 64).trans_le (mem_Icc.mp h).1)

theorem budget_sum {K R n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) :
    ∑ q ∈ T, (budget K n q:ℝ)/q ≤ 2*(K:ℝ)^3 := by
  have hp : 0 < K := by omega
  simp only [budget,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,Nat.cast_ite,Nat.cast_zero,
    add_div,sum_div,sum_add_distrib]
  rw [sum_comm (s:=T) (t:=listS K n)]
  have he : (∑ q ∈ T, (K:ℝ)^60/q) ≤ (K:ℝ)^3 := by
    rw [show (∑ q ∈ T, (K:ℝ)^60/q) = (K:ℝ)^60 * ∑ q ∈ T, 1/(q:ℝ) by
      rw [mul_sum]; simp only [mul_one_div]]
    apply le_trans (mul_le_mul_of_nonneg_left (bad_sum hp ht hb) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2/(K:ℝ)^64)) (by positivity))
    have hh : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    field_simp
    exact hh.trans (le_self_pow₀ (by linarith) (by decide))
  rw [two_mul]
  apply add_le_add he
  apply le_trans (b:= ∑ _s ∈ listS K n, (K:ℝ))
  · exact sum_le_sum fun _ h => (multiple_sum ht (list_pos h)).trans hr
  rw [sum_const,nsmul_eq_mul,pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_size hk hx hn) (by positivity)


theorem repeat_bound {K R H n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) (hR : R ≤ H) (hh : H=K^1000000000) :
    ∑ q ∈ T, |Moment.mass H q n| ≤ (H:ℝ)/K^4 := by
  have hp : 0 < K := by omega
  have hc (q) (h : q ∈ T) :
      (K:ℝ)^12 * |Moment.mass H q n| ≤ (budget K n q/q : ℝ) * (2*H*(K:ℝ)^3) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (ht h)
    have h₃ := (h₂.trans hR).trans_eq hh
    have h₄ := hx q (h₃.trans (Nat.pow_le_pow_right hp (by decide)))
    apply (charged hp h₃ h₁ (h₂.trans hR) n).trans
    rw [div_mul_eq_mul_div]
    gcongr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)^12)
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (budget_sum hk hx hn ht hb hr) (by positivity)).trans
  have h₅ : (10:ℝ) ≤ K := by exact_mod_cast hk
  have h₆ : 0 < H := by rw [hh]; positivity
  field_simp
  nlinarith

end
end Repeat

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

def repsNeeded (i : ℕ) := 849999999/(i-299)+1

theorem order6 {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ 850000000) :
    1 ≤ repsNeeded i ∧ repsNeeded i ≤ 500000 ∧
    850000000 + 300*repsNeeded i ≤ (i+1)*repsNeeded i ∧
    (i+1)*repsNeeded i ≤ 1850000000 := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ 849999999 hp
  have hs := Nat.mul_div_le 849999999 (i-299)
  have hv := Nat.mul_le_mul_right (849999999/(i-299)) h
  have hu : (i-299)*repsNeeded i ≤ 849999999+(i-299) := by
    unfold repsNeeded
    rw [Nat.mul_succ]
    omega
  change 849999999 < (i-299)*repsNeeded i at hr
  have ht : repsNeeded i ≤ 500000 := by unfold repsNeeded; omega
  refine ⟨Nat.succ_pos _,ht,?_⟩
  rw [show i+1=i-299+300 by omega,add_mul]
  omega


theorem band6_alg {K H N : ℝ} {i r : ℕ} (hk : 2 ≤ K) (hn : K^4850000000 ≤ N)
    (hh : 0 < H) (hr : r ≤ 500000) (hl : 850000000+300*r ≤ (i+1)*r)
    (hm : (i+1)*r ≤ 1850000000) :
    K^830000000 * ((K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : 830000001+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have hb : 830000001+(i+2)*(2*r)+(i+1)*(2*r)+137*(2*r) ≤ 4850000000 + i*(2*r) := by
    rw [add_mul i 2,add_mul i 1,one_mul,mul_left_comm i 2 r]
    rw [add_mul,one_mul] at hm
    omega
  have h₁ : K^830000001*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have h₂ : K^830000001*(K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)*(K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (K^i)^(2*r)))
    rw [← pow_succ]
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' hb
  have hn' : 0 ≤ N := (by positivity : 0 ≤ K^4850000000).trans hn
  let A := (K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)
  have hc : K^830000000 * A * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ hn'
    have h₄ := mul_le_mul_of_nonneg_right hk
      (by unfold A; positivity : 0 ≤ K^830000000*A*(K^137)^(2*r))
    rw [show K^830000001=K*K^830000000 from pow_succ' K _] at h₂ h₃
    unfold A at *
    linarith only [h₂,h₃,h₄]
  change K^830000000*A*_ ≤ _
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem ample_late {K : ℕ} (h : Mesh.tax 10000000000000000001 ≤ K) : ample K := by
  intro r hr
  have hh := (Mesh.tau_bound (by decide : 0 < 10000000000000000001) r).trans (Nat.mul_le_mul h hr)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by decide : 10000000000000000001 ≠ 0)).not_ge hh

theorem rare6 {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 2 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N)
    (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ 850000000)
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^830000000*W.card ≤ N := by
  let r := repsNeeded i
  have hk' : 0 < K := by omega
  obtain ⟨_,hr,hl,hu⟩ := order6 hi hi'
  have hv : ∀ d ≤ (K^(i+1))^4, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by omega)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast hk
  have hu' := band_moment (N:=N) (by positivity) hm hs (fun d h => (hb d h).2) hv hv'
  have hr' := band6_alg (by exact_mod_cast hk : (2:ℝ) ≤ K)
    (by exact_mod_cast hn : (K:ℝ)^4850000000 ≤ N) (by positivity : (0:ℝ) < H) hr hl hu
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^830000000))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc

end
end Repeat

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

def slots := Icc 2048 850000000
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^850000000) :
    Nat.log K q ∈ slots := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
      (Nat.log_mono_right hu).trans_eq (Nat.log_pow hk _)⟩

theorem slice_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^128*height q) (hq : q ∈ sliceAt K S i) :
    q ∈ Icc 1 (K^(i+1)) ∧ K^i ≤ K^128*height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk q).le
  refine ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.pow_log_le_self _ hp.ne').trans (hs _ h).2,?_⟩
  exact (height_le hp hp (dvd_pow_self _ (by decide))).trans hh


theorem slots_card {K : ℕ} (hk : 850000001 ≤ K) : slots.card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multi6 {K H N : ℕ} {S : Finset ℕ}
    (hk : 850000001 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N)
    (hh : K^850000000 ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^850000000) (hg : ∀ q ∈ S, q ≤ K^128*height q) :
    ∃ W : Finset ℕ, K^829999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ slots) : K^830000000*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply rare6 (S:=sliceAt K S i) hk' hx hn hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨slots.biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (slots_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ slots) : |band H (sliceAt K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ slots, band H (sliceAt K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K q)
      (fun q h => slot_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (slots.card:ℝ) ≤ K by exact_mod_cast slots_card hk) (by positivity))
  apply le_of_eq
  field_simp

theorem unweight6 {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : H=K^1000000000)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^850000000)) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := by rw [hh]; positivity
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^850000000):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hh]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by decide)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith


theorem medium {K H N : ℕ} {S : Finset ℕ}
    (hk : 850000001 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N) (hn' : N ≤ K^4860000000)
    (hh : H=K^1000000000) (hr : Mesh.har (K^850000000) ≤ (K:ℝ))
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^850000000) :
    ∃ W : Finset ℕ, K^829999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(K:ℝ)^4 := by
  have hp : 0 < K := by omega
  have hR : K^850000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right hp (by decide)
  have hS : S ⊆ Icc 1 (K^850000000) := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  obtain ⟨W,hW,h₁⟩ := multi6 (S:=A) hk hx hn hR (fun q h => hs q (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨W,hW,?_⟩
  intro n hN hw hn
  have ht : A ⊆ Icc 1 (K^850000000) := (filter_subset ..).trans hS
  have ht' : B ⊆ Icc 1 (K^850000000) := (filter_subset ..).trans hS
  have h₂ := unweight6 (by omega : 2 ≤ K) hh hn ht (h₁ n hN hw)
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht' (fun _ h => (mem_filter.mp h).2) hr hR hh)
  have h₄ := unweight6 (by omega : 2 ≤ K) hh hn ht' h₃
  have he : Arc.part H n A + Arc.part H n B = Arc.part H n S :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add h₂ h₄).trans_eq (by ring))


theorem outer_alg6 {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^850000000 ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^850000000)) :
    K^830000000 * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^850000000).trans hh
  have ht : H*K ≤ H^2*(K/K^850000000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^850000000) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^830000000 * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^850000000)))) ) := by gcongr
    _ = (K^830000000*K^10*8192/K^850000000)*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^830000000*K^10)).trans
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ hk' (by decide)
    _ = _ := one_mul _

theorem outer_rare6 {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^850000000 ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^830000000*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := by rw [hh]; positivity
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^830000000)
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    rw [hh,← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by decide)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^850000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right kp (by decide)
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_alg6 (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h


theorem tail_clear6 {H K E : ℕ} {x y : ℝ} (hk : 400000001 ≤ K)
    (hh : 0 < H) (he : E ≤ K)
    (hx : |x| ≤ 6*H/(K:ℝ)^4) (hy : |y| ≤ (H:ℝ)/K^3) :
    -(H:ℝ) < 8*E*(x+y) := by
  have hp : 0 < (K:ℝ) := by positivity
  have h : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have h₀ : 1 ≤ (K:ℝ) := by linarith
  have he' : (E:ℝ) ≤ K := by exact_mod_cast he
  have ht : 6*(H:ℝ)/K^4 ≤ (H:ℝ)/K^3 := by
    field_simp
    linarith
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hy).1
  have hh' : (0:ℝ) < H := by positivity
  have h₃ : 8*(K:ℝ)*(2*(H/K^3)) < H := by
    field_simp
    nlinarith
  apply lt_of_lt_of_le (b:=8*(E:ℝ)*(-(2*(H/(K:ℝ)^3))))
  · have h₄ := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2*(H/(K:ℝ)^3))
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem collect6 {K H N : ℕ} {W V S : Finset ℕ}
    (hk : 400000001 ≤ K) (hh : H=K^1000000000) (hn : K^4850000000 ≤ N)
    (hw : K^829999999*W.card ≤ N) (hv : K^830000000*V.card ≤ N)
    (hs : ∀ n ∈ S, n ∉ W → n ∉ V → n < 2*H^4) :
    K^820000000*S.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : S ⊆ (range (2*H^4) ∪ W) ∪ V := by
    intro n h
    simp only [mem_union,mem_range]
    by_cases h₁ : n ∈ W
    · tauto
    by_cases h₂ : n ∈ V
    · tauto
    exact .inl (.inl (hs n h h₁ h₂))
  have h₁ := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_range] at h₁
  have h₂ : 4*K^820000000*(2*H^4) ≤ N := by
    rw [hh,← pow_mul,show 4*K^820000000*(2*K^(1000000000*4)) =
      8*(K^820000000*K^(1000000000*4)) by ring,← pow_add]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 8 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ : 4*K^820000000 ≤ K^829999999 := by
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₄ := h₃.trans (Nat.pow_le_pow_right hp (show 829999999 ≤ 830000000 by decide))
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hw
  have h₆ := (Nat.mul_le_mul_right _ h₄).trans hv
  linarith only [h₂,h₅,h₆,Nat.mul_le_mul_left (4*K^820000000) h₁,Nat.zero_le N]

end
end Repeat

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

theorem count6 {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 850000001 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : K^4850000000 ≤ N) (hn' : N ≤ 2^b)
    (hn₂ : N ≤ K^4860000000) (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^820000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^850000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^850000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^850000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har (K^850000000) ≤ (K:ℝ) := by
    have hu : K^850000000 ≤ 2^b := (Nat.pow_le_pow_right hp
      (by decide : 850000000 ≤ 4850000000)).trans (hn.trans hn')
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by omega)))
  obtain ⟨W,hW,h₁⟩ := medium hk hx hn hn₂ hh hR hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^830000000*V.card ≤ N := outer_rare6 (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply collect6 (by omega) hh hn hW hv
  intro n hf' hnW hnV
  obtain ⟨hn₁,hn₂⟩ := hf n hf'
  by_contra! h
  have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
  have h₃ : |Arc.part H n L| ≤ (H:ℝ)/K^3 :=
    le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
  have h₄ := tail_clear6 (by omega) hp' he h₂ h₃
  have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
    sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
  rw [h₅] at h₄
  have hd₁ : (8*n).sqrt ≤ D := by
    have hh' := Nat.sqrt_le (8*n)
    by_contra! hlt
    have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [sq (8*n).sqrt] at hlt'
    omega
  exact h₄.not_ge (hT n D (by omega) hd₁ hn₂)

open Wave


theorem param6 {w : ℕ} (hw : 4096 ≤ w) :
    4850000000*(w+1)+3 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide +kernel
  | succ w _ ih =>
    rw [pow_succ]
    omega

theorem dyadic6 {X w b T : ℕ} (ht : Mesh.tax 10000000000000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4850000000*w ≤ b) (hb' : b < 4850000000*(w+1)) (hx : X < 2^b) :
    (2^w)^820000000*(bad X).card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param6 hw
  have hk : 850000001 ≤ K := by unfold K; omega
  have ht'' : ample K := ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4850000000 ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^4860000000 := by
    unfold K N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let F := (bad X).image Nat.succ
  have hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact ⟨lt_of_le_of_lt (mem_range.mp hm) hx,h⟩
  have he := count6 hw (show K=2^w from rfl) hk ht'' rfl h₁
    (show N ≤ 2^b from le_rfl) hN (by unfold K; omega) h₂
    (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hf
  unfold F at he
  rwa [card_image_of_injective _ Nat.succ_injective] at he

theorem finish_sixth {B X w b : ℕ} (hw : 4096 ≤ w)
    (hb : b < 4850000000*(w+1)) (hx : 2^b ≤ 2*X)
    (hX : X < 2^b) (h : (2^w)^820000000*B ≤ 2^b) :
    B^6 ≤ X^5 := by
  have hx' : X ≤ 2^((w*820000000-1)*6) :=
    hX.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₀ : 2^(w*820000000-1)*B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    exact h.trans hx
  have h₁ := Nat.pow_le_pow_left h₀ 6
  rw [mul_pow,← pow_mul] at h₁
  have hp : 0 < X := by
    have : 0 < 2^b := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact ((Nat.mul_le_mul_right _ hx').trans h₁).trans_eq (pow_succ' X 5)

theorem exceptional_sixth :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^6 ≤ X^5 := by
  obtain ⟨T,hT,hT'⟩ : ∃ T : ℕ, Mesh.tax 10000000000000000001 ≤ T ∧ 4096 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4850000000*T),?_⟩
  intro X hx
  let b := Nat.log 2 X+1
  let w := b/4850000000
  have hl : 4850000000*T ≤ b := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have ht : T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4850000000*w ≤ b := Nat.mul_div_le _ _
  have hb' : b < 4850000000*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2^b ≤ 2*X := by
    rw [show b = _+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by
      exact (lt_of_lt_of_le (by positivity) hx).ne'))
  exact finish_sixth (hT'.trans ht) hb' h₂ h₁
    (dyadic6 hT (hT'.trans ht) ht hb hb' h₁)
end
end Repeat

namespace Shield
open Finset Moment Mesh Wave
noncomputable section

def weight (M L t : ℕ) := ‖∑ j ∈ range L, tone M t j‖^2

theorem weight_nonneg (M L t : ℕ) : 0 ≤ weight M L t := sq_nonneg _

theorem weight_prog {M L d s : ℕ} (hs : 0 < s) (hl : L ≤ s)
    (hd : 0 < d) (hm : M=d*s) (u : ℕ) :
    ∑ i ∈ range s, weight M L (u+d*i) = (s:ℝ)*L := by
  have he (i j : ℕ) : tone M (u+d*i) j = tone M u j * tone s i j := by
    rw [tone,tone,tone,← e_add,hm]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [weight,he]
  have hh := gram_inj hs (S:=range L) (r:=fun i => i)
    (fun _ h => (mem_range.mp h).trans_le hl)
    (fun _ _ _ _ h => h) (fun j => tone M u j)
  simpa [tone] using hh

theorem weight_total {M L : ℕ} (hm : 0 < M) (hl : L ≤ M) :
    ∑ t ∈ range M, weight M L t = (M:ℝ)*L := by
  simpa using weight_prog hm hl (by decide : 0 < 1) (one_mul M).symm 0

theorem weight_zero {M L d : ℕ} (hd : 0 < d) (hd' : d ∣ M) (hl : d*L ≤ M)
    (hm : 0 < M) (f : ℕ → ℝ) (hf : ∀ u v, u ≡ v [MOD d] → f u=f v)
    (hz : ∑ u ∈ range d, f u = 0) :
    ∑ t ∈ range M, weight M L t * f t = 0 := by
  obtain ⟨s,rfl⟩ := hd'
  have hs := Nat.pos_of_mul_pos_left hm
  have he (u i : ℕ) : f (u+d*i) = f u := hf _ _ (by rw [Nat.ModEq,Nat.add_mul_mod_self_left])
  rw [rect]
  simp_rw [he,← sum_mul,weight_prog hs (Nat.le_of_mul_le_mul_left hl hd) hd rfl]
  rw [← mul_sum,hz,mul_zero]

theorem weighted_major {N M L : ℕ} (hn : 0 < N) (hl : 0 < L)
    (hm : M=16*N*L) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (L:ℝ)^2 * ∑ n ∈ range N, f n ≤ 4 * ∑ n ∈ range M, weight M L n * f n := by
  have hh : N ≤ M := hm.symm ▸ (le_trans (by omega : N ≤ 16*N) (Nat.le_mul_of_pos_right _ hl))
  have he (n) (h : n ∈ range N) : (L:ℝ)^2*f n ≤ 4*(weight M L n*f n) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf n)
    have hu := pow_le_pow_left₀ (by positivity) (booster hm hn hl (mem_range.mp h)) 2
    rw [mul_pow] at hu
    exact hu.trans_eq (by unfold weight; ring)
  rw [mul_sum]
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun n _ _ =>
      mul_nonneg (weight_nonneg ..) (hf _))) (by norm_num)


open scoped Classical

theorem completed {N Q H B r V : ℕ} {S : Finset ℕ} {A : ℝ} (hN : 0 < N)
    (hQ : Q^(2*r) ≤ N) (hp : 0 ≤ A) (ha : ∀ d ∈ S, ∀ n, |mass H d n| ≤ A)
    (hs : S ⊆ Icc 1 Q) (hb : ∀ q ∈ S, height q ≤ B)
    (hv : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    ∑ n ∈ range N, band H S n ^ (2*r) ≤
      64*(N:ℝ)*((B:ℝ)^r*V^(2*r))*A^(2*r) := by
  let L := N.factorial
  let M := 16*N*L
  let T := tuples (2*r) S
  let P := {q ∈ T | paired univ q}
  have hl : 0 < L := Nat.factorial_pos _
  have hM : 0 < M := by unfold M; positivity
  have hL : L ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have h₀ : ∀ q ∈ S, 0 < q := fun _ h => (mem_Icc.mp (hs h)).1
  have hc : P.card ≤ B^r*V^(2*r) := paired_size h₀ hb hv
  have ht (q) (hq : q ∈ T) (hn : ¬paired univ q) :
      ∑ n ∈ range M, weight M L n * term univ H q n = 0 := by
    have hh (i) (_ : i ∈ (univ : Finset (Fin (2*r)))) := h₀ _ (tuples_mem.mp hq i)
    have hd := prod_pos hh
    have hd' : (∏ i, q i) ≤ N := by
      apply le_trans (b:=∏ _i : Fin (2*r), Q)
      · exact prod_le_prod' fun i _ => (mem_Icc.mp (hs (tuples_mem.mp hq i))).2
      · simpa using hQ
    exact weight_zero hd ((Nat.dvd_factorial hd hd').trans (dvd_mul_left ..))
      (Nat.mul_le_mul_right _ (hd'.trans (by omega : N ≤ 16*N))) hM _
      (fun _ _ h => term_congr h _) (term_zero hh hn H)
  have hu (q) (hq : q ∈ T) :
      ∑ n ∈ range M, weight M L n * term univ H q n ≤
        if paired univ q then ((M:ℝ)*L)*A^(2*r) else 0 := by
    split
    · rw [← weight_total hM hL,sum_mul]
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (term_max ha hq n) (weight_nonneg ..)
    · rename_i h
      exact le_of_eq (ht q hq h)
  have he := weighted_major hN hl (show M=16*N*L from rfl)
    (fun n => band H S n ^ (2*r)) (fun n => (even_two_mul r).pow_nonneg _)
  have hw : (∑ n ∈ range M, weight M L n * band H S n ^ (2*r)) ≤
      (P.card:ℝ)*((M*L:ℝ)*A^(2*r)) := by
    simp_rw [band_expand,mul_sum]
    rw [sum_comm]
    apply (sum_le_sum hu).trans
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh := he.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hc' : (P.card:ℝ) ≤ (B:ℝ)^r*V^(2*r) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  apply hh.trans
  have hm : (M:ℝ) = 16*N*(L:ℝ) := by unfold M; push_cast; rfl
  rw [hm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc' (by positivity :
      0 ≤ (16*N*(L:ℝ)*L)*A^(2*r))) (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by ring)

end
end Shield

namespace Shield
open Finset Moment Repeat
noncomputable section
open scoped Classical

def picks (i : ℕ) := 969999999/(i-299)+1

theorem picks_bound {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ 970000000) :
    970000000 + 300*picks i ≤ (i+1)*picks i ∧ (i+1)*picks i ≤ 2000000000 := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ 969999999 hp
  have hs := Nat.mul_div_le 969999999 (i-299)
  have hv := Nat.mul_le_mul_right (969999999/(i-299)) h
  have hu : (i-299)*picks i ≤ 969999999+(i-299) := by
    unfold picks
    rw [Nat.mul_succ]
    omega
  change 969999999 < (i-299)*picks i at hr
  have ht : picks i ≤ 560000 := by unfold picks; omega
  have hh : (i+1)*picks i=(i-299)*picks i + 300*picks i := by
    rw [show i+1=i-299+300 by omega,add_mul]
  by_cases h₁ : picks i ≤ 2
  · have := Nat.mul_le_mul_left (i+1) h₁
    omega
  · have := Nat.mul_le_mul_left (i-299) (show 3 ≤ picks i by omega)
    omega

theorem scale_alg {K H N : ℝ} {i r : ℕ} (hk : 64 ≤ K) (hn : 0 ≤ N)
    (hh : 0 < H) (hl : 970000000+300*r ≤ (i+1)*r) :
    K^960000000 * (64*N*((K^(i+1))^r*K^(2*r))) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : 960000001+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have h₁ : K^960000001*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have hc : K^960000000 * (64*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have ht := mul_le_mul_of_nonneg_left h₁ hn
    rw [show K^960000001=K*K^960000000 from pow_succ' K _] at ht
    apply le_trans _ ht
    rw [show N * (K * K^960000000 * (K^(i+1))^r * K^(2*r) * (K^137)^(2*r)) =
      K^960000000 * (K*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) by ring]
    gcongr
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem sharp_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 64 ≤ K) (hx : ample K) (hn : K^4010000000 ≤ N)
    (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ 970000000)
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^960000000*W.card ≤ N := by
  let r := picks i
  have hk' : 0 < K := by omega
  obtain ⟨hl,hu⟩ := picks_bound hi hi'
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by omega)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast (by omega : 2 ≤ K)
  have hQ : (K^(i+1))^(2*r) ≤ N := by
    rw [← pow_mul,mul_left_comm (i+1) 2 r]
    unfold r
    exact (Nat.pow_le_pow_right hk' (by omega : 2*((i+1)*picks i) ≤ 4010000000)).trans hn
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hu' := completed hn' hQ (by positivity) hm hs (fun d h => (hb d h).2) hv'
  have hr' := scale_alg (by exact_mod_cast hk : (64:ℝ) ≤ K)
    (by positivity : (0:ℝ) ≤ N) (by positivity : (0:ℝ) < H) hl
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^960000000))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc

end
end Shield

namespace Shield
open Repeat
open Finset Moment
noncomputable section
open scoped Classical

def slots := Icc 2048 970000000
def sliceAt (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K q=i}

theorem slot_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^970000000) :
    Nat.log K q ∈ slots := mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk hl,
      (Nat.log_mono_right hu).trans_eq (Nat.log_pow hk _)⟩

theorem slice_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^128*height q) (hq : q ∈ sliceAt K S i) :
    q ∈ Icc 1 (K^(i+1)) ∧ K^i ≤ K^128*height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk q).le
  refine ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.pow_log_le_self _ hp.ne').trans (hs _ h).2,?_⟩
  exact (height_le hp hp (dvd_pow_self _ (by decide))).trans hh


theorem slots_card {K : ℕ} (hk : 970000001 ≤ K) : slots.card ≤ K := by
  rw [slots,Nat.card_Icc]
  omega

theorem multibig {K H N : ℕ} {S : Finset ℕ}
    (hk : 970000001 ≤ K) (hx : ample K) (hn : K^4010000000 ≤ N)
    (hh : K^970000000 ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^970000000) (hg : ∀ q ∈ S, q ≤ K^128*height q) :
    ∃ W : Finset ℕ, K^959999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (sliceAt K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ slots) : K^960000000*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply sharp_rare (S:=sliceAt K S i) (by omega) hx hn hp h₁ h₂
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
    · exact fun _ h => (slice_bounds hk' (fun q h => ⟨(hs q h).1,hg q h⟩) h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨slots.biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (slots_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ slots) : |band H (sliceAt K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ slots, band H (sliceAt K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K q)
      (fun q h => slot_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (slots.card:ℝ) ≤ K by exact_mod_cast slots_card hk) (by positivity))
  apply le_of_eq
  field_simp

theorem unweightbig {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : H=K^1000000000)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^970000000)) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := by rw [hh]; positivity
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^970000000):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hh]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by decide)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith


theorem mediumbig {K H N : ℕ} {S : Finset ℕ}
    (hk : 970000001 ≤ K) (hx : ample K) (hn : K^4010000000 ≤ N) (hn' : N ≤ K^4860000000)
    (hh : H=K^1000000000) (hr : Mesh.har (K^970000000) ≤ (K:ℝ))
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^970000000) :
    ∃ W : Finset ℕ, K^959999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(K:ℝ)^4 := by
  have hp : 0 < K := by omega
  have hR : K^970000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right hp (by decide)
  have hS : S ⊆ Icc 1 (K^970000000) := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  obtain ⟨W,hW,h₁⟩ := multibig (S:=A) hk hx hn hR (fun q h => hs q (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨W,hW,?_⟩
  intro n hN hw hn
  have ht : A ⊆ Icc 1 (K^970000000) := (filter_subset ..).trans hS
  have ht' : B ⊆ Icc 1 (K^970000000) := (filter_subset ..).trans hS
  have h₂ := unweightbig (by omega : 2 ≤ K) hh hn ht (h₁ n hN hw)
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht' (fun _ h => (mem_filter.mp h).2) hr hR hh)
  have h₄ := unweightbig (by omega : 2 ≤ K) hh hn ht' h₃
  have he : Arc.part H n A + Arc.part H n B = Arc.part H n S :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add h₂ h₄).trans_eq (by ring))


theorem outer_calc {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^970000000 ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^970000000)) :
    K^960000000 * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^970000000).trans hh
  have ht : H*K ≤ H^2*(K/K^970000000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^970000000) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^960000000 * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^970000000)))) ) := by gcongr
    _ = (K^960000000*K^10*8192/K^970000000)*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^960000000*K^10)).trans
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ hk' (by decide)
    _ = _ := one_mul _

theorem outer_big {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^970000000 ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^960000000*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := by rw [hh]; positivity
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^960000000)
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    rw [hh,← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by decide)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^970000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right kp (by decide)
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_calc (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h


end
end Shield

namespace Shield
open Finset Moment Repeat Wave
noncomputable section
open scoped Classical

theorem join_shell {K H N : ℕ} {F W V : Finset ℕ} (hk : 970000001 ≤ K)
    (hh : H=K^1000000000) (hn : K^4010000000 ≤ N)
    (hf : ∀ n ∈ F, N ≤ 2*n) (hw : K^959999999*W.card ≤ N)
    (hv : K^960000000*V.card ≤ N)
    (hs : ∀ n ∈ F, n ∉ W → n ∉ V → n < 2*H^4) :
    K^950000000*F.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : 4*H^4 ≤ N := by
    rw [hh,← pow_mul]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have hu : F ⊆ W ∪ V := by
    intro n h
    rw [mem_union]
    by_contra! he
    have := hs n h he.1 he.2
    have := hf n h
    omega
  have h₁ := (card_le_card hu).trans (card_union_le ..)
  have h₂ : 2*K^950000000 ≤ K^959999999 := by
    apply (Nat.mul_le_mul_right _ (show 2 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ := h₂.trans (Nat.pow_le_pow_right hp (show 959999999 ≤ 960000000 by decide))
  have h₄ := (Nat.mul_le_mul_right _ h₂).trans hw
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hv
  linarith only [h₄,h₅,Nat.mul_le_mul_left (2*K^950000000) h₁]


theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 970000001 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : K^4010000000 ≤ N) (hn' : N ≤ 2^b)
    (hn₂ : N ≤ K^4860000000) (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^950000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^970000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^970000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^970000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har (K^970000000) ≤ (K:ℝ) := by
    have hu : K^970000000 ≤ 2^b := (Nat.pow_le_pow_right hp
      (by decide : 970000000 ≤ 4010000000)).trans (hn.trans hn')
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by omega)))
  obtain ⟨W,hW,h₁⟩ := mediumbig hk hx hn hn₂ hh hR hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^960000000*V.card ≤ N := outer_big (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply join_shell hk hh hn hl hW hv
  intro n hf' hnW hnV
  obtain ⟨hn₁,hn₂⟩ := hf n hf'
  by_contra! h
  have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
  have h₃ : |Arc.part H n L| ≤ (H:ℝ)/K^3 :=
    le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
  have h₄ := tail_clear6 (by omega) hp' he h₂ h₃
  have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
    sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
  rw [h₅] at h₄
  have hd₁ : (8*n).sqrt ≤ D := by
    have hh' := Nat.sqrt_le (8*n)
    by_contra! hlt
    have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [sq (8*n).sqrt] at hlt'
    omega
  exact h₄.not_ge (hT n D (by omega) hd₁ hn₂)


theorem dyadic {F : Finset ℕ} {w b T : ℕ} (ht : Mesh.tax 10000000000000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4010000000*w ≤ b) (hb' : b < 4010000000*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ ¬GoalAt n) :
    (2^w)^950000000*F.card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param6 hw
  have hk : 970000001 ≤ K := by unfold K; omega
  have ht'' : ample K := ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4010000000 ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^4860000000 := by
    unfold K N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact count_shell hw (show K=2^w from rfl) hk ht'' rfl h₁ (show N ≤ 2^b from le_rfl)
    hN (by omega) h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
end
end Shield

namespace Shield
open Finset Wave

theorem shell_small {T w B b : ℕ} {F : Finset ℕ}
    (hT : Mesh.tax 10000000000000000001 ≤ T) (ht : 4096 ≤ T)
    (hw : 2*T ≤ w) (hB : 4010000000*w ≤ B) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ ¬GoalAt n) :
    F.card ≤ 2^(B-940000000*w) := by
  let u := b/4010000000
  have h₁ : 4010000000*u ≤ b := Nat.mul_div_le b _
  have h₂ : b < 4010000000*(u+1) := Nat.lt_mul_div_succ _ (by decide)
  by_cases h : u < T
  · have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
    exact ((card_le_card he).trans_eq (card_range _)).trans (Nat.pow_le_pow_right (by decide)
      (by omega))
  have hu := le_of_not_gt h
  have hh := dyadic hT (ht.trans hu) hu h₁ h₂ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^u)^950000000)
  apply hh.trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem all_shells {T w B X : ℕ}
    (hT : Mesh.tax 10000000000000000001 ≤ T) (ht : 4096 ≤ T)
    (hw : 2*T ≤ w) (hB : 4010000000*w ≤ B) (hB' : B < 4010000000*(w+1))
    (hx : X < 2^B) :
    (bad X).card ≤ 2^(B-939999999*w) := by
  classical
  let F := (bad X).image Nat.succ
  have h₀ (n) (hn : n ∈ F) : 0 < n ∧ n < 2^B ∧ ¬GoalAt n := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hf⟩ := mem_filter.mp hm
    exact ⟨Nat.succ_pos _,lt_of_le_of_lt (mem_range.mp hm) hx,hf⟩
  have he (i) (hi : i ∈ range B) :
      #{n ∈ F | Nat.log 2 n = i} ≤ 2^(B-940000000*w) := by
    apply shell_small hT ht hw hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (h₀ n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(h₀ n hn).2.2⟩
  have hs := sum_le_sum he
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.log_lt_of_lt_pow (h₀ n hn).1.ne' (h₀ n hn).2.1)),
    sum_const,card_range,smul_eq_mul] at hs
  have hh : B ≤ 2^w := by have := Repeat.param6 (show 4096 ≤ w by omega); omega
  have hh' := hs.trans (Nat.mul_le_mul_right _ hh)
  rw [← pow_add,show w+(B-940000000*w) = B-939999999*w by omega] at hh'
  unfold F at hh'
  rwa [card_image_of_injective _ Nat.succ_injective] at hh'


theorem exceptional_thirteenth :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^13 ≤ X^10 := by
  obtain ⟨T,hT,ht⟩ : ∃ T : ℕ, Mesh.tax 10000000000000000001 ≤ T ∧ 4096 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4010000000*(2*T)),?_⟩
  intro X hx
  let B := Nat.log 2 X+1
  let w := B/4010000000
  have hl : 4010000000*(2*T) ≤ B := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have hw : 2*T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4010000000*w ≤ B := Nat.mul_div_le _ _
  have hb' : B < 4010000000*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^B := Nat.lt_pow_succ_log_self (by decide) _
  have hp := all_shells hT ht hw hb hb' h₁
  have hh : 2^(B-1) ≤ X := by
    unfold B
    rw [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) hx).ne'
  apply (Nat.pow_le_pow_left hp 13).trans
  apply le_trans _ (Nat.pow_le_pow_left hh 10)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Shield


namespace Short
open Finset Local Sift Moment DivSum Repeat
noncomputable section

theorem total_multiples {s R : ℕ} (hs : 0 < s) :
    (∑ d ∈ Icc 1 R, if s ∣ d then s else 0) ≤ R := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply le_trans _ (Nat.div_mul_le_self R s)
  apply Nat.mul_le_mul_right
  have h : (Icc 1 (R/s)).card = R/s := by simp
  rw [← h]
  apply card_le_card_of_injOn (fun d => d/s)
  · intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    have hp := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp.1 he) hs,
      Nat.div_le_div_right hp.2⟩
  · intro a ha b hb he
    change a/s = b/s at he
    rw [← Nat.div_mul_cancel (mem_filter.mp ha).2,he,
      Nat.div_mul_cancel (mem_filter.mp hb).2]


theorem support_charge {K R d : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hr : R ≤ K^1000000000) (hd : d ∈ Icc 1 R) (ho : d%2=1) (n : ℕ) :
    (blocked n d).card ≤ K^2 * ∑ s ∈ listS K n, if s ∣ d then s else 0 := by
  have hp : 0 < K := by omega
  have hl := (mem_Icc.mp hd).2.trans hr
  obtain ⟨s,hs,h₁,h₂⟩ := split_root ho n
  obtain ⟨hd',hne⟩ := Nat.mem_divisors.mp hs
  have hv := Nat.pos_of_ne_zero hne
  have hs' := Nat.pos_of_dvd_of_pos hd' hv
  have hm := list_contains hs' ((Nat.le_of_dvd hv hd').trans hl) h₁
  apply (Nat.le_mul_of_pos_left _ (height_spec hs').1).trans
  apply h₂.trans
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (hx _ (hl.trans
    (Nat.pow_le_pow_right hp (by decide)))) 2)
  have hi := single_le_sum (f:=fun a : ℕ => if a ∣ d then a else 0)
    (fun _ _ => Nat.zero_le _) hm
  rwa [if_pos hd'] at hi


theorem sum_roots {K n R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000) :
    (∑ d ∈ Icc 1 R, if d%2=1 then (blocked n d).card else 0) ≤ R*K^4 := by
  apply le_trans (b:=∑ d ∈ Icc 1 R, K^2 * ∑ s ∈ listS K n, if s ∣ d then s else 0)
  · apply sum_le_sum
    intro d hd
    split
    · exact support_charge hk hx hr hd ‹_› n
    · exact Nat.zero_le _
  rw [← mul_sum,sum_comm]
  have h : (∑ s ∈ listS K n, ∑ d ∈ Icc 1 R, if s ∣ d then s else 0) ≤
      ∑ _s ∈ listS K n, R := sum_le_sum fun _ hs => total_multiples (list_pos hs)
  rw [sum_const,smul_eq_mul] at h
  exact (Nat.mul_le_mul_left (K^2) (h.trans
    (Nat.mul_le_mul_right R (list_size hk hx hn)))).trans_eq (by ring)


theorem class_error {n H d r : ℕ} (ho : d%2=1) (hr : r < d) :
    |(#{i ∈ candidates n H (primesTo 0) | (phase n+2*i)%d = r}:ℚ) - H/(d:ℚ)| ≤ 1 := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) hr
  have hz : primesTo 0 = ∅ := by
    ext p
    simp only [mem_primesTo,notMem_empty,iff_false]
    rintro ⟨hp,hp',_⟩
    have := hp'.two_le; omega
  simp only [he,candidates,filter_class hj,hz]
  simpa [survivors] using len_error (H:=H) (r:=j) (show 0 < d by omega)


theorem block_error {n H d : ℕ} (ho : d%2=1) (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    |((block n d (screen n H 0)).card:ℚ) - (blocked n d).card * ((H:ℚ)/d)| ≤
      (blocked n d).card := by
  rw [block_indices (by omega) hn,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (r : ℕ) : ℚ := #{i ∈ candidates n H (primesTo 0) | (phase n+2*i)%d = r}
  have he : |∑ r ∈ blocked n d, (C r - H/(d:ℚ))| ≤ ∑ _r ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
      class_error ho (mem_range.mp (mem_filter.mp hr).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


def center (n d : ℕ) : ℚ := (bias d:ℚ) * (blocked n d).card / d

def actual (n H d : ℕ) : ℚ := (bias d:ℚ) * (block n d (screen n H 0)).card

theorem one_error {n H d : ℕ} (hn : 8*(2*H)^4+d^2 ≤ 8*n) :
    |actual n H d - H*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  unfold actual center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/d)) by ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (block_error ho hn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]


def initial (n R : ℕ) : ℚ := ∑ d ∈ Icc 1 R, center n d

def tailScore (n H R : ℕ) : ℚ :=
  ∑ d ∈ Icc (R+1) (bound n), actual n H d

theorem first_error {K n H R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000)
    (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    |(∑ d ∈ Icc 1 R, actual n H d) - H*initial n R| ≤ (R:ℚ)*K^4 := by
  rw [initial,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hs := sum_roots hk hx hn hr
  apply le_trans _ (Nat.cast_le (α:=ℚ) |>.mpr hs |>.trans_eq (by push_cast; rfl))
  rw [Nat.cast_sum]
  exact sum_le_sum fun _ hd => one_error <|
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp hd).2 2) _) hh


theorem score_cut {n H R : ℕ} (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    (score n (screen n H 0):ℚ) =
      tailScore n H R + ∑ d ∈ Icc 1 R, actual n H d := by
  have hr : R ≤ bound n := by
    rw [bound,Nat.le_sqrt,← sq]
    omega
  have hs : Icc 1 R ⊆ Icc 1 (bound n) :=
    fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hr⟩
  have he : Icc (R+1) (bound n) = Icc 1 (bound n) \ Icc 1 R := by
    ext d
    simp only [mem_sdiff,mem_Icc]
    omega
  rw [tailScore,he,sum_sdiff hs,score]
  simp [actual]


theorem forced_tail {K n H R : ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (hr : R ≤ K^1000000000)
    (hh : 8*(2*H)^4 + R^2 ≤ 8*n) (hf : ¬ GoalAt n) :
    tailScore n H R ≤ 1 + (R:ℚ)*K^4 - H*initial n R := by
  have he : ∀ x ∈ screen n H 0, eligible n x :=
    fun _ h => (screen_spec (by omega : (2*H)^4 ≤ n) h).1
  have hi : score n (screen n H 0) ≤ 1 := by
    by_contra! ht
    exact hf (via_sharp he (by omega))
  have hv : (score n (screen n H 0):ℚ) ≤ 1 := by exact_mod_cast hi
  rw [score_cut hh] at hv
  linarith only [hv,(abs_le.mp (first_error hk hx hn hr hh)).1]

end
end Short


namespace Short
open Finset Local Sift DivSum Wave
noncomputable section

def single (c n d : ℕ) : ℚ :=
  if d%2=1 then (chi c d:ℚ) * (blocked n d).card / d else 0

@[simp] theorem single_one (c n : ℕ) : single c n 1 = 1 := by
  simp [single,chi,valid]

theorem single_mul {r s : ℕ} (h : r.Coprime s) (c n : ℕ) :
    single c n (r*s) = single c n r * single c n s := by
  by_cases ho : r*s%2 = 1
  · have hr := odd_dvd ho (dvd_mul_right ..)
    have hs := odd_dvd ho (dvd_mul_left ..)
    simp only [single,if_pos ho,if_pos hr,if_pos hs,
      blocked_mul (by omega : 0 < r) (by omega : 0 < s) h,chi_mul c hr hs]
    push_cast
    rw [div_mul_div_comm]
    ring
  · have ht : r%2 ≠ 1 ∨ s%2 ≠ 1 := by
      rw [Nat.mul_mod] at ho
      by_contra! he
      simp [he] at ho
    rcases ht with ht|ht <;> simp [single,ho,ht]

theorem single_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (c n : ℕ) (hu : 4*u ≤ k) : |single c n (p^(k+1))| ≤ 8/(p:ℚ)^(u+1) := by
  have h₁ := root_bound (k := k+1) hp h₂ n u (by omega)
  rw [Nat.add_sub_add_right] at h₁
  have hi : (blocked n (p^(k+1))).card ≤ 8*p^(k-u) :=
    h₁.trans (Nat.mul_le_mul_right _ (by decide))
  unfold single
  split
  · have hc : |(chi c (p^(k+1)):ℚ)| = 1 := by unfold chi; split <;> norm_num
    rw [abs_div,abs_mul,hc,one_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
      Nat.cast_pow]
    have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : ((blocked n (p^(k+1))).card:ℚ) ≤ 8*(p:ℚ)^(k-u) := by exact_mod_cast hi
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [mul_assoc,← pow_add,show k-u+(u+1) = k+1 by omega]
  · positivity


theorem single_pow {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c n k : ℕ) :
    single c n (p^k) = (chi c p:ℚ)^k * ratio n p k := by
  have ho (i : ℕ) : p^i%2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow)
  have hm (i : ℕ) : chi c (p^i) = (chi c p)^i := by
    induction i with
    | zero => simp [chi,valid]
    | succ i ih =>
      rw [pow_succ,chi_mul c (ho i) (hp.eq_two_or_odd.resolve_left h₂),ih,pow_succ]
  rw [single,if_pos (ho _),hm,ratio]
  push_cast
  ring


@[simp] theorem single_start (c n p : ℕ) : partialSum (single c n) p 0 = 1 := by
  simp [partialSum]

theorem single_step (c n p k : ℕ) :
    partialSum (single c n) p (k+1) =
      partialSum (single c n) p k + single c n (p^(k+1)) := sum_range_succ ..

theorem single_inert {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    {c : ℕ} (hv : ¬valid c p) (n k : ℕ) :
    let A := 1-ratio n p 1
    ((-1:ℚ)^(k+1) = 1 ∧ A + ratio n p (k+1) ≤ partialSum (single c n) p (k+1)) ∨
    ((-1:ℚ)^(k+1) = -1 ∧ A ≤ partialSum (single c n) p (k+1)) := by
  have he : (chi c p:ℚ) = -1 := by simp [chi,hv]
  dsimp only
  induction k with
  | zero =>
    right
    rw [single_step,single_start,single_pow hp h₂,he]
    constructor <;> norm_num
  | succ k ih =>
    rw [single_step,single_pow hp h₂,he,pow_succ (-1:ℚ) (k+1)]
    rcases ih with ⟨h,ih⟩|⟨h,ih⟩
    · right
      rw [h,one_mul]
      exact ⟨rfl,by linarith [ratio_anti hp n (k+1)]⟩
    · left
      rw [h,neg_mul_neg,one_mul]
      exact ⟨rfl,by linarith⟩


theorem single_min {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c n k : ℕ) :
    1 - ratio n p 1 ≤ partialSum (single c n) p k := by
  have hr (i : ℕ) : 0 ≤ ratio n p i := by unfold ratio; positivity
  by_cases hv : valid c p
  · induction k with
    | zero => rw [single_start]; exact sub_le_self _ (hr 1)
    | succ k ih =>
      have he : (chi c p:ℚ) = 1 := by simp [chi,hv]
      rw [single_step,single_pow hp h₂,he,one_pow,one_mul]
      exact ih.trans (le_add_of_nonneg_right (hr _))
  cases k with
  | zero => rw [single_start]; exact sub_le_self _ (hr 1)
  | succ k =>
    rcases single_inert hp h₂ hv n k with ⟨_,h⟩|⟨_,h⟩
    · exact (le_add_of_nonneg_right (hr _)).trans h
    · exact h

theorem loss_small {p : ℕ} (hp : p.Prime) :
    1/5 ≤ 1-(loss p:ℚ)/p ∧ 1-4/(p:ℚ) ≤ 1-(loss p:ℚ)/p := by
  have h : loss p ≤ 4 ∧ 5 * loss p ≤ 4 * p := by
    unfold loss
    split <;> omega
  have ht : 5 * (loss p:ℚ) ≤ 4*p := by exact_mod_cast h.2
  have hp' : (0:ℚ) < p := by exact_mod_cast hp.pos
  refine ⟨?_,sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast h.1) hp'.le) _⟩
  field_simp
  linarith

theorem single_minor {p : ℕ} (hp : p.Prime) (c n k : ℕ) :
    0 ≤ 1-(loss p:ℚ)/p ∧ 1-(loss p:ℚ)/p ≤ partialSum (single c n) p k := by
  refine ⟨le_trans (by norm_num : (0:ℚ) ≤ 1/5) (loss_small hp).1,?_⟩
  by_cases h₂ : p=2
  · subst p
    have h (i : ℕ) : partialSum (single c n) 2 i = 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [single_step,ih]
        have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
        simp [single,he]
    simp [loss,h]
  apply le_trans _ (single_min hp h₂ c n k)
  have hv := block_valid (n:=n) hp h₂
  have hm : (blocked n p).card ≤ loss p := by
    rw [loss,if_neg h₂]
    exact le_min hv.2.1 (Nat.le_sub_one_of_lt hv.2.2.1)
  rw [ratio,pow_one,pow_one]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)) _


def signedWeight (c n : ℕ) : Weight where
  val := single c n
  unit := single_one c n
  mul h := single_mul h c n
  lower hp k :=
    ⟨(loss_small hp).1.trans (single_minor hp c n k).2,
      (loss_small hp).2.trans (single_minor hp c n k).2⟩
  minor hp := single_minor hp c n
  major hp hb := weighted_sum hb (single c n) (fun h => single_bound hp (by omega) c n h)

theorem center_eq (n d : ℕ) : 2 * center n d = single 1 n d + single 2 n d := by
  by_cases ho : d%2=1
  · simp only [single,if_pos ho,center]
    have he : (chi 1 d:ℚ) + chi 2 d = 2 * bias d := by exact_mod_cast chi_both ho
    rw [← add_div,← add_mul,he]
    ring
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [single,center,he,ho]

theorem selected (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t, center n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  refine ⟨t,ht,hs,fun n => ?_⟩
  have hv (c : ℕ) : 1 ≤ 2^(120*j+1) * ∑ d ∈ t, single c n d := h (signedWeight c n)
  have he : 2 * ∑ d ∈ t, center n d = (∑ d ∈ t, single 1 n d) + ∑ d ∈ t, single 2 n d := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => center_eq .. 
  linarith only [hv 1,hv 2,congrArg (fun x : ℚ => 2^(120*j+1)*x) he]


end
end Short

namespace Short
open Finset Sift Local DivSum
noncomputable section

def positivePart (n d : ℕ) := |single 1 n d|

theorem pos_eq (n d : ℕ) :
    positivePart n d = ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) / d := by
  have hc : |(chi 1 d:ℚ)| = 1 := by unfold chi; split <;> norm_num
  unfold positivePart single
  by_cases ho : d%2=1
  · rw [if_pos ho,if_pos ho,abs_div,abs_mul,hc,one_mul,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
  · simp [ho]

theorem pos_bound {p u t : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n : ℕ) (ht : t < 4) :
    positivePart n (p^(4*u+t+1)) ≤ 4/(p:ℚ)^(u+1) := by
  have ho := Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow
    (n:=4*u+t+1))
  have h₁ := root_bound (k := 4*u+t+1) hp h₂ n u (by omega)
  rw [Nat.add_sub_add_right] at h₁
  have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  rw [pos_eq,if_pos ho,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((blocked n (p^(4*u+t+1))).card:ℚ) ≤ 4*(p:ℚ)^(4*u+t-u) := by exact_mod_cast h₁
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [mul_assoc,← pow_add,show 4*u+t-u+(u+1) = 4*u+t+1 by omega]


theorem pos_series {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n T : ℕ) :
    (∑ k ∈ range T, positivePart n (p^(k+1))) ≤ 16/((p:ℚ)-1) := by
  let f (k : ℕ) := positivePart n (p^(k+1))
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
  have hp₁ : 0 < (p:ℚ)-1 := by linarith
  have ht (u : ℕ) : (∑ k ∈ range (4*u), f k) + 16/((p:ℚ)^u*(p-1)) ≤ 16/(p-1) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have he : ∑ t ∈ range 4, f (4*u+t) ≤ ∑ _t ∈ range 4, 4/(p:ℚ)^(u+1) :=
        sum_le_sum fun _ ht => pos_bound hp h₂ n (mem_range.mp ht)
      rw [mul_add,mul_one,sum_range_add,add_assoc]
      apply le_trans _ ih
      apply add_le_add le_rfl
      rw [sum_const,nsmul_eq_mul,card_range] at he
      push_cast at he
      apply le_trans (add_le_add he le_rfl)
      rw [pow_succ]
      field_simp
      exact le_of_eq (by ring)
  have hs : ∑ k ∈ range T, f k ≤ ∑ k ∈ range (4*T), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => abs_nonneg _)
  exact hs.trans ((le_add_of_nonneg_right (by positivity)).trans (ht T))

theorem pos_local {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    partialSum (positivePart n) p k ≤ (1+20/(p:ℚ))^2 := by
  rw [partialSum,sum_range_succ']
  have he : positivePart n (p^0) = 1 := by simp [positivePart]
  rw [he]
  by_cases h₂ : p = 2
  · subst p
    have h (i : ℕ) : positivePart n (2^(i+1)) = 0 := by
      have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
      simp [pos_eq,he]
    norm_num [h]
  apply le_trans (add_le_add (pos_series hp h₂ n k) le_rfl)
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 16/((p:ℚ)-1) ≤ 40/p := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  rw [show 40/(p:ℚ) = 2*(20/p) by ring] at hl
  nlinarith [sq_nonneg (20/(p:ℚ))]


theorem pos_cost {B : ℕ} {S : Finset ℕ} (hb : 1 < B)
    (hs : ∀ p ∈ S, p.Prime ∧ B < p ∧ p ≤ B^2) :
    ∏ p ∈ S, (1+20/(p:ℚ)) ≤ 2^120 := by
  have hn : 0 < B^2 := by positivity
  have h (p : ℕ) (hp : p ∈ S) :
      1+20/(p:ℚ) ≤ (1+1/((B^2:ℕ):ℚ))^(20*(B^2/p+1)) := by
    convert weight_single hn (hs p hp).1.pos (k:=4) (by decide) using 1; norm_num
  apply le_trans (prod_le_prod (fun _ _ => by positivity) h)
  rw [prod_pow_eq_pow_sum]
  apply le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (band_sum hb hs))
  rw [mul_comm 60,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (exp_le_four hn) 60).trans (by norm_num)

theorem pos_two (n k : ℕ) : partialSum (positivePart n) 2 k = 1 := by
  have h (i : ℕ) : positivePart n (2^(i+1)) = 0 := by
    have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    simp [pos_eq,he]
  rw [partialSum,sum_range_succ']
  simp [h,show positivePart n 1 = 1 by simp [positivePart]]


theorem pos_prod (j n : ℕ) (K : ℕ → ℕ) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ cutoff j) :
    (∏ p ∈ S, partialSum (positivePart n) p (K p)) ≤ 2^(240*j) := by
  have hn (p : ℕ) : 0 ≤ partialSum (positivePart n) p (K p) :=
    sum_nonneg fun _ _ => abs_nonneg _
  induction j generalizing S with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    apply le_of_eq
    apply prod_eq_one
    intro p hp
    have h := (hs p hp).1.two_le
    have h' := (hs p hp).2
    norm_num [cutoff] at h'
    rw [show p=2 by omega,pos_two]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht : T ⊆ S := filter_subset ..
    have hv (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≤ cutoff j :=
      ⟨(hs p (ht hp)).1,(mem_filter.mp hp).2⟩
    have hu (p : ℕ) (hp : p ∈ S \ T) : p.Prime ∧ cutoff j < p ∧ p ≤ (cutoff j)^2 := by
      obtain ⟨hp,he⟩ := mem_sdiff.mp hp
      rw [← cutoff_succ]
      exact ⟨(hs p hp).1,lt_of_not_ge fun h => he (mem_filter.mpr ⟨hp,h⟩),(hs p hp).2⟩
    have hm := prod_le_prod (fun p (_ : p ∈ S \ T) => hn p)
      (fun p hp => pos_local (hu p hp).1 n (K p))
    rw [prod_pow] at hm
    rw [← prod_sdiff ht, Nat.mul_succ, add_comm (240*j), pow_add]
    apply mul_le_mul _ (ih hv) (prod_nonneg fun p _ => hn p) (by positivity)
    apply hm.trans
    apply le_trans (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      (pos_cost (cutoff_le j) hu) 2)
    rw [← pow_mul]


theorem pos_sum {j n : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 (cutoff j)) :
    (∑ d ∈ T, positivePart n d) ≤ 2^(240*j) := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have h : T ⊆ (pack (allP Z) K).divisors :=
    fun _ hd => pack_full (mem_Icc.mp (ht hd)).1 (mem_Icc.mp (ht hd)).2
  have hf : positivePart n 1 = 1 := by simp [positivePart]
  have hm (x y : ℕ) (_ : 0 < x) (_ : 0 < y) (hc : x.Coprime y) :
      positivePart n (x*y) = positivePart n x * positivePart n y := by
    simp only [positivePart,single_mul hc,abs_mul]
  have hp (p : ℕ) (hp : p ∈ allP Z) := (mem_allP.mp hp).1
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _))
  rw [divisors_mass hf hm hp K]
  exact pos_prod j n K (fun _ hp => mem_allP.mp hp)


theorem roots_uniform {j R n : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) :
    (∑ d ∈ T, ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ)) ≤ R * 2^(240*j) := by
  have hs : T ⊆ Icc 1 (cutoff j) :=
    fun _ hd => mem_Icc.mpr ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hr⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pos_sum (n:=n) hs)
    (Nat.cast_nonneg (α:=ℚ) R))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hq⟩ := mem_Icc.mp (ht hd)
  have hp' : 0 < (d:ℚ) := by exact_mod_cast hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (d:ℚ) ≤ R)
    (show 0 ≤ positivePart n d from abs_nonneg _))
  rw [pos_eq,mul_div_cancel₀ _ hp'.ne']

theorem subset_error {j R n H : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) (hh : 8*(2*H)^4 + R^2 ≤ 8*n) :
    |(∑ d ∈ T, actual n H d) - H*(∑ d ∈ T, center n d)| ≤ R * 2^(240*j) := by
  rw [mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ht hr)
  exact sum_le_sum fun _ hd => one_error <| le_trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp (ht hd)).2 2) _) hh


def omitted (T : Finset ℕ) (n H : ℕ) : ℚ :=
  ∑ d ∈ Icc 1 (bound n) \ T, actual n H d

theorem omitted_bound {j R n H : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 R) (hr : R ≤ cutoff j) (hh : 8*(2*H)^4 + R^2 ≤ 8*n)
    (hf : ¬GoalAt n) :
    omitted T n H ≤ 1 + R * 2^(240*j) - H*(∑ d ∈ T, center n d) := by
  have hr' : R ≤ bound n := by rw [bound,Nat.le_sqrt,← sq]; omega
  have hs : T ⊆ Icc 1 (bound n) :=
    fun _ hd => mem_Icc.mpr ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hr'⟩
  have he : ∀ x ∈ screen n H 0, eligible n x :=
    fun _ h => (screen_spec (by omega : (2*H)^4 ≤ n) h).1
  have hi : score n (screen n H 0) ≤ 1 := by
    by_contra! hv
    exact hf (via_sharp he (by omega))
  have hv : omitted T n H + ∑ d ∈ T, actual n H d ≤ 1 := by
    rw [omitted,sum_sdiff hs]
    have h : (score n (screen n H 0):ℚ) ≤ 1 := by exact_mod_cast hi
    simpa [score,actual] using h
  linarith only [hv,(abs_le.mp (subset_error ht hr hh)).1]

theorem cut_sixteen (j : ℕ) : (cutoff j)^65260 ≤ cutoff (j+16) := by
  unfold cutoff
  rw [← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))


theorem exp_fit {H j : ℕ} (hs : (cutoff j)^70000 ≤ H) :
    ((cutoff j:ℕ):ℚ)^65260 * 2^(240*(j+16)+120*j+3) ≤ H := by
  have h : j < 2^j := Nat.lt_two_pow_self
  have he : (cutoff j)^65260 * 2^(240*(j+16)+120*j+3) ≤ H := by
    apply le_trans _ hs
    unfold cutoff
    rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem omitted_alg {S F H R : ℚ} {i k : ℕ}
    (hr : 1 ≤ R) (hh : R*2^(k+i+2) ≤ H)
    (hs : 1 ≤ 2^i*S) (hf : F ≤ 1 + R*2^k - H*S) :
    2^(i+1)*F ≤ -H := by
  have h₁ : 1 ≤ R*2^k := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (by norm_num))
  have h₂ : 0 ≤ H := le_trans (mul_nonneg (zero_le_one.trans hr) (by positivity)) hh
  rw [pow_add,pow_add] at hh
  rw [pow_succ]
  linarith only [hh, mul_le_mul_of_nonneg_left hs h₂,
    mul_le_mul_of_nonneg_left hf (show (0:ℚ) ≤ 2^i by positivity),
    mul_le_mul_of_nonneg_left h₁ (show (0:ℚ) ≤ 2^i by positivity)]


theorem negative_complement (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((cutoff j)^65260) ∧
    ∀ {n H : ℕ}, (cutoff j)^70000 ≤ H →
      8*(2*H)^4 + ((cutoff j)^65260)^2 ≤ 8*n →
      ¬GoalAt n → 2^(120*j+2) * omitted T n H ≤ -(H:ℚ) := by
  obtain ⟨T,ht,hs,h⟩ := selected j
  refine ⟨T,ht,hs,?_⟩
  intro n H hH hn hf
  apply omitted_alg (i:=120*j+1) (k:=240*(j+16)) _ _ (h n)
    (omitted_bound hs (cut_sixteen j) hn hf)
  · exact_mod_cast (show 1 ≤ (cutoff j)^65260 from
      Nat.one_le_pow _ _ (cutoff_le j).le)
  · rw [show 240*(j+16)+(120*j+1)+2 = 240*(j+16)+120*j+3 by omega,Nat.cast_pow]
    exact exp_fit hH


end
end Short

namespace Shift
open Finset Sift Local DivSum Mesh
noncomputable section

theorem middle_le (m : ℕ) : middle m ≤ 1 := by
  unfold middle
  rw [← sum_filter]
  have h : #{d ∈ m.divisors | d^2=m} ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₁ := sum_le_sum (s := {d ∈ m.divisors | d^2=m})
    (f := bias) (g := fun _ => (1:ℤ)) (fun d _ => by unfold bias; split_ifs <;> omega)
  rw [sum_const,nsmul_eq_mul] at h₁
  omega

theorem low_nonneg (n x : ℕ) : 0 ≤ low (res n x) := by
  have ho : res n x % 2 = 1 := by unfold res; omega
  have hv : res n x % 8 = 1 := by unfold res; omega
  have h := sigma_both ho
  rw [fold hv] at h
  have h₁ := sigma_nonneg (.inl rfl) ho
  have h₂ := sigma_nonneg (.inr rfl) ho
  have := middle_le (res n x)
  omega

theorem low_total {n : ℕ} {S : Finset ℕ} (hf : ¬GoalAt n)
    (hs : ∀ x ∈ S, eligible n x) : ∑ x ∈ S, low (res n x) ≤ 1 := by
  have h₁ := score_bound n hs
  rw [score_eq (fun _ h => (hs _ h).1)] at h₁
  have h₂ := middle_bound hf (fun _ h => (hs _ h).1)
  have h₃ : a n ≤ 1 := by
    by_contra! hh
    exact hf ⟨fun _ => by omega,fun _ => by omega⟩
  omega


def corr (n h : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ S, (low (res n x) - 1) * (low (res n (x+h)) - 1)

theorem corr_lower {n h : ℕ} {S : Finset ℕ} (hf : ¬GoalAt n)
    (hs : ∀ x ∈ S, eligible n x ∧ eligible n (x+h)) :
    (S.card:ℤ) - 2 ≤ corr n h S := by
  have h₁ := low_total hf (S:=S) (fun x hx => (hs x hx).1)
  have h₂ := low_total hf (S:=S.image (fun x => x+h)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hs x hx).2)
  rw [sum_image (by intro x _ y _ he; dsimp at he; omega)] at h₂
  have hh : (∑ x ∈ S, (1 - low (res n x) - low (res n (x+h)))) ≤ corr n h S := by
    exact sum_le_sum fun x _ => by nlinarith [mul_nonneg (low_nonneg n x) (low_nonneg n (x+h))]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  omega


def determinant (n h : ℕ) := 4*h*(2*(8*n+1)-h^4)*((8*n+1)+2*h^4)

theorem det_pos {n h : ℕ} (hh : 0 < h) (hn : h^4 ≤ n) :
    0 < determinant n h := by
  have ht : 0 < 2*(8*n+1)-h^4 := by omega
  unfold determinant
  positivity

theorem congr_res {n x p : ℕ} (hx : x^4 < n) (hp : p ∣ res n x) :
    8*x^4 ≡ 8*n+1 [MOD p] := by
  rw [Nat.modEq_iff_dvd' (by omega)]
  rwa [show 8*n+1-8*x^4 = res n x by unfold res; omega]

theorem det_common {n h x p : ℕ} (hx : (x+h)^4 < n)
    (h₁ : p ∣ res n x) (h₂ : p ∣ res n (x+h)) : p ∣ determinant n h := by
  have h₀ := (Nat.pow_le_pow_left (Nat.le_add_left h x) 4).trans hx.le
  have h₃ := (Nat.pow_le_pow_left (Nat.le_add_right x h) 4).trans_lt hx
  have ha := (ZMod.natCast_eq_natCast_iff ..).mpr (congr_res h₃ h₁)
  have hb := (ZMod.natCast_eq_natCast_iff ..).mpr (congr_res hx h₂)
  rw [← ZMod.natCast_eq_zero_iff,determinant]
  push_cast [Nat.cast_sub (by omega : h^4 ≤ 2*(8*n+1))] at ha hb ⊢
  have he : 8*((x:ZMod p)+h)^4 - 8*x^4 = 0 := sub_eq_zero.mpr (hb.trans ha.symm)
  rw [← ha]
  calc
    _ = (8*((x:ZMod p)+h)^4 - 8*x^4) * (2*x-h) * (4*x^2+h^2) *
      (2*x^2-2*x*h+h^2) := by ring
    _ = 0 := by rw [he]; ring


theorem roots_size {p Z H : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hz : 0 < Z)
    (hl : Z < p) (n : ℕ) :
    (rootsOn (range (2*H)) n p).card ≤ 4*(2*H/Z+1) := by
  let S := rootsOn (range (2*H)) n p
  have hs : ∀ x ∈ S, x%p ∈ blocked n p := by
    intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
    have hm : x%p ≡ x [MOD p] := Nat.mod_mod x p
    exact ((hm.pow 4).mul_left 8).trans (mem_filter.mp hx).2
  have hc : S.card ≤ ∑ _r ∈ blocked n p, (2*H/Z+1) := by
    have ha : S.card = ∑ r ∈ blocked n p, #{x ∈ S | x%p=r} := by
      rw [sum_card_fiberwise_eq_card_filter S _ (fun x => x%p),filter_true_of_mem hs]
    rw [ha]
    apply sum_le_sum
    intro r _
    apply class_size hp.pos
    · intro x hx
      exact (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).trans
        ((Nat.lt_mul_div_succ _ hz).trans_le (Nat.mul_le_mul_right _ hl.le))
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [sum_const,smul_eq_mul] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (block_valid hp h₂).2.1)


def largeFactors (D Z : ℕ) := {p ∈ D.primeFactors | Z < p}

theorem factors_le {D Z : ℕ} (hd : 0 < D) (hz : 1 < Z) :
    (largeFactors D Z).card ≤ Nat.log Z D := by
  apply Nat.le_log_of_pow_le hz
  rw [← prod_const]
  apply le_trans (b:=∏ p ∈ largeFactors D Z, p)
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (mem_filter.mp hp).2.le)
  exact Nat.le_of_dvd hd (dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
    (Nat.prod_primeFactors_dvd D))

def clean (n H Z h : ℕ) :=
  {x ∈ screen n H Z | (res n x).Coprime (res n (x+h))}

theorem screen_lt {n H Z x : ℕ} (hx : x ∈ screen n H Z) : x < 2*H := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp (mem_filter.mp hi).1
  unfold phase
  split <;> omega

theorem clean_card {n H Z h : ℕ} (hh : 0 < h) (hz : 1 < Z)
    (hn : (2*H+h)^4 ≤ n) :
    (screen n H Z).card ≤ (clean n H Z h).card +
      Nat.log Z (determinant n h) * (4*(2*H/Z+1)) := by
  let P := largeFactors (determinant n h) Z
  let U := P.biUnion (rootsOn (range (2*H)) n)
  have hn' := (Nat.pow_le_pow_left (Nat.le_add_right (2*H) h) 4).trans hn
  have hd := det_pos hh ((Nat.pow_le_pow_left (Nat.le_add_left h (2*H)) 4).trans hn)
  have hs : screen n H Z ⊆ clean n H Z h ∪ U := by
    intro x hx
    by_cases hc : (res n x).Coprime (res n (x+h))
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hc⟩)
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hl := screen_lt hx
    have ht : (x+h)^4 < n := (Nat.pow_lt_pow_left
      (Nat.add_lt_add_right hl h) (by decide : 4 ≠ 0)).trans_le hn
    obtain ⟨he,hg⟩ := screen_spec hn' hx
    refine mem_union_right _ (mem_biUnion.mpr ⟨p,?_,?_⟩)
    · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,det_common ht h₁ h₂,hd.ne'⟩,
        hg p hp h₁⟩
    · exact mem_filter.mpr ⟨mem_range.mpr hl,congr_res he.1 h₁⟩
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _p ∈ P, 4*(2*H/Z+1))
  · apply sum_le_sum
    intro p hp
    have hm := mem_filter.mp hp
    exact roots_size (Nat.prime_of_mem_primeFactors hm.1) (by omega) (by omega) hm.2 n
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (factors_le hd hz)


theorem clean_spec {n H Z t x : ℕ} (hn : (4*H)^4 ≤ n) (ht : t ≤ H)
    (hx : x ∈ clean n H Z (2*t)) :
    eligible n x ∧ eligible n (x+2*t) := by
  have hs := (mem_filter.mp hx).1
  refine ⟨(screen_spec ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hs).1,?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  have := mem_range.mp (mem_filter.mp hi).1
  rw [show phase n + 2*i + 2*t = phase n + 2*(i+t) by ring]
  exact phase_spec (H:=2*H) (by rw [show 2*(2*H) = 4*H by ring]; exact hn) (by omega)

theorem corr_screen {n H Z t : ℕ} (hf : ¬GoalAt n) (hn : (4*H)^4 ≤ n)
    (hz : 1 < Z) (ht₀ : 0 < t) (ht : t ≤ H) :
    ((screen n H Z).card:ℤ) ≤ corr n (2*t) (clean n H Z (2*t)) + 2 +
      (↑(Nat.log Z (determinant n (2*t)) * (4*(2*H/Z+1))):ℤ) := by
  have hs := clean_card (H:=H) (h:=2*t) (by omega) hz
    ((Nat.pow_le_pow_left (by omega : 2*H+2*t ≤ 4*H) 4).trans hn)
  have hc := corr_lower hf (fun _ h => clean_spec (Z:=Z) hn ht h)
  omega


theorem det_log {n h Z : ℕ} (hz : 1 < Z) (hh : h^4 ≤ n)
    (hn : n < (4*(Z^2)^498)^4) :
    Nat.log Z (determinant n h) ≤ 12015 := by
  have hv : 8*n+1 ≤ Z^4000 := by
    rw [mul_pow,← pow_mul,← pow_mul] at hn
    change n < 256*Z^3984 at hn
    have hu := Nat.mul_le_mul_right (Z^3984) (Nat.pow_le_pow_left hz 16)
    rw [← pow_add] at hu
    change 65536*Z^3984 ≤ Z^4000 at hu
    omega
  have hh' := (Nat.le_self_pow (by decide : 4 ≠ 0) h).trans hh
  have he : 32*(8*n+1) ≤ Z^4005 := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hz 5) hv
    rw [← pow_add] at this
    exact this
  have hl : determinant n h ≤ (Z^4005)^3 := by
    rw [determinant,pow_succ (Z^4005) 2,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [← pow_mul] at hl
  exact (Nat.log_mono_right (b:=Z) hl).trans_eq (Nat.log_pow hz _)

theorem scale_ge {j : ℕ} (hj : 16 ≤ j) : 2^(120*j+20) ≤ cutoff j := by
  apply Nat.pow_le_pow_right (by decide)
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    omega

theorem small_cost {H j L : ℕ} (hj : 16 ≤ j) (hH : cutoff j ≤ H)
    (hl : L ≤ 12015) :
    2^(120*j+2) * (2 + L*(4*(2*H/cutoff j+1))) ≤ H := by
  let Z := cutoff j
  have hz : 0 < Z := (cutoff_le j).le
  have h₁ : Z * (2 + L*(4*(2*H/Z+1))) ≤ 2^18*H := by
    have h₂ := Nat.mul_div_le (2*H) Z
    have h₃ := Nat.mul_le_mul_left Z (Nat.mul_le_mul_right (4*(2*H/Z+1)) hl)
    change Z ≤ H at hH
    nlinarith only [h₂,h₃,hH,Nat.zero_le H]
  apply Nat.le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 2^18)
  rw [← mul_assoc,← pow_add, show 18+(120*j+2)=120*j+20 by omega]
  exact (Nat.mul_le_mul_right _ (scale_ge hj)).trans h₁


theorem force_corr {n j t : ℕ} (hf : ¬GoalAt n) (hj : 16 ≤ j)
    (hn : (4*(cutoff j)^498)^4 ≤ n) (hn' : n < (4*((cutoff j)^2)^498)^4)
    (ht₀ : 0 < t) (ht : t ≤ (cutoff j)^498) :
    ((cutoff j:ℕ):ℤ)^498 ≤ 2^(120*j+2) *
      corr n (2*t) (clean n ((cutoff j)^498) (cutoff j) (2*t)) := by
  let H := (cutoff j)^498
  let Z := cutoff j
  let L := Nat.log Z (determinant n (2*t))
  have h₁ := corr_screen hf hn (cutoff_le j) ht₀ ht
  have h₂ : L ≤ 12015 := det_log (cutoff_le j)
    ((Nat.pow_le_pow_left (by omega : 2*t ≤ 4*(cutoff j)^498) 4).trans hn) hn'
  have h₃ := small_cost (H:=H) hj (Nat.le_self_pow (by decide : 498 ≠ 0) Z) h₂
  have h₄ : H ≤ 2*2^(120*j)*(screen n H Z).card := by
    rw [screen_card]
    exact many_rough n j le_rfl
  have h₅ : (2:ℤ)^(120*j+2) * (2 + (↑(L*(4*(2*H/Z+1))):ℤ)) ≤ (H:ℤ) :=
    by exact_mod_cast h₃
  have h₆ : (H:ℤ) ≤ 2*2^(120*j)*((screen n H Z).card:ℤ) := by exact_mod_cast h₄
  have h₇ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2^(120*j+2) by positivity)
  rw [← Nat.cast_pow]
  rw [pow_add] at h₅ h₇ ⊢
  change (H:ℤ) ≤ _ 
  unfold L H Z at *
  linarith only [h₅,h₆,h₇]

set_option maxRecDepth 8192 in

theorem choose_corr {n J : ℕ} (hn : (4*(cutoff J)^498)^4 ≤ n) :
    ∃ j ≥ J, (4*(cutoff j)^498)^4 ≤ n ∧ n < (4*((cutoff j)^2)^498)^4 := by
  have he (z : ℕ) : (4*z^498)^4 = (2*z^498)^4 * 16 := by ring
  have hm (i j : ℕ) (h : i ≤ j) : cutoff i ≤ cutoff j :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
  rw [he] at hn
  have hl := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr hn
  have hv : (2*2^498)^4 ≤ n/16 := (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show 2 ≤ cutoff J from cutoff_le J) 498)) 4).trans hl
  obtain ⟨j,hj,hj'⟩ := choose_level hv
  have hi : J ≤ j := by
    by_contra! hh
    rw [← cutoff_succ] at hj'
    exact hj'.not_ge ((Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hm (j+1) J hh) 498)) 4).trans hl)
  refine ⟨j,hi,?_,?_⟩
  · rw [he]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hj
  · rw [he]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hj'

theorem all_shifts {n : ℕ} (hn : (4*(cutoff 16)^498)^4 ≤ n) (hf : ¬GoalAt n) :
    ∃ j ≥ 16, let Z := cutoff j; let H := Z^498;
      (4*H)^4 ≤ n ∧ n < (4*(Z^2)^498)^4 ∧
        ∀ t ∈ Icc 1 H, (H:ℤ) ≤ 2^(120*j+2) * corr n (2*t) (clean n H Z (2*t)) := by
  obtain ⟨j,hj,h₁,h₂⟩ := choose_corr hn
  refine ⟨j,hj,h₁,h₂,?_⟩
  intro t ht
  rw [Nat.cast_pow]
  exact force_corr hf hj h₁ h₂ (mem_Icc.mp ht).1 (mem_Icc.mp ht).2


def modRange (n : ℕ) := (Icc 1 (bound n)).erase 1

def value (n x d : ℕ) : ℤ :=
  if d^2 < res n x ∧ 8*x^4 ≡ 8*n+1 [MOD d] then bias d else 0

theorem sum_value {n x : ℕ} (hx : x^4 < n) :
    low (res n x)-1 = ∑ d ∈ modRange n, value n x d := by
  have ho : 1 ∈ Icc 1 (bound n) :=
    mem_Icc.mpr ⟨le_rfl,Nat.le_sqrt'.mpr (by simp)⟩
  have he : value n x 1 = 1 := by
    rw [value,if_pos ⟨by unfold res; omega,by unfold Nat.ModEq; omega⟩]
    decide
  rw [low_expansion hx]
  change (∑ d ∈ Icc 1 (bound n), value n x d) - 1 = _
  rw [← add_sum_erase _ _ ho,he,modRange]
  omega

def joint (n h d e : ℕ) (S : Finset ℕ) :=
  {x ∈ S | (d^2 < res n x ∧ 8*x^4 ≡ 8*n+1 [MOD d]) ∧
    (e^2 < res n (x+h) ∧ 8*(x+h)^4 ≡ 8*n+1 [MOD e])}


theorem joint_coprime {n H h d e Z : ℕ} (hn : (2*H+h)^4 ≤ n)
    (hj : (joint n h d e (clean n H Z h)).Nonempty) : d.Coprime e := by
  obtain ⟨x,hx⟩ := hj
  obtain ⟨hx,⟨_,hd⟩,_,he⟩ := mem_filter.mp hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  have ht : (x+h)^4 < n := (Nat.pow_lt_pow_left (Nat.add_lt_add_right
    (screen_lt hx) h) (by decide : 4 ≠ 0)).trans_le hn
  have hl := (Nat.pow_le_pow_left (Nat.le_add_right x h) 4).trans_lt ht
  apply Nat.Coprime.of_dvd _ _ hc
  · rw [show res n x = 8*n+1-8*x^4 by unfold res; omega]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hd
  · rw [show res n (x+h) = 8*n+1-8*(x+h)^4 by unfold res; omega]
    exact (Nat.modEq_iff_dvd' (by omega)).mp he

theorem joint_sum (n h d e : ℕ) (S : Finset ℕ) :
    (∑ x ∈ S, value n x d * value n (x+h) e) =
      bias d * bias e * (joint n h d e S).card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,joint,sum_filter]
  apply sum_congr rfl
  intro x _
  unfold value
  split_ifs <;> simp_all


theorem corr_expansion {n H h : ℕ} (hn : (2*H+h)^4 ≤ n) (Z : ℕ) :
    corr n h (clean n H Z h) =
      ∑ d ∈ modRange n, ∑ e ∈ modRange n with d.Coprime e,
        bias d * bias e * (joint n h d e (clean n H Z h)).card := by
  let S := clean n H Z h
  have he (x : ℕ) (hx : x ∈ S) :
      (low (res n x)-1)*(low (res n (x+h))-1) =
        ∑ d ∈ modRange n, ∑ e ∈ modRange n, value n x d * value n (x+h) e := by
    have ht : (x+h)^4 < n := (Nat.pow_lt_pow_left (Nat.add_lt_add_right
      (screen_lt (mem_filter.mp hx).1) h) (by decide : 4 ≠ 0)).trans_le hn
    have hl := (Nat.pow_le_pow_left (Nat.le_add_right x h) 4).trans_lt ht
    rw [sum_value hl,sum_value ht,sum_mul]
    simp_rw [mul_sum]
  rw [corr,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [joint_sum]
  split
  · rfl
  · rename_i hc
    have hz : joint n h d e S = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hm => hc (joint_coprime hn hm)
    simp [S] at hz
    simp [S,hz]


theorem blocked_of_mod {n d x : ℕ} (hd : 0 < d) (hx : 8*x^4 ≡ 8*n+1 [MOD d]) :
    x%d ∈ blocked n d := by
  have hm : x%d ≡ x [MOD d] := Nat.mod_mod x d
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
    ((hm.pow 4).mul_left 8).trans hx⟩

theorem joint_bound {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    (n H Z h : ℕ) :
    (joint n h d e (clean n H Z h)).card ≤
      (blocked n d).card * (blocked n e).card * (2*H/(d*e)+1) := by
  let S := joint n h d e (clean n H Z h)
  let P := blocked n d ×ˢ blocked n e
  let f := fun x : ℕ => (x%d,(x+h)%e)
  have hs (x : ℕ) (hx : x ∈ S) : f x ∈ P := by
    obtain ⟨_,⟨_,h₁⟩,_,h₂⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨blocked_of_mod hd h₁,blocked_of_mod he h₂⟩
  have ht : S.card ≤ ∑ _z ∈ P, (2*H/(d*e)+1) := by
    have h₁ : S.card = ∑ z ∈ P, #{x ∈ S | f x = z} := by
      rw [sum_card_fiberwise_eq_card_filter S P f,filter_true_of_mem hs]
    rw [h₁]
    apply sum_le_sum
    intro z _
    apply class_size (Nat.mul_pos hd he)
    · intro x hx
      exact (screen_lt (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).trans
        (Nat.lt_mul_div_succ _ (by positivity))
    · intro x hx y hy
      have hv : f x = f y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hv
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨h₁,Nat.ModEq.add_right_cancel' h h₂⟩
  rw [sum_const,smul_eq_mul,show P.card = _ from card_product ..] at ht
  exact ht

end
end Shift


namespace Shift
open Finset Sift Local DivSum Short
noncomputable section

theorem joint_total (n H Z d e : ℕ) :
    (∑ t ∈ Icc 1 H, (joint n (2*t) d e (clean n H Z (2*t))).card) ≤
      (rootsOn (range (2*H)) n d).card * (rootsOn (range (4*H)) n e).card := by
  rw [← card_sigma,← card_product]
  apply card_le_card_of_injOn (fun z => (z.2,z.2+2*z.1))
  · intro z hz
    obtain ⟨ht,hx⟩ := mem_sigma.mp hz
    obtain ⟨hx,⟨_,h₁⟩,_,h₂⟩ := mem_filter.mp hx
    have hl := screen_lt (mem_filter.mp hx).1
    have := (mem_Icc.mp ht).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁⟩,
      mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),h₂⟩⟩
  · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,h⟩ := he
    rw [show a=b by omega]


theorem coord_count {d : ℕ} (hd : 0 < d) (n L : ℕ) :
    (rootsOn (range L) n d).card ≤ (blocked n d).card * (L/d+1) := by
  let S := rootsOn (range L) n d
  have hs : ∀ x ∈ S, x%d ∈ blocked n d := fun _ hx => blocked_of_mod hd (mem_filter.mp hx).2
  have hc : S.card ≤ ∑ _r ∈ blocked n d, (L/d+1) := by
    have ha : S.card = ∑ r ∈ blocked n d, #{x ∈ S | x%d=r} := by
      rw [sum_card_fiberwise_eq_card_filter S _ (fun x => x%d),filter_true_of_mem hs]
    rw [ha]
    apply sum_le_sum
    intro r _
    apply class_size hd
    · intro x hx
      exact (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).trans (Nat.lt_mul_div_succ _ hd)
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rwa [sum_const,smul_eq_mul] at hc

theorem coord_est {d D : ℕ} (hd : d ∈ Icc 1 D) (ho : d%2=1) (n L : ℕ) :
    ((rootsOn (range L) n d).card:ℚ) ≤ ((L:ℚ)+D) * positivePart n d := by
  obtain ⟨hp,hl⟩ := mem_Icc.mp hd
  have hv : (0:ℚ) < d := by exact_mod_cast hp
  rw [pos_eq,if_pos ho,← mul_div_assoc,le_div_iff₀ hv]
  norm_cast
  apply le_trans (Nat.mul_le_mul_right _ (coord_count hp n L))
  rw [mul_assoc,mul_comm (L+D)]
  exact Nat.mul_le_mul_left _ (by rw [add_mul,one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self ..) hl)


theorem coord_sum {j D : ℕ} (hd : D ≤ cutoff j) (n L : ℕ) :
    (∑ d ∈ Icc 1 D with d%2=1, ((rootsOn (range L) n d).card:ℚ)) ≤
      ((L:ℚ)+D) * 2^(240*j) := by
  have hs : {d ∈ Icc 1 D | d%2=1} ⊆ Icc 1 (cutoff j) := by
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨h₁,h₂.trans hd⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pos_sum (n:=n) hs) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun _ h => coord_est (mem_filter.mp h).1 (mem_filter.mp h).2 n L


theorem rectangle {j D E : ℕ} (hd : D ≤ cutoff j) (he : E ≤ cutoff j)
    (n H Z : ℕ) :
    (∑ d ∈ Icc 1 D with d%2=1, ∑ e ∈ Icc 1 E with e%2=1,
      ∑ t ∈ Icc 1 H, ((joint n (2*t) d e (clean n H Z (2*t))).card:ℚ)) ≤
      (2*(H:ℚ)+D)*(4*H+E)*2^(480*j) := by
  have hv := mul_le_mul (coord_sum hd n (2*H)) (coord_sum he n (4*H))
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  apply le_trans _ (hv.trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    exact_mod_cast joint_total n H Z d e
  · push_cast
    rw [show 480*j = 240*j + 240*j by omega,pow_add]
    ring

end
end Shift


namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def first (T : Finset ℕ) (n x : ℕ) := ∑ d ∈ T, value n x d

def rest (T : Finset ℕ) (n x : ℕ) := low (res n x) - first T n x

theorem count_class {a H d r : ℕ} (ho : d%2=1) (hr : r < d) :
    |(#{i ∈ range H | (a+2*i)%d = r}:ℚ) - H/(d:ℚ)| ≤ 1 := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=a)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) hr
  have h₁ := filter_class (f:=blocked 0) (S:=∅) (a:=a) (m:=2) (H:=H) hj
  simp only [he]
  simp [survivors] at h₁
  rw [h₁]
  exact len_error (by omega)

theorem count_block {a H d n : ℕ} (ho : d%2=1) :
    |(#{i ∈ range H | (a+2*i)%d ∈ blocked n d}:ℚ) -
      (blocked n d).card * ((H:ℚ)/d)| ≤ (blocked n d).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (r : ℕ) : ℚ := #{i ∈ range H | (a+2*i)%d = r}
  have he : |∑ r ∈ blocked n d, (C r - H/(d:ℚ))| ≤ ∑ _r ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
      count_class ho (mem_range.mp (mem_filter.mp hr).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


theorem value_residue {n x d : ℕ} (hd : 0 < d) (hl : 8*x^4+d^2 ≤ 8*n) :
    value n x d = if x%d ∈ blocked n d then bias d else 0 := by
  have hm : x%d ≡ x [MOD d] := Nat.mod_mod ..
  have he : x%d ∈ blocked n d ↔ 8*x^4 ≡ 8*n+1 [MOD d] :=
    ⟨fun h => ((hm.pow 4).mul_left 8).symm.trans (mem_filter.mp h).2,blocked_of_mod hd⟩
  simp only [value,he,and_iff_right (show d^2 < res n x by unfold res; omega)]

theorem value_total {n a H d : ℕ} (hd : 0 < d)
    (hl : ∀ i < H, 8*(a+2*i)^4 + d^2 ≤ 8*n) :
    (∑ i ∈ range H, value n (a+2*i) d) =
      bias d * #{i ∈ range H | (a+2*i)%d ∈ blocked n d} := by
  rw [sum_congr rfl (fun _ hi => value_residue hd (hl _ (mem_range.mp hi))),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]


theorem value_error {n a H d : ℕ} (hd : 0 < d)
    (hl : ∀ i < H, 8*(a+2*i)^4 + d^2 ≤ 8*n) :
    |((∑ i ∈ range H, value n (a+2*i) d:ℤ):ℚ) - H*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  rw [value_total hd hl, Int.cast_mul,Int.cast_natCast]
  unfold center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/d)) by ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (count_block ho) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]

theorem first_error {j R n a H : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 R)
    (hr : R ≤ cutoff j) (hl : ∀ i < H, 8*(a+2*i)^4 + R^2 ≤ 8*n) :
    |((∑ i ∈ range H, first T n (a+2*i):ℤ):ℚ) - H*(∑ d ∈ T, center n d)| ≤
      R * 2^(240*j) := by
  unfold first
  rw [sum_comm,Int.cast_sum,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ht hr)
  exact sum_le_sum fun d hd => value_error (mem_Icc.mp (ht hd)).1 (fun i hi =>
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (mem_Icc.mp (ht hd)).2 2) _) (hl i hi))


theorem low_le {n x : ℕ} (hf : ¬GoalAt n) (hx : eligible n x) :
    low (res n x) ≤ 1 := by
  simpa using low_total (S:={x}) hf (by simpa using hx)

theorem first_abs {T : Finset ℕ} {R : ℕ} (ht : T ⊆ Icc 1 R) (n x : ℕ) :
    |first T n x| ≤ (R:ℤ) := by
  have hh : T.card ≤ R := (card_le_card ht).trans (by simp)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ _d ∈ T, (1:ℤ))
  · exact sum_le_sum fun d _ => by unfold value bias; split_ifs <;> norm_num
  · simpa using hh

theorem first_one {T : Finset ℕ} {n H W x : ℕ} (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 W)
    (hn : (2*H)^4 ≤ n) (hx : x ∈ screen n H W) : first T n x = 1 := by
  obtain ⟨⟨hl,_⟩,hg⟩ := screen_spec hn hx
  rw [first,sum_eq_single_of_mem 1 h₁]
  · rw [value,if_pos ⟨by unfold res; omega,by unfold Nat.ModEq; omega⟩]
    decide
  · intro d hd hne
    obtain ⟨hp,hq⟩ := mem_Icc.mp (ht hd)
    obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd hne
    rw [value,if_neg]
    intro h
    have he : d ∣ res n x := by
      rw [show res n x = 8*n+1-8*x^4 by unfold res; omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp h.2
    exact (hg p hpr (hpd.trans he)).not_ge ((Nat.le_of_dvd hp hpd).trans hq)


theorem shifted_eligible {n H W x i : ℕ} (hn : (4*H)^4 ≤ n)
    (hx : x ∈ screen n H W) (hi : i < H) : eligible n (x+2+2*i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hj' := mem_range.mp (mem_filter.mp hj).1
  rw [show phase n+2*j+2+2*i = phase n+2*(j+1+i) by ring]
  exact phase_spec (H:=2*H) (by rw [show 2*(2*H)=4*H by ring]; exact hn) (by omega)

theorem low_progression {a n H : ℕ} (hf : ¬GoalAt n)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    (∑ i ∈ range H, low (res n (a+2*i))) ≤ 1 := by
  have hh := low_total hf (S:=(range H).image (fun i => a+2*i)) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hs i (mem_range.mp hi))
  rwa [sum_image (by intro x _ y _ he; dsimp at he; omega)] at hh

theorem rest_progression {n a H j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : (cutoff j)^70000 ≤ H)
    (hl : ∀ i < H, 8*(a+2*i)^4 + ((cutoff j)^65260)^2 ≤ 8*n)
    (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n) :
    (2:ℤ)^(120*j+2) * ∑ i ∈ range H, rest T n (a+2*i) ≤ -(H:ℤ) := by
  have hm := (abs_le.mp (first_error ht (cut_sixteen j) hl)).1
  have hv : ((∑ i ∈ range H, low (res n (a+2*i)):ℤ):ℚ) ≤ 1 :=
    by exact_mod_cast low_progression hf hs
  have hw : ((∑ i ∈ range H, rest T n (a+2*i):ℤ):ℚ) ≤ 1 +
      (↑((cutoff j)^65260:ℕ):ℚ)*2^(240*(j+16)) - H*(∑ d ∈ T, center n d) := by
    unfold rest
    rw [sum_sub_distrib,Int.cast_sub]
    linarith only [hm,hv]
  have hp : (1:ℚ) ≤ ↑((cutoff j)^65260:ℕ) := by
    exact_mod_cast Nat.one_le_pow 65260 _ (cutoff_le j).le
  have hq := omitted_alg (i:=120*j+1) (k:=240*(j+16)) hp (by
    rw [show 240*(j+16)+(120*j+1)+2 = 240*(j+16)+120*j+3 by omega,Nat.cast_pow]
    exact exp_fit hh) ht' hw
  exact_mod_cast hq


theorem rest_abs {T : Finset ℕ} {R n x : ℕ} (ht : T ⊆ Icc 1 R)
    (hf : ¬GoalAt n) (hx : eligible n x) : |rest T n x| ≤ (R:ℤ)+1 := by
  unfold rest
  rw [abs_le]
  have := low_nonneg n x
  have := low_le hf hx
  have := abs_le.mp (first_abs ht n x)
  omega

theorem visit {a H p n W : ℕ} (hp : p.Prime) (hw : 1 < W) (hl : W < p)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    #{i ∈ range H | p ∣ res n (a+2*i)} ≤ 4*(H/W+1) := by
  have h₂ : p ≠ 2 := by omega
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have hc : {i ∈ range H | p ∣ res n (a+2*i)} ⊆
      {i ∈ range H | (a+2*i)%p ∈ blocked n p} := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,blocked_of_mod hp.pos
      (congr_res (hs i (mem_range.mp hi)).1 h)⟩
  apply (card_le_card hc).trans
  rw [← sum_card_fiberwise_eq_card_filter]
  apply le_trans (b:=∑ _r ∈ blocked n p, (H/W+1))
  · apply sum_le_sum
    intro r hr
    obtain ⟨j,hj,he⟩ := index_residue (a:=a)
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)) (mem_range.mp (mem_filter.mp hr).1)
    simp only [he]
    apply class_size hp.pos
    · intro i hi
      exact (mem_range.mp (mem_filter.mp hi).1).trans
        ((Nat.lt_mul_div_succ _ (show 0 < W by omega)).trans_le (Nat.mul_le_mul_right _ hl.le))
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (block_valid hp h₂).2.1

end
end Centered

namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def free (n a H M : ℕ) :=
  {i ∈ range H | M.Coprime (res n (a+2*i))}

theorem removed {n a H W M : ℕ} (hw : 1 < W) (hm : 0 < M)
    (hg : ∀ p : ℕ, p.Prime → p ∣ M → W < p)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    (range H \ free n a H M).card ≤ Nat.log W M * (4*(H/W+1)) := by
  let F := fun p : ℕ => {i ∈ range H | p ∣ res n (a+2*i)}
  have h : range H \ free n a H M ⊆ (largeFactors M W).biUnion F := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
    have hn : ¬M.Coprime (res n (a+2*i)) := fun h => hc (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h₁,hm.ne'⟩,
      hg p hp h₁⟩,mem_filter.mpr ⟨hi,h₂⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _p ∈ largeFactors M W, (4*(H/W+1)))
  · exact sum_le_sum fun p hp => visit (Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp).1) hw (mem_filter.mp hp).2 hs
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (factors_le hm hw)

theorem kept {T : Finset ℕ} {R n a H W M : ℕ}
    (hw : 1 < W) (hm : 0 < M) (hg : ∀ p : ℕ, p.Prime → p ∣ M → W < p)
    (ht : T ⊆ Icc 1 R) (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n) :
    (∑ i ∈ free n a H M, rest T n (a+2*i)) ≤
      (∑ i ∈ range H, rest T n (a+2*i)) +
        (↑(Nat.log W M * (4*(H/W+1)) * (R+1)):ℤ) := by
  have he : free n a H M ⊆ range H := filter_subset ..
  rw [← sum_sdiff he]
  have hv : -(↑(Nat.log W M * (4*(H/W+1)) * (R+1)):ℤ) ≤
      ∑ i ∈ range H \ free n a H M, rest T n (a+2*i) := by
    apply le_trans (b:=∑ _i ∈ range H \ free n a H M, -((R:ℤ)+1))
    · rw [sum_const,nsmul_eq_mul,mul_neg]
      exact neg_le_neg (by exact_mod_cast Nat.mul_le_mul_right (R+1) (removed hw hm hg hs))
    · exact sum_le_sum fun i hi =>
        (abs_le.mp (rest_abs ht hf (hs i (mem_range.mp (mem_sdiff.mp hi).1)))).1
  omega


theorem loss_scale {j : ℕ} : 2^(120*j+3) * 64000 ≤ cutoff (j+16) := by
  have hg : 2^(120*j+3) * 64000 ≤ 2^(120*j+3)*2^16 := Nat.mul_le_mul_left _ (by decide)
  apply hg.trans
  rw [← pow_add,cutoff,pow_add 2 j]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)

theorem loss_total {H L R j : ℕ} (hh : cutoff (j+17) ≤ H) (hl : L ≤ 4000)
    (hr : R ≤ cutoff (j+16)) :
    2^(120*j+3) * (L*(4*(H/cutoff (j+17)+1))*(R+1)) ≤ H := by
  let U := cutoff (j+16)
  have he : cutoff (j+17) = U^2 := cutoff_succ (j+16)
  have hu : 1 ≤ U := (cutoff_le _).le
  rw [he] at hh ⊢
  have h₁ : U^2 * (L*(4*(H/U^2+1))*(R+1)) ≤ H*(64000*U) := by
    have ha : U^2*(H/U^2+1) ≤ 2*H := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le H (U^2)
      omega
    have hb : R+1 ≤ 2*U := by change R ≤ U at hr; omega
    calc
      _ = (U^2*(H/U^2+1))*L*4*(R+1) := by ring
      _ ≤ 2*H*4000*4*(2*U) := Nat.mul_le_mul
        (Nat.mul_le_mul_right 4 (Nat.mul_le_mul ha hl)) hb
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < U from hu) 2)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ h₁).trans
  have hs : 2^(120*j+3) * 64000 ≤ U := loss_scale
  exact le_trans (le_of_eq (by ring : 2^(120*j+3) * (H*(64000*U)) =
    (2^(120*j+3) * 64000)*U*H))
    ((Nat.mul_le_mul_right H (Nat.mul_le_mul_right U hs)).trans_eq (by ring))


theorem loss_combine {a b : ℤ} {H L i : ℕ}
    (hv : (2:ℤ)^i*a ≤ -(H:ℤ)) (h₁ : b ≤ a + L) (h₂ : 2^(i+1)*L ≤ H) :
    (2:ℤ)^(i+1)*b ≤ -(H:ℤ) := by
  have hh : (2:ℤ)^(i+1)*(L:ℤ) ≤ H := by exact_mod_cast h₂
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [mul_add,pow_succ]
  rw [pow_succ] at hh
  linarith only [hh,hv]

theorem rest_free {n a H M j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : (cutoff j)^70000 ≤ H) (hh' : cutoff (j+17) ≤ H)
    (hl : ∀ i < H, 8*(a+2*i)^4 + ((cutoff j)^65260)^2 ≤ 8*n)
    (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n)
    (hm : 0 < M) (hg : ∀ p : ℕ, p.Prime → p ∣ M → cutoff (j+17) < p)
    (hl' : Nat.log (cutoff (j+17)) M ≤ 4000) :
    (2:ℤ)^(120*j+3) * ∑ i ∈ free n a H M, rest T n (a+2*i) ≤ -(H:ℤ) := by
  have hv := rest_progression ht ht' hh hl hs hf
  have h₁ := kept (cutoff_le (j+17)) hm hg ht hs hf
  exact loss_combine hv h₁ (loss_total hh' hl' (cut_sixteen j))

theorem box {R n y H : ℕ} (hr : R ≤ H) (hn : (4*H)^4 ≤ n) (hy : y < 4*H) :
    8*y^4+R^2 ≤ 8*n := by
  have he := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
  have h₁ : y^4+R^2 ≤ n := by
    apply le_trans _ hn
    calc
      _ ≤ (4*H)^2*y^2 + (4*H)^2 := Nat.add_le_add (by
        rw [show y^4=y^2*y^2 by ring]
        exact Nat.mul_le_mul_right _ he.le) (Nat.pow_le_pow_left (by omega) 2)
      _ = (4*H)^2*(y^2+1) := by ring
      _ ≤ (4*H)^2*(4*H)^2 := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  omega

theorem res_log {n W : ℕ} (hw : 1 < W) (hn : n < (4*(W^2)^498)^4) (x : ℕ) :
    Nat.log W (res n x) ≤ 4000 := by
  have hv : 8*n+1 ≤ W^4000 := by
    rw [mul_pow,← pow_mul,← pow_mul] at hn
    change n < 256*W^3984 at hn
    have hu := Nat.mul_le_mul_right (W^3984) (Nat.pow_le_pow_left hw 16)
    rw [← pow_add] at hu
    change 65536*W^3984 ≤ W^4000 at hu
    omega
  have hl : res n x ≤ W^4000 := by unfold res; omega
  exact (Nat.log_mono_right (b:=W) hl).trans_eq (Nat.log_pow hw _)

theorem inside {j : ℕ} : (cutoff j)^70000 ≤ cutoff (j+17) := by
  unfold cutoff
  rw [← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))


theorem shift_free {n H x j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hx : x ∈ screen n H (cutoff (j+17))) :
    (2:ℤ)^(120*j+3) * ∑ i ∈ free n (x+2) H (res n x), rest T n (x+2+2*i) ≤ -(H:ℤ) := by
  have h₁ := inside.trans hh
  have h₂ : (cutoff j)^65260 ≤ H :=
    (Nat.pow_le_pow_right (cutoff_le _).le (by decide : 65260 ≤ 70000)).trans h₁
  have hg := (screen_spec ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hx).2
  refine rest_free ht ht' h₁ hh ?_ (fun i hi => shifted_eligible hn hx hi) hf
    (by unfold res; omega) hg (res_log (cutoff_le _) hn' _)
  exact fun i hi => box h₂ hn (by have := screen_lt hx; omega)

end
end Centered


namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def keep (S : Finset ℕ) (n t : ℕ) :=
  {x ∈ S | (res n x).Coprime (res n (x+2*t))}

def paired (T S : Finset ℕ) (n t : ℕ) :=
  ∑ x ∈ keep S n t, rest T n x * rest T n (x+2*t)

theorem paired_sum (T S : Finset ℕ) (n H : ℕ) :
    (∑ i ∈ range H, paired T S n (i+1)) =
      ∑ x ∈ S, rest T n x * ∑ i ∈ free n (x+2) H (res n x), rest T n (x+2+2*i) := by
  unfold paired keep free
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show x+2*(i+1) = x+2+2*i by ring,mul_ite,mul_zero]

theorem row {n H x j : ℕ} {T : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hx : x ∈ screen n H (cutoff (j+17))) :
    (1 - low (res n x))*(H:ℤ) ≤
      2^(120*j+3) * (rest T n x * ∑ i ∈ free n (x+2) H (res n x),
        rest T n (x+2+2*i)) := by
  have hn₁ := (Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn
  have hl := low_le hf (screen_spec hn₁ hx).1
  have hu : (cutoff j)^65260 ≤ cutoff (j+17) :=
    (Nat.pow_le_pow_right (cutoff_le _).le (by decide : 65260 ≤ 70000)).trans inside
  have hv := first_one h₁ (fun d hd => mem_Icc.mpr
    ⟨(mem_Icc.mp (ht hd)).1,(mem_Icc.mp (ht hd)).2.trans hu⟩) hn₁ hx
  have he := mul_le_mul_of_nonneg_left (shift_free ht ht' hh hn hn' hf hx) (sub_nonneg.mpr hl)
  rw [show rest T n x = low (res n x) - 1 by rw [rest,hv]]
  linarith only [he]


theorem paired_total {n H j : ℕ} {T S : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hs : S ⊆ screen n H (cutoff (j+17))) :
    ((S.card:ℤ)-1)*H ≤ 2^(120*j+3) * ∑ i ∈ range H, paired T S n (i+1) := by
  have hn₁ := (Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn
  have hv := low_total hf (S:=S) fun _ hx => (screen_spec hn₁ (hs hx)).1
  rw [paired_sum,mul_sum]
  apply le_trans _ (sum_le_sum fun x hx => row h₁ ht ht' hh hn hn' hf (hs hx))
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hv _) (Int.natCast_nonneg _)


theorem some_shift {n H j : ℕ} {T S : Finset ℕ}
    (h₁ : 1 ∈ T) (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hs : S ⊆ screen n H (cutoff (j+17))) :
    ∃ t ∈ Icc 1 H, (S.card:ℤ)-1 ≤ 2^(120*j+3) * paired T S n t := by
  have hv := paired_total h₁ ht ht' hh hn hn' hf hs
  have hh' : 0 < H := (cutoff_le _).le.trans hh
  have he : (∑ _i ∈ range H, ((S.card:ℤ)-1)) ≤ ∑ i ∈ range H,
      (2:ℤ)^(120*j+3)*paired T S n (i+1) := by
    rwa [sum_const,nsmul_eq_mul,card_range,mul_comm,← mul_sum]
  obtain ⟨i,hi,h⟩ := exists_le_of_sum_le (show (range H).Nonempty from ⟨0,mem_range.mpr hh'⟩) he
  exact ⟨i+1,mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩,h⟩


theorem sieve_card {H j : ℕ} (hh : (cutoff (j+17))^498 ≤ H) (n : ℕ) :
    (H:ℤ) ≤ 2^(120*j+2042)*((screen n H (cutoff (j+17))).card-1:ℤ) := by
  have hw := (Nat.le_self_pow (by decide : 498 ≠ 0) (cutoff (j+17))).trans hh
  have hs : 2^(120*j+2042) ≤ H := by
    rw [show 120*j+2042 = 120*(j+17)+2 by omega]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 120*(j+17)+2 ≤ 120*(j+17)+20)).trans ((scale_ge (by omega)).trans hw)
  have he := many_rough n (j+17) hh
  rw [← screen_card,← pow_succ',show 120*(j+17)+1=120*j+2041 by omega] at he
  have ht : (H:ℤ) ≤ 2^(120*j+2041)*((screen n H (cutoff (j+17))).card:ℤ) :=
    by exact_mod_cast he
  have hu : (2:ℤ)^(120*j+2042) ≤ H := by exact_mod_cast hs
  rw [pow_succ (2:ℤ) (120*j+2041)] at hu ⊢
  linarith only [ht,hu]


theorem strong_shift (j : ℕ) :
    ∃ T : Finset ℕ, Icc 1 (cutoff j) ⊆ T ∧ T ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ {n H : ℕ}, (cutoff (j+17))^498 ≤ H → (4*H)^4 ≤ n →
      n < (4*((cutoff (j+17))^2)^498)^4 → ¬GoalAt n →
      ∃ t ∈ Icc 1 H, (H:ℤ) ≤ 2^(240*j+2045)*paired T (screen n H (cutoff (j+17))) n t := by
  obtain ⟨T,h₁,ht,ht'⟩ := selected j
  refine ⟨T,h₁,ht,?_⟩
  intro n H hh hn hn' hf
  have hw := (Nat.le_self_pow (by decide : 498 ≠ 0) (cutoff (j+17))).trans hh
  obtain ⟨t,ht₁,he⟩ := some_shift (h₁ (mem_Icc.mpr ⟨le_rfl,(cutoff_le j).le⟩))
    ht (ht' n) hw hn hn' hf Subset.rfl
  refine ⟨t,ht₁,(sieve_card hh n).trans ?_⟩
  rw [show 240*j+2045=120*j+2042+(120*j+3) by omega,pow_add _ (120*j+2042) (120*j+3),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (by decide : (0:ℤ) ≤ 2) (120*j+2042))

theorem rest_sum {T : Finset ℕ} {n x : ℕ} (ht : T ⊆ Icc 1 (bound n)) (hx : x^4 < n) :
    rest T n x = ∑ d ∈ Icc 1 (bound n) \ T, value n x d := by
  rw [rest,first,low_expansion hx,sub_eq_iff_eq_add,sum_sdiff ht]
  rfl


theorem keep_eq (n H W t : ℕ) :
    keep (screen n H W) n t = clean n H W (2*t) := rfl

theorem expansion {n H t : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 (bound n)) (hn : (2*H+2*t)^4 ≤ n) (W : ℕ) :
    paired T (screen n H W) n t =
      ∑ d ∈ Icc 1 (bound n) \ T, ∑ e ∈ Icc 1 (bound n) \ T with d.Coprime e,
        bias d * bias e * (joint n (2*t) d e (clean n H W (2*t))).card := by
  let S := clean n H W (2*t)
  have he (x : ℕ) (hx : x ∈ S) :
      rest T n x * rest T n (x+2*t) =
        ∑ d ∈ Icc 1 (bound n) \ T, ∑ e ∈ Icc 1 (bound n) \ T,
          value n x d * value n (x+2*t) e := by
    have hv : (x+2*t)^4 < n := (Nat.pow_lt_pow_left (Nat.add_lt_add_right
      (screen_lt (mem_filter.mp hx).1) (2*t)) (by decide : 4 ≠ 0)).trans_le hn
    have hl := (Nat.pow_le_pow_left (Nat.le_add_right x (2*t)) 4).trans_lt hv
    rw [rest_sum ht hl,rest_sum ht hv,sum_mul]
    simp_rw [mul_sum]
  rw [paired,keep_eq,sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [joint_sum]
  split
  · rfl
  · rename_i hc
    have hz : joint n (2*t) d e S = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hm => hc (joint_coprime hn hm)
    simp [hz]

end
end Centered


namespace Fourth
open DivSum

theorem neg_three {p : ℕ} (hp : p.Prime) (hm : p%3=1) : IsSquare (-3:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hn : (w:ZMod p) ≠ 1 := fun he => by
    have ht : w = 1 := Units.ext he
    simp [ht] at hw
  have he : (w:ZMod p)^3=1 := by
    rw [← hw,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl
  have hh : (w:ZMod p)^2+w+1 = 0 := by
    apply (mul_eq_zero.mp (show ((w:ZMod p)^2+w+1)*(w-1) = 0 by
      linear_combination he)).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨2*w+1,by linear_combination -4*hh⟩


theorem lattice {p c A B : ℕ} (hc : 0 < c) (hp : p.Prime) (hr : IsSquare (-(c:ZMod p)))
    (hab : p < (A+1)*(B+1)) :
    ∃ u ≤ A, ∃ v ≤ B, 0 < u^2 + c*v^2 ∧ p ∣ u^2 + c*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (A+1) × Fin (B+1) → ZMod p :=
    fun t => t.1.val + r * t.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hab)
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ A := by unfold x; omega
  have hy : y.natAbs ≤ B := by unfold y; omega
  refine ⟨x.natAbs,hx,y.natAbs,hy,?_,?_⟩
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
  · have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
      dsimp [x,y]
      push_cast
      dsimp [f] at he
      linear_combination he
    apply Int.natCast_dvd_natCast.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs,
      sq_abs, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hxy]
    linear_combination -(y : ZMod p)^2 * hr


theorem pigeon_form {p c : ℕ} (hc : 0 < c) (hp : p.Prime) (hr : IsSquare (-(c:ZMod p))) :
    ∃ u v : ℕ, 0 < u^2 + c*v^2 ∧ u^2 + c*v^2 < (c+1)*p ∧ p ∣ u^2 + c*v^2 := by
  obtain ⟨u,hu,v,hv,h,hd⟩ := lattice hc hp hr (Nat.lt_succ_sqrt p)
  refine ⟨u,v,h,?_,hd⟩
  have ha := (Nat.pow_le_pow_left hu 2).trans_lt (prime_sqrt_lt hp)
  have hb := (Nat.pow_le_pow_left hv 2).trans_lt (prime_sqrt_lt hp)
  nlinarith [Nat.mul_le_mul_left c hb.le]

theorem three_form {p : ℕ} (hp : p.Prime) (hm : p%3=1) :
    ∃ a b : ℕ, p = a^2+3*b^2 := by
  obtain ⟨u,v,hpos,hlt,k,hk⟩ := pigeon_form (c:=3) (by decide) hp (by
    simpa using neg_three hp hm)
  have hk' : k < 4 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [← hk,mul_comm p 4]
    exact hlt
  interval_cases k
  · omega
  · exact ⟨u,v,by omega⟩
  · have ho := hp.eq_two_or_odd
    have := square_cases u
    have := square_cases v
    omega
  · have hu : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨w,rfl⟩ := hu
    exact ⟨v,w,by nlinarith⟩

theorem both_pos {p a b : ℕ} (hp : p.Prime) (hm : p%3=1) (he : p=a^2+3*b^2) :
    0 < a ∧ 0 < b := by
  by_cases h : a=0
  · simp [h] at he; omega
  by_cases hb : b=0
  · simp [hb] at he
    have hd : p ∣ a := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [← he])
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    nlinarith [hp.two_le]
  omega


theorem square_norm {p a b : ℕ} (he : p=a^2+3*b^2) :
    p^2 = ((a:ℤ)^2-3*b^2).natAbs^2 + 3*(2*a*b)^2 := by
  rw [he]
  zify
  simp only [sq_abs]
  ring

theorem square_gap {a b : ℕ} (h : a^2 = b^2+1) : a=1 ∧ b=0 := by
  have hl : b < a := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have := Nat.pow_le_pow_left hl 2
  have : b=0 := by nlinarith
  exact ⟨by nlinarith,this⟩

theorem second_square {n u a b : ℕ} (hu : 3 < u) (hb : 0 < b)
    (he : 8*n+1=u^2) (hr : u=a^2+3*b^2) : 1 < OMA.S_oeis_a262954.a n := by
  let v := ((a:ℤ)^2-b^2).natAbs
  have ht : 8*n+1=8*b^4+v^2+8*(a*b)^2 := by
    rw [he,hr]
    unfold v
    zify
    simp only [sq_abs]
    ring
  have ho : Odd u := Nat.odd_iff.mpr (by have := square_cases u; omega)
  have ho' : Odd v := Nat.odd_iff.mpr (by have := square_cases v; omega)
  have hl : 3 ≤ v := by
    have hm : 3 ≤ ((a^2:ℕ):ℤ) - (b^2:ℕ) ∨ 3 ≤ ((b^2:ℕ):ℤ) - (a^2:ℕ) := by
      rw [Nat.odd_iff] at ho'
      unfold v at ho'
      push_cast
      have ha : a^2 ≠ b^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
      have hd : b^2 ≠ a^2+1 := fun h => by obtain ⟨h₁,h₂⟩ := square_gap h; subst a b; norm_num at hr; omega
      zify at ha hd
      omega
    push_cast at hm
    unfold v
    omega
  exact (two_iff n).mp ⟨_,_,_,_,p_of_odd (x:=0) (z:=0) ho hu.le (by simpa using he),
    p_of_odd ho' hl ht,.inl (by omega)⟩


theorem prime_fourth {n p : ℕ} (hp : p.Prime) (hm : p%3=1) (he : 8*n+1=p^4) :
    1 < a n := by
  obtain ⟨a,b,hab⟩ := three_form hp hm
  obtain ⟨ha,hb⟩ := both_pos hp hm hab
  exact second_square (by nlinarith [hp.two_le] : 3 < p^2) (by positivity)
    (by rwa [← pow_mul]) (square_norm hab)

theorem least_restrict {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      (d=0 → p%24=23) ∧ 8*n+1 = p^4*(8*d+1) := by
  rcases least_sharp hn ih with h|⟨p,d,hp,hd,hm,he⟩
  · exact .inl h
  right
  refine ⟨p,d,hp,hd,hm,?_,he⟩
  rintro rfl
  simp [inertBase] at hm
  simp only [mul_zero,zero_add,mul_one] at he
  have h₁ : p%3 ≠ 0 := by
    intro h
    have hv := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₂ : p%3 ≠ 1 := by
    intro h
    have hv := prime_fourth hp h he
    exact hn ⟨fun _ => by omega,fun _ => by omega⟩
  omega


theorem rectangle_area {p m : ℕ} (hm : 0 < m) :
    p < ((m*p).sqrt+1)*((p/m).sqrt+1) := by
  have ha := Nat.sqrt_lt'.mp (Nat.lt_succ_self (m*p).sqrt)
  have hb := (Nat.div_lt_iff_lt_mul hm).mp
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self (p/m).sqrt))
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [mul_assoc,← mul_assoc _ _ m,← mul_pow,mul_comm _ m] at h
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [sq]; exact Nat.lt_of_mul_lt_mul_left h)

theorem small_33 {p : ℕ} (hp : p.Prime) (hs : IsSquare (-33:ZMod p)) :
    ∃ u v k : ℕ, 0 < k ∧ k < 12 ∧ u^2+33*v^2 = k*p := by
  obtain ⟨u,hu,v,hv,ht,k,hk⟩ := lattice (c:=33) (by decide) hp
    (by simpa using hs) (rectangle_area (p:=p) (m:=6) (by decide))
  refine ⟨u,v,k,?_,?_,hk.trans (mul_comm ..)⟩
  · rw [hk] at ht
    exact Nat.pos_of_mul_pos_left ht
  · have h₁ := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' _)
    have h₂ := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' _)
    have h₃ := hp.pos
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    omega


theorem three_sq (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt u (by decide : 0 < 3)
  interval_cases (u%3) <;> norm_num

theorem k_choices {p u v k : ℕ} (hm : p%24=23) (hk : 0 < k) (hk' : k < 12)
    (he : u^2+33*v^2=k*p) : k=2 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=11 := by
  have := three_sq u
  have := square_cases u
  have := square_cases v
  interval_cases k <;> omega

theorem k_divides {p u v k : ℕ} (hm : p%24=23) (hk : 0 < k) (hk' : k < 12)
    (he : u^2+33*v^2=k*p) : k ∣ 2*u*v ∧ k ∣ 66*v^2 := by
  rcases k_choices hm hk hk' he with rfl|rfl|rfl|rfl|rfl
  · rw [mul_assoc]; omega
  · have hu := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega
  · have hu := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega
  · have := square_cases u
    have := square_cases v
    obtain ⟨a,rfl⟩ : 2 ∣ u := by omega
    obtain ⟨b,rfl⟩ : 2 ∣ v := by omega
    constructor <;> ring_nf <;> omega
  · have hu := (show Nat.Prime 11 by decide).dvd_of_dvd_pow (show 11 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega


theorem both_33 {p u v k : ℕ} (hp : p.Prime) (hm : p%24=23) (hk : 0 < k)
    (hk' : k < 12) (he : u^2+33*v^2=k*p) : 0 < u ∧ 0 < v := by
  have hs : ¬p ∣ 33 := by
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 3*11 from hd) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega
  have ha : ¬p^2 ∣ k*p := by
    intro hd
    rw [sq] at hd
    have hh := Nat.dvd_of_mul_dvd_mul_right hp.pos hd
    have h := Nat.le_of_dvd hk hh
    omega
  constructor
  · by_contra! h
    rw [show u=0 by omega] at he
    norm_num at he
    have hd := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (show p ∣ 33*v^2 by rw [he]; simp)).resolve_left hs)
    exact ha (he ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) 33)
  · by_contra! h
    rw [show v=0 by omega] at he
    norm_num at he
    have hd := hp.dvd_of_dvd_pow (show p ∣ u^2 by rw [he]; simp)
    exact ha (he ▸ pow_dvd_pow_of_dvd hd 2)


theorem lift_norm {p c u v k : ℕ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (he : u^2+c*v^2=k*p) (h₁ : k ∣ 2*u*v) (h₂ : k ∣ 2*c*v^2) :
    ∃ r q : ℕ, 0 < q ∧ p^2 = r^2+c*q^2 := by
  have hr : k ∣ ((u:ℤ)^2-c*v^2).natAbs := by
    have hd : (k:ℤ) ∣ (u:ℤ)^2-c*v^2 := by
      rw [show (u:ℤ)^2-c*v^2 = (u^2+c*v^2)-2*c*v^2 by ring]
      exact dvd_sub (by exact_mod_cast (show k ∣ u^2+c*v^2 by rw [he]; simp)) (by exact_mod_cast h₂)
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨r,hr⟩ := hr
  obtain ⟨q,hq⟩ := h₁
  refine ⟨r,q,?_,?_⟩
  · have h : 0 < k*q := by rw [← hq]; positivity
    exact Nat.pos_of_mul_pos_left h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hk 2)
  rw [← mul_pow,← he,mul_add,← mul_pow,← hr,
    mul_left_comm (k^2) c,← mul_pow,← hq]
  zify
  simp only [sq_abs]
  ring


theorem square_parameter {n p r s t q : ℕ} (hp : 1 < p) (hh : 0 < s*t*q)
    (he : 8*n+1=p^4) (hr : p^2=r^2+(2*s^4+t^4)*q^2) : 1 < a n := by
  let w := 2*s^2*q
  let v := ((p:ℤ)^2-w^2).natAbs
  have ht : 8*n+1 = 8*(s*t*q)^4 + v^2 + 8*(s^2*q*r)^2 := by
    rw [he]
    unfold v w
    zify at hr ⊢
    simp only [sq_abs]
    linear_combination 8*(s:ℤ)^4*q^2 * hr
  have ho : Odd (p^2) := by
    rw [Nat.odd_iff]
    have := square_cases (p^2)
    rw [show p^4=(p^2)^2 by ring] at he
    omega
  have ho' : Odd v := Nat.odd_iff.mpr (by have := square_cases v; omega)
  have hl : 3 ≤ v := by
    have hw : 0 < w := by
      have hs := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hh)
      have hq := Nat.pos_of_mul_pos_left hh
      unfold w
      positivity
    have ha : p^2 ≠ w^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
    have hb : w^2 ≠ p^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
    zify at ha hb
    rw [Nat.odd_iff] at ho'
    unfold v at *
    omega
  exact (two_iff n).mp ⟨_,_,_,_,p_of_odd (x:=0) (z:=0) ho (by nlinarith)
    (by simpa [← pow_mul] using he),p_of_odd ho' hl ht,.inl (by omega)⟩


theorem square_33 {n p : ℕ} (hp : p.Prime) (hm : p%24=23)
    (hs : IsSquare (-33:ZMod p)) (he : 8*n+1=p^4) : 1 < a n := by
  obtain ⟨u,v,k,hk,hk',h⟩ := small_33 hp hs
  obtain ⟨hu,hv⟩ := both_33 hp hm hk hk' h
  obtain ⟨ha,hb⟩ := k_divides hm hk hk' h
  obtain ⟨r,q,hq,hr⟩ := lift_norm hk hu hv h ha hb
  exact square_parameter (s:=2) (t:=1) (q:=q) (r:=r) hp.one_lt (by positivity) he hr

theorem least_33 {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      (d=0 → p%24=23 ∧ ¬IsSquare (-33:ZMod p)) ∧ 8*n+1 = p^4*(8*d+1) := by
  rcases least_restrict hn ih with h|⟨p,d,hp,hd,hm,h₀,he⟩
  · exact .inl h
  refine .inr ⟨p,d,hp,hd,hm,fun h => ⟨h₀ h,fun hs => ?_⟩,he⟩
  have hv := square_33 hp (h₀ h) hs (n:=n) (by simpa [h] using he)
  exact hn ⟨fun _ => by omega,fun _ => by omega⟩

end Fourth


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def sign4 (d : ℕ) : ℝ := if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0
def walk4 (d : ℕ) : ℝ := if d%4=1 ∨ d%4=2 then 1 else 0

theorem step4 (d : ℕ) : walk4 (d+1) = walk4 d + sign4 (d+1) := by
  unfold walk4 sign4
  split_ifs <;> first | omega | norm_num

theorem bound4 (d : ℕ) : 0 ≤ walk4 d ∧ walk4 d ≤ 1 := by
  unfold walk4; split <;> norm_num

theorem sign4_abs (d : ℕ) : |sign4 d| ≤ 1 := by
  unfold sign4; split_ifs <;> norm_num

theorem sign4_mul (d e : ℕ) : sign4 (d*e) = sign4 d * sign4 e := by
  unfold sign4
  rw [Nat.mul_mod]
  have h := Nat.mod_lt d (by decide : 0 < 4)
  have h' := Nat.mod_lt e (by decide : 0 < 4)
  interval_cases (d%4) <;> interval_cases (e%4) <;> norm_num

def series (f : ℕ → ℝ) (N : ℕ) := ∑ j ∈ Icc 1 N, sign4 j * f j

theorem variation {f : ℕ → ℝ} {N M : ℕ} (h : N ≤ M)
    (hf : ∀ j ≥ N, f (j+2) ≤ f (j+1)) (hp : 0 ≤ f (M+1)) :
    series f N - walk4 N*f (N+1) ≤ series f M ∧
    series f M ≤ series f N + (1-walk4 N)*f (N+1) := by
  have hi : series f N - walk4 N*f (N+1) ≤ series f M - walk4 M*f (M+1) ∧
      series f M + (1-walk4 M)*f (M+1) ≤ series f N + (1-walk4 N)*f (N+1) := by
    induction M, h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have hs : series f (j+1) = series f j + sign4 (j+1)*f (j+1) := sum_Icc_succ_top (by omega) _
      have ht := ih (hp.trans (hf j hj))
      have ha := mul_le_mul_of_nonneg_left (hf j hj) (bound4 (j+1)).1
      have hb := mul_le_mul_of_nonneg_left (hf j hj) (sub_nonneg.mpr (bound4 (j+1)).2)
      rw [step4] at ha hb
      rw [hs,step4]
      constructor <;> linarith only [ht.1,ht.2,ha,hb]
  exact ⟨hi.1.trans (sub_le_self _ (mul_nonneg (bound4 _).1 hp)),
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bound4 _).2) hp)).trans hi.2⟩


def reciprocal (n : ℕ) : ℝ := 1/n
def logRec (n : ℕ) : ℝ := Real.log n/n

theorem reciprocal_variation {N M : ℕ} (h : N ≤ M) :
    |series reciprocal M - series reciprocal N| ≤ 1/((N:ℝ)+1) := by
  have ha (j : ℕ) (_ : N ≤ j) : reciprocal (j+2) ≤ reciprocal (j+1) := by
    unfold reciprocal
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hv := variation h ha (by unfold reciprocal; positivity)
  have hp : 0 ≤ reciprocal (N+1) := by unfold reciprocal; positivity
  have hh := mul_le_of_le_one_left hp (bound4 N).2
  have hs := mul_le_of_le_one_left hp (sub_le_self 1 (bound4 N).1)
  rw [abs_le,← show reciprocal (N+1)=1/((N:ℝ)+1) by simp [reciprocal]]
  change -reciprocal (N+1) ≤ _ ∧ _ ≤ reciprocal (N+1)
  constructor <;> linarith only [hv.1,hv.2,hh,hs]

theorem reciprocal_pos {N : ℕ} (hn : 1 ≤ N) :
    1/2 ≤ series reciprocal N := by
  have hv := (abs_le.mp (reciprocal_variation hn)).1
  have he : series reciprocal 1 = 1 := by norm_num [series,reciprocal,sign4]
  rw [he] at hv
  norm_num at hv
  linarith


theorem logRec_bound (j : ℕ) (hj : 0 < j) : 0 ≤ logRec j ∧ logRec j ≤ 1 := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold logRec
  exact ⟨div_nonneg (Real.log_nonneg h) (by positivity), (div_le_iff₀ (by positivity)).mpr
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < j by positivity)])⟩

theorem logRec_anti (j : ℕ) (hj : 2 ≤ j) : logRec (j+2) ≤ logRec (j+1) := by
  let a := ((j:ℝ)+1)
  have h₁ : 3 ≤ a := by unfold a; linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
  have hp : 0 < a := by linarith
  have h₂ : 1 ≤ Real.log a := le_trans (by linarith [Real.log_three_gt_d9])
    (Real.log_le_log (by norm_num : (0:ℝ) < 3) h₁)
  have h := Real.log_le_sub_one_of_pos (show 0 < (a+1)/a by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at h
  have h₃ : Real.log (a+1) - Real.log a ≤ 1/a :=
    h.trans_eq (by field_simp; ring)
  rw [le_div_iff₀ hp] at h₃
  unfold logRec
  rw [show j+2=j+1+1 by rfl,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  change Real.log (a+1)/(a+1) ≤ Real.log a/a
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith

theorem twisted_abs (N : ℕ) : |series logRec N| ≤ 3 := by
  have h (j : ℕ) : |series logRec j| ≤ (j:ℝ) := by
    unfold series
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans (b:=∑ _i ∈ Icc 1 j, (1:ℝ))
    · apply sum_le_sum
      intro i hi
      obtain ⟨hp,hl⟩ := logRec_bound i (mem_Icc.mp hi).1
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_one₀ (sign4_abs _) hp hl
    · simp
  by_cases hn : N ≤ 2
  · exact (h N).trans (by exact_mod_cast (show N ≤ 3 by omega))
  have hv := variation (lt_of_not_ge hn).le logRec_anti (logRec_bound _ (Nat.succ_pos N)).1
  have he := abs_le.mp (h 2)
  norm_num [walk4] at hv he
  rw [abs_le]
  constructor <;> linarith [(logRec_bound 3 (by decide)).2]


theorem psi_bound (N : ℕ) : ∑ q ∈ Icc 1 N, Λ q ≤ 7*(N:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi,Nat.floor_natCast,show Ioc 0 N = Icc 1 N by ext; simp; omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (by positivity))

theorem twisted_eq (N : ℕ) :
    series logRec N = ∑ q ∈ Icc 1 N, sign4 q * Λ q / q * series reciprocal (N/q) := by
  let f (q j : ℕ) := sign4 q * Λ q / q * (sign4 j * reciprocal j)
  have hh (d q : ℕ) (hq : q ∈ d.divisors) :
      f q (d/q) = sign4 d * Λ q / d := by
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1
    have hi : sign4 d = sign4 q * sign4 (d/q) := by rw [← sign4_mul,he]
    have hj : (q:ℝ)*↑(d/q:ℕ) = d := by exact_mod_cast he
    unfold f reciprocal
    rw [hi,← hj]
    ring
  have h₁ : series logRec N = ∑ d ∈ Icc 1 N, ∑ q ∈ d.divisors, f q (d/q) := by
    apply sum_congr rfl
    intro d _
    rw [sum_congr rfl (hh d),← sum_div,← mul_sum,vonMangoldt_sum,logRec,mul_div_assoc]
  rw [h₁,Arc.hyp_sum]
  simp only [series,mul_sum,f]

theorem floor_recip {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    1/((↑(N/q:ℕ):ℝ)+1) ≤ (q:ℝ)/N := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.lt_mul_div_succ N hq).le


def twisted (N : ℕ) := ∑ q ∈ Icc 1 N, sign4 q * Λ q / q

theorem twisted_error {N : ℕ} (hn : 0 < N) :
    |twisted N * series reciprocal N - series logRec N| ≤ 7 := by
  rw [twisted,twisted_eq,sum_mul,← sum_sub_distrib]
  have h₀ : (0:ℝ) < N := by positivity
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ q ∈ Icc 1 N, Λ q / N)
  · apply sum_le_sum
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    rw [← mul_sub,abs_mul]
    have h₁ := (reciprocal_variation (Nat.div_le_self N q)).trans (floor_recip hn hp)
    have h₂ : |sign4 q * Λ q / q| ≤ Λ q / q := by
      rw [abs_div,abs_mul,abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left vonMangoldt_nonneg (sign4_abs q)) (by positivity)
    apply le_trans (mul_le_mul h₂ h₁ (abs_nonneg _)
      (div_nonneg vonMangoldt_nonneg (by positivity)))
    exact le_of_eq (by field_simp)
  rw [← sum_div,div_le_iff₀ h₀]
  exact psi_bound N

theorem twisted_le {N : ℕ} (hn : 0 < N) : |twisted N| ≤ 20 := by
  have hv := abs_le.mp (twisted_error hn)
  have he := abs_le.mp (twisted_abs N)
  have h : |twisted N * series reciprocal N| ≤ 10 :=
    abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul] at h
  have hs := (reciprocal_pos hn).trans (le_abs_self _)
  linarith only [h,mul_le_mul_of_nonneg_left hs (abs_nonneg (twisted N))]


theorem log_eq (N : ℕ) :
    (∑ q ∈ Icc 1 N, (↑(N/q:ℕ):ℝ) * Λ q) = ∑ d ∈ Icc 1 N, Real.log d := by
  have he := Arc.hyp_sum N (fun q _ => Λ q)
  simpa [vonMangoldt_sum] using he.symm

theorem mertens_le {N : ℕ} (hn : 0 < N) :
    ∑ q ∈ Icc 1 N, Λ q / q ≤ Real.log N + 7 := by
  have h₀ : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_right _ h₀
  rw [sum_mul,add_mul]
  have hv : ∑ q ∈ Icc 1 N, Λ q / q * N ≤
      ∑ q ∈ Icc 1 N, (↑(N/q:ℕ) * Λ q + Λ q) := by
    apply sum_le_sum
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    have h₁ : (N:ℝ) / q ≤ (↑(N/q:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N hp).le
    exact (le_of_eq (by ring : Λ q / q * N = (N:ℝ)/q * Λ q)).trans
      ((mul_le_mul_of_nonneg_right h₁ vonMangoldt_nonneg).trans_eq (by ring))
  rw [sum_add_distrib,log_eq] at hv
  apply hv.trans (add_le_add _ (psi_bound N))
  have h : ∑ d ∈ Icc 1 N, Real.log d ≤ ∑ _d ∈ Icc 1 N, Real.log N :=
    sum_le_sum fun d hd => Real.log_le_log
      (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hd).2)
  simpa [mul_comm] using h


theorem bad_mertens {N : ℕ} (hn : 0 < N) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p%4=3 ∧ p ≤ N) :
    ∑ p ∈ S, 2*Real.log p/p ≤ Real.log N + 27 := by
  let f (q : ℕ) := Λ q/q - sign4 q * Λ q / q
  have h₁ : S ⊆ Icc 1 N :=
    fun p hp => mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2.2⟩
  have he : ∑ p ∈ S, 2*Real.log p/p = ∑ p ∈ S, f p := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [vonMangoldt_apply_prime (hs p hp).1,sign4,(hs p hp).2.1]
    norm_num
    ring
  rw [he]
  apply le_trans (b:=∑ p ∈ Icc 1 N, f p)
  · apply sum_le_sum_of_subset_of_nonneg h₁
    intro p _ _
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg
      ((le_abs_self _).trans (sign4_abs p))) (by positivity))
  unfold f
  rw [sum_sub_distrib]
  have hv := (abs_le.mp (twisted_le hn)).1
  unfold twisted at hv
  linarith only [hv,mertens_le hn]


theorem fourth_pair {p : ℕ} (hp : p.Prime) (hm : p%4=3)
    {a b : ZMod p} (h : a^4=b^4) : a^2=b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  by_cases hb : b = 0
  · simpa [hb] using h
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff.mp _ ) hm
  refine ⟨a/b,?_⟩
  rw [← sq,div_pow,h]
  field_simp

theorem bad_roots {p : ℕ} (hp : p.Prime) (hm : p%4=3) (n : ℕ) :
    (blocked n p).card ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain hs|⟨x,hx⟩ := (blocked n p).eq_empty_or_nonempty
  · simp [hs]
  have hp₀ : (8:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun he => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he
      omega
    have hv := pow_ne_zero 3 (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
    norm_num at hv
    exact hv
  have ht : Set.MapsTo (Nat.cast : ℕ → ZMod p) (blocked n p)
      (Polynomial.nthRootsFinset 2 ((x:ZMod p)^2)) := by
    intro r hr
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr
      ((mem_filter.mp hr).2.trans (mem_filter.mp hx).2.symm)
    push_cast at he
    exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 2) _).mpr
      (fourth_pair hp hm (mul_left_cancel₀ hp₀ he))
  have hi : Set.InjOn (Nat.cast : ℕ → ZMod p) (blocked n p) := by
    intro r hr s hs e
    have he := (ZMod.natCast_eq_natCast_iff ..).mp e
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1)] using he
  apply le_trans (card_le_card_of_injOn _ ht hi)
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)

theorem dimension {N : ℕ} (hn : 0 < N) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p%4=3 ∧ p ≤ N) (n : ℕ) :
    ∑ p ∈ S, (blocked n p).card/(p:ℝ)*Real.log p ≤ Real.log N + 27 := by
  apply le_trans _ (bad_mertens hn hs)
  apply sum_le_sum
  intro p hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hs p hp).1.pos)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast bad_roots (hs p hp).1 (hs p hp).2.1 n) hl) (by positivity)

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem sum_log_lower {N : ℕ} (hn : 0 < N) :
    N * (Real.log N - 1) ≤ ∑ i ∈ Icc 1 N, Real.log i := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by positivity
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/n by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at h
    have h₁ : Real.log (n+1)-Real.log n ≤ 1/n := h.trans_eq (by field_simp; ring)
    rw [le_div_iff₀ hp] at h₁
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [ih,h₁]

theorem mertens_lower {N : ℕ} (hn : 0 < N) :
    Real.log N - 1 ≤ ∑ q ∈ Icc 1 N, Λ q / q := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  apply (sum_log_lower hn).trans
  rw [← log_eq,mul_sum]
  apply sum_le_sum
  intro q hq
  have hp : 0 < q := (mem_Icc.mp hq).1
  have h : (↑(N/q:ℕ):ℝ) ≤ N/(q:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N q
  exact (mul_le_mul_of_nonneg_right h vonMangoldt_nonneg).trans_eq (by ring)


def extra (n : ℕ) := (if n.Prime then 0 else Λ n)/n
def surplus := ∑' n, extra n

theorem extra_nn (n : ℕ) : 0 ≤ extra n := by
  unfold extra
  split
  · simp
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem surplus_nn : 0 ≤ surplus := tsum_nonneg extra_nn

theorem extra_sum (S : Finset ℕ) : ∑ n ∈ S, extra n ≤ surplus := by
  have h₁ : Summable extra := by
    apply (vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr
    intro n
    have he : (n:ZMod 1) = 0 := Subsingleton.elim .. 
    simp [extra,vonMangoldt.residueClass,Set.indicator,he]
  exact h₁.sum_le_tsum S (fun n _ => extra_nn n)

def g (p : ℕ) : ℝ := 2/p
def odds (p : ℕ) : ℝ := g p / (1-g p)

def primes (N : ℕ) := {p ∈ Icc 1 N | p.Prime ∧ p%4=3}

theorem mem_primes {p N : ℕ} : p ∈ primes N ↔ p.Prime ∧ p%4=3 ∧ p ≤ N := by
  simp only [primes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

theorem g_sum {N : ℕ} (hn : 0 < N) :
    ∑ p ∈ primes N, g p * Real.log p ≤ Real.log N + 27 := by
  simpa only [g,div_mul_eq_mul_div] using bad_mertens hn
    (S:=primes N) (fun _ hp => mem_primes.mp hp)


theorem lower_term (p : ℕ) : Λ p / p - sign4 p * Λ p / p ≤
    (if p.Prime ∧ p%4=3 then g p * Real.log p else 0) +
      2*extra p + if p=2 then 1 else 0 := by
  by_cases hp : p.Prime
  · rw [extra,if_pos hp,vonMangoldt_apply_prime hp]
    by_cases h₂ : p = 2
    · subst p
      norm_num [sign4]
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have ho := hp.eq_two_or_odd.resolve_left h₂
    rcases (show p%4 = 1 ∨ p%4=3 by omega) with h|h <;>
      simp [h,hp,sign4,h₂,g]; exact le_of_eq (by ring)
  have h : -1 ≤ sign4 p := (abs_le.mp (sign4_abs p)).1
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ Λ p / p from
    div_nonneg vonMangoldt_nonneg (by positivity))
  rw [extra,if_neg hp,if_neg (show ¬(p.Prime ∧ p%4=3) by simp [hp]),mul_div_assoc]
  split <;> linarith

theorem g_lower {N : ℕ} (hn : 0 < N) :
    Real.log N - (22 + 2*surplus) ≤ ∑ p ∈ primes N, g p * Real.log p := by
  have hi := sum_le_sum (s:=Icc 1 N) fun p _ => lower_term p
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum] at hi
  have ht := (abs_le.mp (twisted_le hn)).2
  unfold twisted at ht
  have he : (∑ p ∈ Icc 1 N, if p=2 then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split <;> norm_num
  unfold primes
  linarith only [hi,he,ht,mertens_lower hn,extra_sum (Icc 1 N)]


theorem g_range {p N : ℕ} (hp : p ∈ primes N) : 0 < g p ∧ g p < 1 := by
  have hv := (mem_primes.mp hp).2.1
  have ht : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  exact ⟨by unfold g; positivity,(div_lt_one (by positivity)).mpr ht⟩

theorem odds_pos {p N : ℕ} (hp : p ∈ primes N) : 0 < odds p :=
  div_pos (g_range hp).1 (sub_pos.mpr (g_range hp).2)

theorem g_mul_odds {p N : ℕ} (hp : p ∈ primes N) : g p * (1 + odds p) = odds p := by
  have h := sub_pos.mpr (g_range hp).2
  unfold odds
  field_simp
  ring

theorem odds_diff {p N : ℕ} (hp : p ∈ primes N) :
    (odds p - g p) * Real.log p ≤ 12*extra (p^2) := by
  obtain ⟨hp,hv,_⟩ := mem_primes.mp hp
  have ht : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
  have hs : 0 < (p:ℝ)-2 := by linarith
  have he : odds p - g p = 4/((p:ℝ)*(p-2)) := by
    unfold odds g
    have hh : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    field_simp
    ring
  rw [he,extra,if_neg (Nat.Prime.not_prime_pow (by decide)),vonMangoldt_apply_pow (by decide),
    vonMangoldt_apply_prime hp,Nat.cast_pow]
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  field_simp
  nlinarith

theorem odds_sum {N : ℕ} (hn : 0 < N) :
    ∑ p ∈ primes N, odds p * Real.log p ≤ Real.log N + (27 + 12*surplus) := by
  have hv := sum_le_sum (s:=primes N) (fun p hp => odds_diff hp)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hv
  have hs := extra_sum ((primes N).image (fun p => p^2))
  rw [sum_image (by intro p _ q _ he; exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he)] at hs
  linarith only [hv,hs,g_sum hn]


def C : ℝ := 30 + 12 * surplus

theorem C_ge : 30 ≤ C := by unfold C; linarith [surplus_nn]

def logPrimes (N : ℕ) (v : ℝ) := {p ∈ primes N | Real.log (p:ℕ) ≤ v}

theorem logPrimes_eq (N : ℕ) (v : ℝ) :
    logPrimes N v = primes (min N ⌊Real.exp v⌋₊) := by
  ext p
  simp only [logPrimes,mem_filter,mem_primes,le_min_iff]
  by_cases hp : p.Prime
  · have hv : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [Real.log_le_iff_le_exp hv, Nat.le_floor_iff (Real.exp_pos _).le]
    tauto
  · simp [hp]

theorem floor_log {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    let m := min N ⌊Real.exp v⌋₊
    0 < m ∧ Real.log m ≤ v ∧ min v (Real.log N) ≤ Real.log m + 1 := by
  let k := ⌊Real.exp v⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hv)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have hl : Real.log k ≤ v := (Real.log_le_iff_le_exp h).mpr (Nat.floor_le (by positivity))
  have hm : v ≤ Real.log k+1 := by
    have h₁ := Nat.lt_floor_add_one (Real.exp v)
    have h₂ : Real.exp v ≤ 2*k := by
      change Real.exp v < (k:ℝ)+1 at h₁
      linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    have h₃ := Real.log_le_log (Real.exp_pos v) h₂
    rw [Real.log_exp,Real.log_mul (by norm_num) h.ne'] at h₃
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  change 0 < min N k ∧ Real.log ↑(min N k) ≤ v ∧ _
  have hp : 0 < min N k := lt_min hn hk
  refine ⟨hp,(Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast min_le_right N k)).trans hl,?_⟩
  change _ ≤ Real.log ↑(min N k) + 1
  rcases le_total N k with h|h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans hm


theorem logPrimes_le {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    (∑ p ∈ logPrimes N v, odds p * Real.log p) ≤ v + C := by
  obtain ⟨hp,hl,_⟩ := floor_log hn hv
  rw [logPrimes_eq]
  exact (odds_sum hp).trans (by unfold C; linarith)

theorem logPrimes_ge {N : ℕ} {v : ℝ} (hn : 0 < N) (hv : 0 ≤ v) :
    min v (Real.log N) - C ≤ ∑ p ∈ logPrimes N v, g p * Real.log p := by
  obtain ⟨hp,_,hl⟩ := floor_log hn hv
  rw [logPrimes_eq]
  apply le_trans _ (g_lower hp)
  unfold C
  linarith [surplus_nn]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def height (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p
def mass (s : Finset ℕ) : ℝ := ∏ p ∈ s, odds p

def B (N : ℕ) := ∑ s ∈ (primes N).powerset, mass s

def G (N : ℕ) (u : ℝ) :=
  ∑ s ∈ (primes N).powerset with height s ≤ u, mass s

def ramp (u : ℝ) (s : Finset ℕ) := max (u-height s) 0

def A (N : ℕ) (u : ℝ) :=
  ∑ s ∈ (primes N).powerset, mass s * ramp u s

theorem hpos {N : ℕ} {s : Finset ℕ} (hs : s ∈ (primes N).powerset) :
    0 ≤ height s := sum_nonneg fun p hp => Real.log_nonneg
      (by exact_mod_cast (mem_primes.mp (mem_powerset.mp hs hp)).1.pos)

theorem mpos {N : ℕ} {s : Finset ℕ} (hs : s ∈ (primes N).powerset) :
    0 < mass s := prod_pos fun _ hp => odds_pos (mem_powerset.mp hs hp)

theorem B_prod (N : ℕ) : B N = ∏ p ∈ primes N, (1+odds p) := by
  rw [prod_one_add]; rfl

theorem B_ge (N : ℕ) : 1 ≤ B N := by
  rw [B_prod]
  exact one_le_prod fun _ hp => le_add_of_nonneg_right (odds_pos hp).le

theorem G_ge {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : 1 ≤ G N u := by
  have he : ∅ ∈ (primes N).powerset.filter (fun s => height s ≤ u) := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [height]⟩
  exact le_trans (le_of_eq (by simp [mass] : 1 = mass ∅))
    (single_le_sum (fun _ h => (mpos (mem_filter.mp h).1).le) he)

theorem G_mono (N : ℕ) : Monotone (G N) := by
  intro u v huv
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 huv⟩)
    (fun _ h _ => (mpos (mem_filter.mp h).1).le)

theorem G_le (N : ℕ) (u : ℝ) : G N u ≤ B N :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ h _ => (mpos h).le


theorem shift_mass {N p : ℕ} (hp : p ∈ primes N) (f : Finset ℕ → ℝ) :
    ∑ s ∈ (primes N).powerset, mass s * f s =
      ∑ s ∈ ((primes N).erase p).powerset, mass s * (f s + odds p * f (insert p s)) := by
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p (primes N)),← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have he : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
  rw [mass,mass,prod_insert he]
  ring

theorem primesum (N : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ (primes N).powerset, mass s * (height s * f (height s)) =
    ∑ p ∈ primes N, odds p * Real.log p *
      ∑ s ∈ ((primes N).erase p).powerset, mass s * f (height s + Real.log p) := by
  let L (p : ℕ) (s : Finset ℕ) := if p ∈ s then Real.log p * f (height s) else 0
  have he (s : Finset ℕ) (hs : s ∈ (primes N).powerset) :
      mass s * (height s * f (height s)) = ∑ p ∈ primes N, mass s * L p s := by
    unfold L
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hs),← sum_mul]
    rfl
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [shift_mass hp (L p),mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
  simp only [L,h,if_false,mem_insert_self,if_true,height,sum_insert h]
  rw [add_comm (Real.log p)]
  ring


theorem omit_sum {N p : ℕ} (hp : p ∈ primes N) {f : ℝ → ℝ}
    (hn : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    let q := ∑ s ∈ (primes N).powerset, mass s * f (height s)
    let r := ∑ s ∈ ((primes N).erase p).powerset, mass s * f (height s)
    g p*q ≤ odds p*r ∧ r ≤ q := by
  dsimp only
  rw [shift_mass hp (fun s => f (height s)),mul_sum,mul_sum]
  have he (s : Finset ℕ) (hs : s ∈ ((primes N).erase p).powerset) :
      0 < mass s ∧ f (height (insert p s)) ≤ f (height s) := by
    refine ⟨mpos (N:=N) (mem_powerset.mpr ((mem_powerset.mp hs).trans (erase_subset ..))),hf ?_⟩
    have h : p ∉ s := fun h => (notMem_erase p _) (mem_powerset.mp hs h)
    rw [height,height,sum_insert h]
    exact le_add_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.pos))
  constructor <;> apply sum_le_sum <;> intro s hs
  · have ha := mul_le_mul_of_nonneg_left (he s hs).2 (odds_pos hp).le
    calc
      _ ≤ g p * (mass s * (f (height s) + odds p * f (height s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ha) (he s hs).1.le) (g_range hp).1.le
      _ = g p * (1+odds p) * (mass s * f (height s)) := by ring
      _ = _ := by rw [g_mul_odds hp]
  · exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (odds_pos hp).le (hn _))) (he s hs).1.le

theorem first_moment {N : ℕ} (hn : 0 < N) :
    ∑ s ∈ (primes N).powerset, mass s * height s ≤ B N * (Real.log N + 27) := by
  have h := primesum N (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g_sum hn) (zero_le_one.trans (B_ge _)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => le_of_eq ?_
  have he := shift_mass hp (fun _ => 1)
  simp only [mul_one,← sum_mul] at he
  rw [B,he,show ∀ x : ℝ, x * (1+odds p)*(g p*Real.log p) =
      g p*(1+odds p) * Real.log p * x by intro x; ring,g_mul_odds hp]


theorem A_lower {N : ℕ} (hn : 0 < N) (u : ℝ) : B N * (u-Real.log N-27) ≤ A N u := by
  have h := first_moment hn
  have h₁ : ∑ s ∈ (primes N).powerset, mass s * (u-height s) ≤ A N u :=
    sum_le_sum fun _ hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (mpos hs).le
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h₁
  unfold B at *
  linarith only [h,h₁]

def cut (u x : ℝ) : ℝ := if x ≤ u then 1 else 0

theorem cut_nn (u t : ℝ) : 0 ≤ cut u t := by unfold cut; split <;> norm_num

theorem cut_anti (u : ℝ) : Antitone (cut u) := by
  intro a b h
  unfold cut
  split_ifs <;> norm_num1
  all_goals linarith

theorem G_eq (N : ℕ) (u : ℝ) :
    G N u = ∑ s ∈ (primes N).powerset, mass s * cut u (height s) := by
  simp [G,cut,sum_filter,mul_ite]

theorem G_identity (N : ℕ) (u : ℝ) :
    u*G N u - A N u =
    ∑ p ∈ primes N, odds p * Real.log p *
      ∑ s ∈ ((primes N).erase p).powerset, mass s * cut u (height s + Real.log p) := by
  rw [← primesum,G_eq,mul_sum,A,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : height s ≤ u
  · rw [cut,if_pos h,ramp,max_eq_left (by linarith)]; ring
  · rw [cut,if_neg h,ramp,max_eq_right (by linarith)]; ring


theorem log_nn {N p : ℕ} (hp : p ∈ primes N) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.pos)

theorem swapG (N : ℕ) (u : ℝ) (w : ℕ → ℝ) :
    (∑ p ∈ primes N, w p * Real.log p *
      ∑ s ∈ (primes N).powerset, mass s * cut u (height s + Real.log p)) =
    ∑ s ∈ (primes N).powerset, mass s *
      ∑ p ∈ logPrimes N (u-height s), w p * Real.log p := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [logPrimes,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold cut
  simp only [le_sub_iff_add_le']
  split <;> ring

theorem G_between (N : ℕ) (u : ℝ) :
    let T := fun w : ℕ → ℝ => ∑ s ∈ (primes N).powerset, mass s *
      ∑ p ∈ logPrimes N (u-height s), w p * Real.log p
    T g ≤ u*G N u - A N u ∧ u*G N u - A N u ≤ T odds := by
  dsimp only
  rw [← swapG,← swapG,G_identity]
  constructor <;> refine sum_le_sum fun p hp => ?_
  · have h := omit_sum hp (f:=fun t => cut u (t + Real.log p))
      (fun _ => cut_nn ..) (fun a b hab => cut_anti u (add_le_add_left hab _))
    rw [mul_right_comm,mul_right_comm (odds p)]
    exact mul_le_mul_of_nonneg_right h.1 (log_nn hp)
  · have h := omit_sum hp (f:=fun t => cut u (t + Real.log p))
      (fun _ => cut_nn ..) (fun a b hab => cut_anti u (add_le_add_left hab _))
    exact mul_le_mul_of_nonneg_left h.2 (mul_nonneg (odds_pos hp).le (log_nn hp))


theorem logPrimes_neg (N : ℕ) {v : ℝ} (hv : v < 0) : logPrimes N v = ∅ := by
  ext p
  simp only [logPrimes,mem_filter,notMem_empty,iff_false]
  exact fun h => hv.not_ge ((log_nn h.1).trans h.2)

theorem G_upper {N : ℕ} (hn : 0 < N) (u : ℝ) : (u-C)*G N u ≤ 2*A N u := by
  have h : u*G N u - A N u ≤ A N u + C * G N u := by
    refine (G_between N u).2.trans ?_
    rw [A,G_eq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [mul_left_comm C,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mpos hs).le
    unfold ramp cut
    split
    next h =>
      rw [max_eq_left (by linarith),mul_one]
      exact logPrimes_le hn (by linarith)
    next h => rw [max_eq_right (by linarith),logPrimes_neg N (by linarith)]; simp
  linarith


theorem G_lower {N : ℕ} (hn : 0 < N) (u : ℝ) :
    2*A N u - A N (u-Real.log N) ≤ (u+C)*G N u := by
  have h : A N u - A N (u-Real.log N) - C * G N u ≤ u*G N u - A N u := by
    refine le_trans ?_ (G_between N u).1
    rw [A,A,G_eq,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [mul_left_comm C,← mul_sub,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (mpos hs).le
    have hz := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
    unfold ramp cut
    split
    next h =>
      rw [max_eq_left (by linarith),mul_one]
      apply le_trans _ (logPrimes_ge hn (by linarith : 0 ≤ u - height s))
      gcongr
      apply le_min
      · exact sub_le_self _ (le_max_right ..)
      · linarith [le_max_left (u - Real.log N - height s) 0]
    next h =>
      rw [max_eq_right (by linarith),max_eq_right (by linarith),logPrimes_neg N (by linarith)]
      simp
  linarith

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

def D : ℝ := C + 1

theorem D_ge : 31 ≤ D := by unfold D; linarith [C_ge]

theorem A_diff (N : ℕ) {u v : ℝ} (huv : u ≤ v) :
    A N v - A N u ≤ (v-u)*G N v := by
  rw [A,A,G_eq,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm (v-u),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mpos hs).le
  unfold ramp cut
  split
  next h =>
    rw [max_eq_left (by linarith),mul_one]
    linarith [le_max_left (u-height s) 0]
  next h => rw [max_eq_right (by linarith),max_eq_right (by linarith)]; simp

theorem A_step {N : ℕ} (hn : 0 < N) {u v : ℝ} (hu : D < u)
    (huv : u ≤ v) (hv : v ≤ u+1) :
    A N v * (u-D)^2 ≤ A N u * (v-D)^2 := by
  have he : 2*(v-D)^2 ≤ (v-C)*(v+u-2*D) := by
    rw [D] at *
    nlinarith [mul_nonneg (by linarith : 0 ≤ u+1-v) (by linarith : 0 ≤ v-C)]
  have hg : 0 ≤ G N v := zero_le_one.trans (G_ge (by linarith [D_ge]) N)
  have hh := mul_le_mul_of_nonneg_right he hg
  have hi := mul_le_mul_of_nonneg_right (G_upper hn v) (show 0 ≤ v+u-2*D by linarith)
  have hk : G N v * (v-D)^2 ≤ A N v * (v+u-2*D) := by linarith only [hh,hi]
  have hj := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr huv)
  have hl := mul_le_mul_of_nonneg_right (A_diff N huv) (sq_nonneg (v-D))
  linarith only [hj,hl]


theorem A_ratio_aux {N : ℕ} (hn : 0 < N) {u : ℝ} (hu : D < u)
    (k : ℕ) {v : ℝ} (huv : u ≤ v) (hv : v ≤ u + k) :
    A N v / (v-D)^2 ≤ A N u / (u-D)^2 := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hv
    rw [le_antisymm hv huv]
  | succ k ih =>
    push_cast at hv
    have hm : u ≤ max u (v-1) := le_max_left ..
    apply le_trans _ (ih hm (max_le (by simp) (by linarith)))
    exact (div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)).mpr
      (A_step hn (hu.trans_le hm) (max_le huv (by linarith))
        (by linarith [le_max_right u (v-1)]))

theorem A_quad {N : ℕ} (hn : 0 < N) (hz : 0 < Real.log N) {u : ℝ}
    (hu : D < u) (hu' : u ≤ 2*Real.log N + D) :
    B N * (u-D)^2 ≤ 4*Real.log N * A N u := by
  let v := 2*Real.log N + D
  have hv : D < v := by unfold v; linarith
  have he := (div_le_div_iff₀ (pow_pos (sub_pos.mpr hv) 2) (pow_pos (sub_pos.mpr hu) 2)).mp
    (A_ratio_aux hn hu ⌈v-u⌉₊ hu' (by linarith [Nat.le_ceil (v-u)]))
  have ha : B N * Real.log N ≤ A N v := by
    apply le_trans _ (A_lower hn v)
    exact mul_le_mul_of_nonneg_left (by unfold v; linarith [D_ge]) (zero_le_one.trans (B_ge _))
  apply le_of_mul_le_mul_left _ hz
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (u-D))
  unfold v at *
  linarith only [he,hb]

theorem A_zero {u : ℝ} (hu : u ≤ 0) (N : ℕ) : A N u = 0 := by
  refine sum_eq_zero fun s hs => ?_
  rw [ramp,max_eq_right (sub_nonpos.mpr (hu.trans (hpos hs))),mul_zero]

theorem A_z {N : ℕ} (hn : 0 < N) :
    2*A N (Real.log N) ≤ (Real.log N+C)*G N (Real.log N) := by
  simpa only [sub_self,A_zero le_rfl,sub_zero] using G_lower hn (Real.log N)


theorem A_convex (N : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * A N u ≤ u * A N v := by
  rw [A,A,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm v,mul_left_comm u]
  apply mul_le_mul_of_nonneg_left _ (mpos hs).le
  by_cases h : height s ≤ u
  · rw [ramp,ramp,max_eq_left (by linarith),max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right huv (hpos hs)]
  · rw [ramp,max_eq_right (by linarith),mul_zero]
    exact mul_nonneg hu (le_max_right ..)

theorem G_mid {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ u) (hu' : u ≤ 2 * Real.log N) :
    2*A N u ≤ (u+C + 0.501 * (u-Real.log N)) * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have he : A N (Real.log N) ≤ 0.501 * Real.log N * G N u := by
    have ht := mul_le_mul (show Real.log N + C ≤ 2*(0.501*Real.log N) by
        unfold D at hz; linarith [C_ge]) (G_mono N hu)
        (zero_le_one.trans (G_ge hp.le N)) (by positivity)
    linarith only [ht,A_z hn]
  have hm : A N (u-Real.log N) ≤ 0.501 * (u-Real.log N) * G N u := by
    apply le_of_mul_le_mul_left _ hp
    apply le_trans (A_convex N (sub_nonneg.mpr hu) (by linarith))
    exact le_trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)) (by apply le_of_eq; ring)
  linarith only [G_lower hn u,hm]


theorem G_small {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ 100*u) (hu' : u ≤ 2 * Real.log N) :
    u * B N ≤ 2.52 * Real.log N * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hg : 0 ≤ G N u := zero_le_one.trans (G_ge (by linarith) N)
  have hdu : D < u := by linarith [D_ge]
  have he : 2*A N u ≤ 1.252*u*G N u := by
    rcases le_total u (Real.log N) with hv|hv
    · have h := G_lower hn u
      rw [A_zero (sub_nonpos.mpr hv),sub_zero] at h
      apply h.trans
      exact mul_le_mul_of_nonneg_right (by unfold D at *; linarith [C_ge]) hg
    · apply (G_mid hn hz hv hu').trans
      exact mul_le_mul_of_nonneg_right (by unfold D at *; linarith [C_ge]) hg
  have hq := A_quad hn hp hdu (show u ≤ 2*Real.log N+D by linarith [D_ge])
  have hl : (0.999*u)^2 ≤ (u-D)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hb := mul_le_mul_of_nonneg_left hl (zero_le_one.trans (B_ge N))
  have ht := mul_le_mul_of_nonneg_left he hp.le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
  linarith only [hb,ht,hq,show 0 ≤ u*Real.log N*G N u from
    mul_nonneg (mul_nonneg (by linarith) hp.le) hg]


theorem G_large {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : 2*Real.log N ≤ u) :
    B N ≤ 1.26 * G N u := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hg : 0 ≤ G N u := zero_le_one.trans (G_ge (by linarith) N)
  have h₁ := mul_le_mul_of_nonneg_left (G_mono N (by linarith : Real.log N ≤ u))
    (show 0 ≤ Real.log N+C by linarith [C_ge])
  have h₂ := A_diff N (show Real.log N ≤ u-Real.log N by linarith)
  have h₃ := mul_le_mul_of_nonneg_left (G_mono N (by linarith : u-Real.log N ≤ u))
    (show 0 ≤ u-Real.log N-Real.log N by linarith)
  have h : 2* (u-Real.log N-27)*B N ≤ (2*u-1.5*Real.log N+1.5*C)*G N u := by
    linarith only [h₁,h₂,h₃,A_lower hn u,G_lower hn u,A_z hn]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(u-Real.log N-27) by linarith [D_ge])
  apply h.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold D at hz; linarith [C_ge]) hg

theorem G_bound {N : ℕ} (hn : 0 < N) (hz : 100000 * D ≤ Real.log N)
    {u : ℝ} (hu : Real.log N ≤ 100*u) :
    u * B N ≤ 1.26 * max (2*Real.log N) u * G N u := by
  rcases le_total u (2*Real.log N) with h|h
  · rw [max_eq_left h]
    linarith only [G_small hn hz hu h]
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (G_large hn hz h)
      (by linarith [D_ge] : 0 ≤ u)]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem primes_mono {M N : ℕ} (h : M ≤ N) : primes M ⊆ primes N := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := mem_primes.mp hp
  exact mem_primes.mpr ⟨ha,hb,hc.trans h⟩

def Q (N : ℕ) := ∑ p ∈ primes N, g p * Real.log p

theorem Q_bounds {N : ℕ} (hn : 0 < N) : Real.log N-C ≤ Q N ∧ Q N ≤ Real.log N+C := by
  unfold Q C
  constructor <;> linarith [g_lower hn,g_sum hn,surplus_nn]

theorem prefix_sum {w : ℕ → ℝ} (N : ℕ) :
    2 * (∑ p ∈ primes N, w p * (∑ q ∈ primes p, w q)) =
    (∑ p ∈ primes N, w p)^2 + ∑ p ∈ primes N, (w p)^2 := by
  let L := fun p q => if q ≤ p then w p * w q else 0
  have hh : ∑ p ∈ primes N, w p * (∑ q ∈ primes p, w q) =
      ∑ p ∈ primes N, ∑ q ∈ primes N, L p q := by
    apply sum_congr rfl
    intro p hp
    unfold L
    rw [← sum_filter,mul_sum]
    have he : (primes N).filter (· ≤ p) = primes p := by
      ext q
      simp only [mem_filter,mem_primes]
      have := (mem_primes.mp hp).2.2
      grind
    rw [he]
  rw [hh,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,pow_two,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_add_distrib,mul_sum]
  have hi : (w p)^2 = ∑ q ∈ primes N, if q=p then (w p)^2 else 0 := by simp [hp]
  rw [hi,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold L
  rcases lt_trichotomy q p with h|h|h
  · simp [h.le,h.not_ge,h.ne]
  · subst q; simp [pow_two]
  · simp [h.le,h.not_ge,h.ne',mul_comm]


theorem log_le_num {p : ℕ} (hp : 0 < p) : Real.log p ≤ p :=
  (Real.log_le_sub_one_of_pos (by exact_mod_cast hp : (0:ℝ) < p)).trans (by linarith)

theorem Q_square {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ primes N, g p * (Real.log p)^2 ≤ 0.501 * (Real.log N)^2 := by
  let w := fun p : ℕ => g p * Real.log p
  have hp (p : ℕ) (h : p ∈ primes N) : 0 ≤ w p :=
    mul_nonneg (g_range h).1.le (log_nn h)
  have hd : ∑ p ∈ primes N, (w p)^2 ≤ 2*Q N := by
    change _ ≤ 2 * ∑ p ∈ primes N, w p
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (hp p h)
    have ha := (mem_primes.mp h).1.pos
    calc
      _ ≤ g p * p := mul_le_mul_of_nonneg_left (log_le_num ha) (g_range h).1.le
      _ = 2 := div_mul_cancel₀ _ (by exact_mod_cast ha.ne')
  have he : ∑ p ∈ primes N, g p * (Real.log p)^2 ≤
      (∑ p ∈ primes N, w p * Q p) + C*Q N := by
    change _ ≤ _ + C * ∑ p ∈ primes N, w p
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    rw [sq,← mul_assoc,mul_comm C,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(Q_bounds (mem_primes.mp h).1.pos).1]) (hp p h)
  have hh : 2*(∑ p ∈ primes N, w p*Q p) = (Q N)^2 + ∑ p ∈ primes N, (w p)^2 :=
    prefix_sum N
  have hq : 0 ≤ Q N := sum_nonneg hp
  have ht : Q N ≤ 1.00001 * Real.log N := by
    unfold D at hz
    linarith [(Q_bounds hn).2]
  have hs := pow_le_pow_left₀ hq ht 2
  have hb := mul_le_mul (show D ≤ 0.00001 * Real.log N by linarith) ht hq
    (by linarith [D_ge])
  unfold D at hb
  linarith only [hb,hs,hh,hd,he,sq_nonneg (Real.log N)]


def R (N : ℕ) := ∑ p ∈ primes N, g p

theorem Q_step (t : ℕ) : Q (t+1) - Q t = (R (t+1) - R t)* Real.log (t+1:ℕ) := by
  unfold R Q
  rw [← sum_sdiff_eq_sub (primes_mono t.le_succ),
    ← sum_sdiff_eq_sub (primes_mono t.le_succ),sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_sdiff,mem_primes] at hp
  rw [show p=t+1 by grind]


def E (Y t : ℕ) := Real.log t - Real.log Y + 2*C - (Q t-Q Y)

theorem E_nn {Y t : ℕ} (hy : 0 < Y) (ht : 0 < t) : 0 ≤ E Y t := by
  unfold E
  linarith [(Q_bounds ht).2,(Q_bounds hy).1]

theorem E_step {Y t : ℕ} (hy : 0 < Y) (ht : 0 < t) (hl : 0 < Real.log t) :
    R (t+1) + E Y (t+1) / Real.log (t+1:ℕ) ≤
    R t + E Y t / Real.log t + (Real.log (Real.log (t+1:ℕ)) - Real.log (Real.log t)) := by
  have hm : Real.log t ≤ Real.log (t+1:ℕ) :=
    Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast t.le_succ)
  have hp := hl.trans_le hm
  have he : E Y t / Real.log (t+1:ℕ) ≤ E Y t / Real.log t :=
    div_le_div_of_nonneg_left (E_nn hy ht) hl hm
  have h := Real.log_le_sub_one_of_pos (div_pos hl hp)
  rw [Real.log_div hl.ne' hp.ne'] at h
  have hi : R (t+1) + E Y (t+1) / Real.log (t+1:ℕ) =
      R t + E Y t / Real.log (t+1:ℕ) + (1-Real.log t / Real.log (t+1:ℕ)) := by
    unfold E
    field_simp
    linarith only [Q_step t]
  linarith only [hi,he,h]

theorem R_bound {Y N : ℕ} (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    R N - R Y ≤ Real.log (Real.log N) - Real.log (Real.log Y) + 2*C/Real.log Y := by
  have hm (t : ℕ) (ht : Y ≤ t) : 0 < Real.log t :=
    hl.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast ht))
  have h : R N + E Y N / Real.log N ≤
      R Y + 2*C/Real.log Y + (Real.log (Real.log N)-Real.log (Real.log Y)) := by
    induction N, hn using Nat.le_induction with
    | base => simp [E]
    | succ t ht ih => linarith only [ih,E_step hy (hy.trans_le ht) (hm t ht)]
  linarith only [h,div_nonneg (E_nn hy (hy.trans_le hn)) (hm N hn).le]


theorem R_bound_pow {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    {k : ℕ} (hk : 0 < k) :
    R (N^k) - R N ≤ Real.log k + 0.00002 := by
  have ht : 0 < Real.log N := by linarith [D_ge]
  apply le_trans (R_bound hn ht (Nat.le_self_pow hk.ne' N))
  rw [Nat.cast_pow,Real.log_pow, Real.log_mul (by exact_mod_cast hk.ne') ht.ne']
  have he : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    unfold D at hz
    linarith
  linarith

def band (N : ℕ) := primes (N^8) \ primes N

theorem band_bounds {N p : ℕ} (hn : 0 < N) (hp : p ∈ band N) :
    p ∈ primes (N^8) ∧ N < p ∧ Real.log N < Real.log p ∧ Real.log p ≤ 8 * Real.log N := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht,hm,he⟩ := mem_primes.mp ha
  have hl : N < p := lt_of_not_ge (fun h => hb (mem_primes.mpr ⟨ht,hm,h⟩))
  refine ⟨ha,hl,Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hl),?_⟩
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using
    Real.log_le_log (by exact_mod_cast ht.pos : (0:ℝ) < p) (by exact_mod_cast he : (p:ℝ) ≤ ↑(N^8:ℕ))

theorem R_eight {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ band N, g p ≤ 2.08 := by
  rw [band,sum_sdiff_eq_sub (primes_mono (Nat.le_self_pow (by decide) N))]
  change R (N^8)-R N ≤ _
  apply le_trans (R_bound_pow hn hz (by decide))
  rw [show ((8:ℕ):ℝ) = (2:ℝ)^3 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]


def fee (N p : ℕ) : ℝ := 8*Real.log N - Real.log p

theorem band_main {N : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ band N, g p * max (4*Real.log N) (fee N p) ≤ 10.88 * Real.log N := by
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hr : R (N^4) - R N ≤ 1.387 := by
    apply le_trans (R_bound_pow hn hz (by decide))
    rw [show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hq : 2.999 * Real.log N ≤ Q (N^4) - Q N := by
    have h := (Q_bounds (pow_pos hn 4)).1
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h
    unfold D at hz
    linarith only [h,(Q_bounds hn).2,hz,C_ge]
  have he (p : ℕ) (hp : p ∈ band N) :
      g p * max (4*Real.log N) (fee N p) = g p * (4*Real.log N) +
        if p ≤ N^4 then g p * (4*Real.log N) - g p * Real.log p else 0 := by
    have hs := (mem_primes.mp (band_bounds hn hp).1).1.pos
    unfold fee
    split
    next h =>
      have hb := Real.log_le_log (by exact_mod_cast hs : (0:ℝ) < p)
        (by exact_mod_cast h : (p:ℝ) ≤ ↑(N^4:ℕ))
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hb
      rw [max_eq_right (by linarith)]
      ring
    next h =>
      have hb := Real.log_le_log (by exact_mod_cast pow_pos hn 4 : (0:ℝ) < ↑(N^4:ℕ))
        (by exact_mod_cast le_of_not_ge h : ((N^4:ℕ):ℝ) ≤ ↑p)
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hb
      rw [max_eq_left (by linarith),add_zero]
  have hf : (band N).filter (· ≤ N^4) = primes (N^4) \ primes N := by
    have hb : N^4 ≤ N^8 := Nat.pow_le_pow_right hn (by decide)
    ext p
    simp only [band,mem_filter,mem_sdiff,mem_primes]
    grind
  have hm := primes_mono (Nat.le_self_pow (by decide : 4 ≠ 0) N)
  rw [sum_congr rfl he,sum_add_distrib,← sum_filter,hf,sum_sub_distrib,
      ← sum_mul,← sum_mul,sum_sdiff_eq_sub hm,sum_sdiff_eq_sub hm]
  change (∑ p ∈ band N, g p) * _ + ((R (N^4)-R N)*_ - (Q (N^4)-Q N)) ≤ _
  linarith only [hq,mul_le_mul_of_nonneg_right hr ht.le,
    mul_le_mul_of_nonneg_right (R_eight hn hz) ht.le,ht]


def level (N p : ℕ) := (fee N p + 0.02*Real.log N) / 2

theorem fee_bounds {N p : ℕ} (hn : 0 < N) (hp : p ∈ band N) :
    0 ≤ fee N p ∧ fee N p ≤ 7*Real.log N ∧ Real.log N ≤ 100*level N p := by
  obtain ⟨_,_,ha,hb⟩ := band_bounds hn hp
  unfold level fee
  constructor
  · linarith
  constructor <;> linarith

theorem fee_B {N p : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N) (hp : p ∈ band N) :
    fee N p * B N ≤ 1.26 * max (4*Real.log N) (fee N p) * G N (level N p) := by
  obtain ⟨ha,_,hb⟩ := fee_bounds hn hp
  have hg : 0 ≤ G N (level N p) := zero_le_one.trans (G_ge (by linarith [D_ge]) N)
  rcases le_total (level N p) (2*Real.log N) with h|h
  · have hm := mul_le_mul_of_nonneg_right (le_max_left (4*Real.log N) (fee N p)) hg
    have hf : fee N p ≤ 2*level N p := by unfold level; linarith [D_ge]
    linarith only [hm,G_small hn hz hb h,mul_le_mul_of_nonneg_right hf (zero_le_one.trans (B_ge N))]
  · have hm := mul_le_mul_of_nonneg_right (le_max_right (4*Real.log N) (fee N p)) hg
    linarith only [hm,mul_le_mul_of_nonneg_left (G_large hn hz h) ha]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem padded_exists (n p : ℕ) (hp : p.Prime ∧ p%4=3) :
    ∃ u : Finset ℕ, blocked n p ⊆ u ∧ u ⊆ range p ∧ u.card = 2 :=
  exists_subsuperset_card_eq (filter_subset ..) (bad_roots hp.1 hp.2 n)
    (by rw [card_range]; exact hp.1.two_le)

def padded (n p : ℕ) := if h : p.Prime ∧ p%4=3 then (padded_exists n p h).choose else ∅

theorem pad_spec (n : ℕ) {N p : ℕ} (hp : p ∈ primes N) :
    blocked n p ⊆ padded n p ∧ padded n p ⊆ range p ∧ (padded n p).card = 2 := by
  have ha := mem_primes.mp hp
  have h : p.Prime ∧ p%4=3 := ⟨ha.1,ha.2.1⟩
  rw [padded,dif_pos h]
  exact (padded_exists n p h).choose_spec

def I (n p x : ℕ) : ℝ := if x%p ∈ padded n p then 1 else 0

def Approx (S : Finset ℕ) (f : ℕ → ℝ) (m U : ℝ) : Prop :=
  |m| ≤ U ∧ ∀ a k H : ℕ, (∀ q ∈ S, q.Coprime k) →
    |(∑ i ∈ range H, f (a+k*i)) - H*m| ≤ U

theorem approx_one (S : Finset ℕ) : Approx S (fun _ => 1) 1 1 := by
  simp [Approx]

theorem len_real {p H r : ℕ} (hp : 0 < p) : |(len p H r:ℝ) - H/(p:ℝ)| ≤ 1 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (len_error (H:=H) (r:=r) hp)
  push_cast at h
  exact h

theorem sum_class (f : ℕ → ℝ) (a k H : ℕ) {p j : ℕ} (hj : j < p) :
    (∑ i ∈ range H with i%p=j, f (a+k*i)) =
    ∑ i ∈ range (len p H j), f (a+k*j+k*p*i) := by
  symm
  apply sum_bij (fun i _ => j+p*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((len_spec hj).mp (mem_range.mp hi)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]⟩
  · intro i _ i' _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel e)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    have he : j+p*(i/p) = i := by rw [← hr,Nat.mod_add_div]
    exact ⟨i/p,mem_range.mpr ((len_spec hj).mpr (he.symm ▸ mem_range.mp hi)),he⟩
  · intro i _
    congr 1
    ring


variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}

theorem Approx.nn (h : Approx S f m U) : 0 ≤ U := (abs_nonneg _).trans h.1

theorem Approx.residue (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (a k H : ℕ) (hk : ∀ q ∈ insert p S, q.Coprime k)
    (r : ℕ) (hr : r < p) :
    |(∑ i ∈ range H with (a+k*i)%p=r, f (a+k*i)) - H/(p:ℝ)*m| ≤ 2*U := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=a) (hk p (mem_insert_self ..)) hr
  simp only [he]
  rw [sum_class f a k H hj]
  have ht := h.2 (a+k*j) (k*p) (len p H j) fun q hq =>
    Nat.coprime_mul_iff_right.mpr ⟨hk q (mem_insert_of_mem hq),hs q hq⟩
  have hl : |((len p H j:ℝ) - H/(p:ℝ))*m| ≤ U := by
    rw [abs_mul]
    exact (mul_le_mul (len_real (mem_primes.mp hp).1.pos) h.1 (abs_nonneg _) zero_le_one).trans
      (by simp)
  rw [abs_le] at *
  constructor <;> linarith

theorem Approx.hit (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => I n p x * f x) (g p*m) (4*U) := by
  constructor
  · rw [abs_mul,abs_of_pos (g_range hp).1]
    apply le_trans (mul_le_mul (g_range hp).2.le h.1 (abs_nonneg _) zero_le_one)
    linarith [h.nn]
  intro a k H hk
  have h₁ := pad_spec n hp
  let v := fun r => (∑ i ∈ range H with (a+k*i)%p=r, f (a+k*i)) - H/(p:ℝ)*m
  have he : |∑ r ∈ padded n p, v r| ≤ 4*U := by
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans (sum_le_sum fun r hr => h.residue hp hs a k H hk r (mem_range.mp (h₁.2.1 hr)))
    rw [sum_const,h₁.2.2,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  unfold v at he
  rw [sum_sub_distrib,sum_fiberwise_eq_sum_filter,sum_const,h₁.2.2,
    nsmul_eq_mul,Nat.cast_ofNat] at he
  simp only [I,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [g,show H*((2:ℝ)/p*m) = 2*(H/(p:ℝ)*m) by ring]
  exact he


theorem Approx.mono (h : Approx S f m U) {V : ℝ} (hs : S ⊆ T) (hv : U ≤ V) :
    Approx T f m V :=
  ⟨h.1.trans hv,fun a k H hk => (h.2 a k H fun q hq => hk q (hs hq)).trans hv⟩

theorem Approx.scale (h : Approx S f m U) (c : ℝ) :
    Approx S (fun x => c*f x) (c*m) (|c| * U) := by
  constructor
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  intro a k H hk
  rw [← mul_sum,mul_left_comm (H:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2 a k H hk) (abs_nonneg _)

theorem Approx.add (h : Approx S f m U) {f' : ℕ → ℝ} {m' V : ℝ} (h' : Approx S f' m' V) :
    Approx S (fun x => f x + f' x) (m+m') (U+V) := by
  constructor
  · exact (abs_add_le ..).trans (add_le_add h.1 h'.1)
  intro a k H hk
  rw [sum_add_distrib,mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.2 a k H hk) (h'.2 a k H hk))

theorem approx_sum {ι : Type*} {d : Finset ι} {F : ι → ℕ → ℝ} {M V : ι → ℝ}
    (h : ∀ i ∈ d, Approx S (F i) (M i) (V i)) :
    Approx S (fun x => ∑ i ∈ d, F i x) (∑ i ∈ d, M i) (∑ i ∈ d, V i) := by
  constructor
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).1)
  intro a k H hk
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).2 a k H hk)

theorem Approx.linear (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) :
    Approx (insert p S) (fun x => (a+b*I n p x)*f x) ((a+b*g p)*m) (20*U) := by
  have he := ((h.mono (subset_insert p S) le_rfl).scale a).add ((h.hit hp hs n).scale b)
  simp only [add_mul,mul_assoc]
  exact he.mono (Subset.refl _) (by linarith only [mul_le_mul_of_nonneg_right ha h.nn,mul_le_mul_of_nonneg_right hb h.nn])


def Y (n p x : ℕ) := odds p - (1+odds p)*I n p x

def Yd (n : ℕ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, Y n p x

theorem odds_le (hp : p ∈ primes N) : odds p ≤ 2 := by
  have ht := (mem_primes.mp hp).2.1
  have hg : g p ≤ 2/3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by exact_mod_cast (show 3 ≤ p by omega))
  rw [odds,div_le_iff₀ (sub_pos.mpr (g_range hp).2)]
  linarith

theorem one_Y (n x : ℕ) (hp : x%p ∈ padded n p) : Y n p x = -1 := by
  rw [Y,I,if_pos hp]; ring

theorem zero_Y (n x : ℕ) (hp : x%p ∉ padded n p) : Y n p x = odds p := by
  rw [Y,I,if_neg hp]; ring

theorem Approx.Y_single (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => Y n p x*f x) 0 (20*U) := by
  have he := h.linear hp hs n (a:=odds p) (b:=-(1+odds p))
    (by rw [abs_of_pos (odds_pos hp)]; linarith [odds_le hp])
    (by rw [abs_le]; constructor <;> linarith [odds_le hp,odds_pos hp])
  have hi : odds p + -(1+odds p)*g p = 0 := by linarith [g_mul_odds hp]
  rw [hi,zero_mul] at he
  simpa only [Y,neg_mul,sub_eq_add_neg] using he

theorem Approx.Y_double (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => Y n p x^2*f x) (odds p*m) (20*U) := by
  have hu : odds p ^ 2 ≤ 4 := by nlinarith [odds_pos hp,odds_le hp]
  have he := h.linear hp hs n (a:=odds p^2) (b:=1-odds p^2)
    (by rw [abs_of_nonneg (sq_nonneg _)]; exact hu)
    (by rw [abs_le]; constructor <;> linarith [sq_nonneg (odds p)])
  have hi : odds p^2 + (1-odds p^2)*g p = odds p := by
    linarith only [g_mul_odds hp,congrArg (fun x => odds p*x) (g_mul_odds hp)]
  have hh (x : ℕ) : Y n p x^2 = odds p^2 + (1-odds p^2)*I n p x := by
    unfold Y I
    split <;> ring
  simp only [hh]
  rwa [hi] at he

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

def size (s : Finset ℕ) : ℝ := 20^s.card
def delta (d e : Finset ℕ) := if d = e then mass d else 0

theorem coprime_set (hs : S ⊆ primes N) (hp : p ∈ primes N) (hn : p ∉ S) :
    ∀ q ∈ S, q.Coprime p := by
  intro q hq
  exact (Nat.coprime_primes (mem_primes.mp (hs hq)).1 (mem_primes.mp hp).1).mpr
    (fun he => hn (he ▸ hq))

theorem Yd_insert (h : p ∉ d) (n x : ℕ) :
    Yd n (insert p d) x = Y n p x * Yd n d x := prod_insert h

theorem size_insert (h : p ∉ d) : size (insert p d) = 20*size d := by
  rw [size,size,card_insert_of_notMem h,pow_succ']

theorem approx_both (hs : S ⊆ primes N) (hp : p ∈ primes N)
    (hn : p ∉ S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset)
    (h : Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e)) :
    Approx (insert p S) (fun x => Yd n (insert p d) x*Yd n (insert p e) x)
      (delta (insert p d) (insert p e)) (size (insert p d)*size (insert p e)) := by
  have ha : p ∉ d := fun h => hn (mem_powerset.mp hd h)
  have hb : p ∉ e := fun h => hn (mem_powerset.mp he h)
  have hc : insert p d = insert p e ↔ d=e := by
    constructor
    · intro hi
      simpa only [erase_insert ha,erase_insert hb] using congrArg (fun s : Finset ℕ => s.erase p) hi
    · rintro rfl; rfl
  have hm : delta (insert p d) (insert p e) = odds p * delta d e := by
    simp [delta,hc,mass,prod_insert ha,mul_ite]
  have hh (x : ℕ) : Yd n (insert p d) x*Yd n (insert p e) x =
      Y n p x^2*(Yd n d x*Yd n e x) := by rw [Yd_insert ha,Yd_insert hb]; ring
  simp only [hh,hm,size_insert ha,size_insert hb]
  exact (h.Y_double hp (coprime_set hs hp hn) n).mono (Subset.refl _)
    (by linarith only [h.nn])


theorem approx_left (hs : S ⊆ primes N) (hp : p ∈ primes N)
    (hn : p ∉ S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset)
    (h : Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e)) :
    Approx (insert p S) (fun x => Yd n (insert p d) x*Yd n e x)
      (delta (insert p d) e) (size (insert p d)*size e) := by
  have ha : p ∉ d := fun h => hn (mem_powerset.mp hd h)
  have hb : p ∉ e := fun h => hn (mem_powerset.mp he h)
  have hc : insert p d ≠ e := by rintro rfl; exact hb (mem_insert_self ..)
  simp only [delta,if_neg hc,Yd_insert ha,size_insert ha,mul_assoc]
  exact h.Y_single hp (coprime_set hs hp hn) n

theorem delta_comm (d e : Finset ℕ) : delta d e = delta e d := by
  by_cases h : d=e
  · rw [h]
  · simp [delta,h,Ne.symm h]

theorem approx_pair (n : ℕ) (hs : S ⊆ primes N)
    (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e) := by
  induction S using Finset.induction_on generalizing d e with
  | empty =>
    simp at hd he
    subst d e
    simpa [delta,size,mass,Yd] using approx_one ∅
  | @insert p S hn ih =>
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hs
    simp only [powerset_insert,mem_union,mem_image] at hd he
    rcases hd with hd|⟨d,hd,rfl⟩ <;> rcases he with he|⟨e,he,rfl⟩
    · exact (ih hs hd he).mono (subset_insert ..) le_rfl
    · rw [delta_comm,mul_comm (size d)]
      simp only [mul_comm (Yd n d _)]
      exact approx_left hs hp hn he hd (ih hs he hd)
    · exact approx_left hs hp hn hd he (ih hs hd he)
    · exact approx_both hs hp hn hd he (ih hs hd he)


abbrev Weight := Finset ℕ → ℝ

def F (n : ℕ) (S : Finset ℕ) (w : Weight) (x : ℕ) :=
  ∑ d ∈ S.powerset, w d * Yd n d x

def second (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, mass d * (w d)^2
def cost (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, |w d| * size d

theorem approx_F (n : ℕ) (hs : S ⊆ primes N) (w : Weight) :
    Approx S (fun x => F n S w x ^ 2) (second S w) (cost S w ^ 2) := by
  have ht (d : Finset ℕ) (hd : d ∈ S.powerset) (e : Finset ℕ) (he : e ∈ S.powerset) :
      Approx S (fun x => w d*Yd n d x * (w e*Yd n e x))
        (if d=e then mass e * (w e)^2 else 0) (|w d| * size d * (|w e| * size e)) := by
    have ha := (approx_pair n hs hd he).scale (w d*w e)
    have hm : w d*w e*delta d e = if d=e then mass e * (w e)^2 else 0 := by
      unfold delta
      split
      next h => rw [h]; ring
      next => ring
    rw [hm,abs_mul,mul_mul_mul_comm |w d|] at ha
    simp only [mul_mul_mul_comm (w d) (w e)] at ha
    exact ha
  have ha := approx_sum fun d hd => approx_sum (ht d hd)
  simp only [sum_ite_eq] at ha
  have he : (∑ d ∈ S.powerset, if d ∈ S.powerset then mass d * (w d)^2 else 0) =
      second S w := sum_congr rfl fun d hd => if_pos hd
  simp only [F,cost,sq,sum_mul_sum]
  rw [he] at ha
  exact ha


def diffW (p : ℕ) (w : Weight) := fun s : Finset ℕ => w s - w (insert p s)

theorem F_reduce {x : ℕ} (hp : p ∈ S) (hx : x%p ∈ padded n p) (w : Weight) :
    F n S w x = F n (S.erase p) (diffW p w) x := by
  unfold F
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have ha : p ∉ d := fun h => notMem_erase p S (mem_powerset.mp hd h)
  rw [Yd_insert ha,one_Y n x hx,diffW]
  ring

theorem approx_F_internal (n : ℕ) (hp : p ∈ primes N) (w : Weight) :
    Approx (primes N) (fun x => I n p x * F n (primes N) w x ^ 2)
      (g p * second ((primes N).erase p) (diffW p w))
      (4*cost ((primes N).erase p) (diffW p w) ^ 2) := by
  have h := (approx_F n (erase_subset p (primes N)) (diffW p w)).hit hp
    (coprime_set (erase_subset ..) hp (notMem_erase p (primes N))) n
  rw [insert_erase hp] at h
  have he (x : ℕ) : I n p x * F n (primes N) w x ^ 2 =
      I n p x * F n ((primes N).erase p) (diffW p w) x ^ 2 := by
    by_cases hx : x%p ∈ padded n p
    · rw [F_reduce hp hx]
    · simp [I,hx]
  simp only [he]
  exact h

theorem approx_F_external (n : ℕ) (hn : 0 < N) (hp : p ∈ band N) (w : Weight) :
    Approx (insert p (primes N)) (fun x => I n p x * F n (primes N) w x ^ 2)
      (g p * second (primes N) w) (4*cost (primes N) w ^ 2) := by
  have ha := (band_bounds hn hp).1
  exact (approx_F n (Subset.refl (primes N)) w).hit ha
    (coprime_set (primes_mono (Nat.le_self_pow (by decide) N)) ha (mem_sdiff.mp hp).2) n

def first (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, mass d * w d

theorem F_free {x : ℕ} (hx : ∀ p ∈ S, x%p ∉ padded n p) (w : Weight) :
    F n S w x = first S w := by
  refine sum_congr rfl fun d hd => ?_
  have he : Yd n d x = mass d :=
    prod_congr rfl fun p hp => zero_Y n x (hx p (mem_powerset.mp hd hp))
  rw [he,mul_comm]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

theorem log_huge (h : 100000*D ≤ Real.log N) : 3100000 ≤ Real.log N := by
  linarith [D_ge]

theorem N_large (hn : 0 < N) (h : 100000*D ≤ Real.log N) : 3100000 ≤ N := by
  have he : (3100000:ℝ) ≤ N := (log_huge h).trans (log_le_num hn)
  exact_mod_cast he

theorem log_log {z : ℝ} (hz : 0 < z) : Real.log z ≤ z/10000 + 13 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < z/10000 by positivity)
  rw [Real.log_div hz.ne' (by norm_num)] at h
  have hl := Real.log_le_log (show (0:ℝ) < 10000 by norm_num)
    (show (10000:ℝ) ≤ 2^14 by norm_num)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  linarith [Real.log_two_lt_d9]

theorem R_small (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    3 * R N ≤ 0.0005 * Real.log N := by
  have hs : primes 2 = ∅ := by
    ext p
    simp only [mem_primes,notMem_empty,iff_false]
    omega
  have hl : R 2 = 0 := by simp [R,hs]
  have he : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh := R_bound (show 0 < 2 by decide) (by simpa using he)
    (show 2 ≤ N by have := N_large hn hz; omega)
  rw [Nat.cast_ofNat,hl] at hh
  have ht : 2*C/Real.log 2 ≤ 4*C := by
    rw [div_le_iff₀ he]
    nlinarith [C_ge,Real.log_two_gt_d9]
  have hi : -1 ≤ Real.log (Real.log 2) := by
    have ha := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ha
    linarith [Real.log_two_lt_d9]
  have hj := log_log (by linarith [log_huge hz] : 0 < Real.log N)
  unfold D at hz
  linarith only [hi,hj,ht,hh,hz,C_ge]


theorem B_pos (N : ℕ) : 0 < B N := zero_lt_one.trans_le (B_ge N)

theorem B_log (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    Real.log (B N) ≤ 0.0005 * Real.log N := by
  apply le_trans _ (R_small hn hz)
  rw [B_prod,Real.log_prod (fun p h => by linarith [odds_pos h]),R,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hi := Real.log_le_sub_one_of_pos (show 0 < 1 + odds p by linarith [odds_pos hp])
  have he := mul_le_mul_of_nonneg_left (odds_le hp) (g_range hp).1.le
  linarith only [g_mul_odds hp,hi,he]

def error (N : ℕ) := Real.exp (8.02 * Real.log N) * B N ^ 20

theorem error_pos (N : ℕ) : 0 < error N := by
  have := B_pos N
  unfold error
  positivity

theorem error_bound {H : ℕ} (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    100000 * B N * error N ≤ H := by
  apply le_trans _ hh
  have hb := B_pos N
  unfold error
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hb.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  linarith only [B_log hn hz,log_huge hz,
    Real.log_le_sub_one_of_pos (show (0:ℝ) < 100000 by norm_num)]


theorem size_nn (d : Finset ℕ) : 0 ≤ size d := by unfold size; positivity

theorem size_sum (N : ℕ) :
    ∑ d ∈ (primes N).powerset, size d / Real.exp (height d) ≤ B N ^ 10 := by
  let z := fun p : ℕ => 20 / Real.exp (Real.log p)
  have he : ∑ d ∈ (primes N).powerset, size d / Real.exp (height d) =
      ∏ p ∈ primes N, (1+z p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun d _ => ?_
    rw [size,height,Real.exp_sum]
    unfold z
    rw [prod_div_distrib,prod_const]
  rw [he,B_prod,← prod_pow]
  refine prod_le_prod (fun p _ => by unfold z; positivity) fun p hp => ?_
  have ha := one_add_mul_le_pow (show -2 ≤ odds p by linarith [odds_pos hp]) 10
  rw [Nat.cast_ofNat] at ha
  apply le_trans _ ha
  have hm : g p ≤ odds p := by
    linarith only [g_mul_odds hp,mul_pos (g_range hp).1 (odds_pos hp)]
  unfold z
  rw [Real.exp_log (by exact_mod_cast (mem_primes.mp hp).1.pos)]
  unfold g at hm
  simp only [div_eq_mul_inv] at hm ⊢
  linarith

theorem cost_nn (S : Finset ℕ) (w : Weight) : 0 ≤ cost S w :=
  sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (size_nn d)

theorem cost_bound {w : Weight} {u W : ℝ} (hs : S ⊆ primes N)
    (hw : 0 ≤ W) (hb : ∀ d ∈ S.powerset, |w d| ≤ W)
    (hc : ∀ d ∈ S.powerset, u < height d → w d = 0) :
    cost S w ≤ W * Real.exp u * B N ^ 10 := by
  have ha : ∑ d ∈ S.powerset, size d / Real.exp (height d) ≤ B N ^ 10 := by
    apply le_trans _ (size_sum N)
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs)
      fun d _ _ => div_nonneg (size_nn d) (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rcases le_or_gt (height d) u with h|h
  · rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
    have hi := mul_le_mul (hb d hd) (Real.exp_le_exp.mpr h) (Real.exp_pos _).le hw
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi (size_nn d)
  · rw [hc d hd h,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (div_nonneg (size_nn d) (Real.exp_pos _).le)


theorem cost_square {w : Weight} {u W : ℝ} (hs : S ⊆ primes N)
    (hw : 0 ≤ W) (hb : ∀ d ∈ S.powerset, |w d| ≤ W)
    (hc : ∀ d ∈ S.powerset, u < height d → w d = 0) :
    cost S w ^ 2 ≤ W^2 * Real.exp (2*u) * B N ^ 20 := by
  apply le_trans (pow_le_pow_left₀ (cost_nn ..) (cost_bound hs hw hb hc) 2)
  rw [two_mul,Real.exp_add]
  exact le_of_eq (by ring)

theorem first_square (N : ℕ) (w : Weight) :
    first (primes N) w ^ 2 ≤ B N * second (primes N) w := by
  let P := (primes N).powerset
  let t (s : Finset ℕ) := Real.sqrt (mass s)
  have he (s : Finset ℕ) (hs : s ∈ P) : t s ^ 2 = mass s :=
    Real.sq_sqrt (mpos hs).le
  have h := sum_mul_sq_le_sq_mul_sq P t (fun s => t s*w s)
  have h₁ : ∑ s ∈ P, t s * (t s * w s) = first (primes N) w := by
    refine sum_congr rfl fun s hs => ?_
    rw [← mul_assoc,← sq,he s hs]
  have h₂ : ∑ s ∈ P, (t s*w s)^2 = second (primes N) w := by
    refine sum_congr rfl fun s hs => ?_
    rw [mul_pow,he s hs]
  rw [h₁,h₂,sum_congr rfl he] at h
  exact h

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

def U (N : ℕ) : ℝ := 3.5*Real.log N
def W (N : ℕ) : Weight := ramp (U N)
def K (N : ℕ) := U N^2 * Real.exp (2*U N) * B N ^ 20

theorem U_nn (hn : 0 < N) : 0 ≤ U N :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))

theorem K_nn (N : ℕ) : 0 ≤ K N := by unfold K; positivity

theorem W_nonneg (N : ℕ) (s : Finset ℕ) : 0 ≤ W N s := le_max_right ..

theorem W_le (hn : 0 < N) (hd : d ∈ (primes N).powerset) : W N d ≤ U N :=
  max_le (sub_le_self _ (hpos hd)) (U_nn hn)

theorem W_zero (hd : U N < height d) : W N d = 0 := max_eq_right (by linarith)

theorem W_cost (hn : 0 < N) : cost (primes N) (W N)^2 ≤ K N :=
  cost_square (Subset.refl (primes N)) (U_nn hn)
    (fun _ hd => by rw [abs_of_nonneg (W_nonneg ..)]; exact W_le hn hd) (fun _ _ => W_zero)

theorem diffW_le (hp : p ∈ primes N) (hd : d ∈ ((primes N).erase p).powerset) :
    0 ≤ diffW p (W N) d ∧ diffW p (W N) d ≤ Real.log p := by
  have ha : p ∉ d := fun h => notMem_erase p _ (mem_powerset.mp hd h)
  have hb : height (insert p d) = Real.log p + height d := sum_insert ha
  have ht := log_nn hp
  unfold diffW W ramp
  rw [hb]
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (U N - (Real.log p + height d)) 0])
      (add_nonneg ht (le_max_right ..))

theorem diffW_cost (hn : 0 < N) (hp : p ∈ primes N) :
    cost ((primes N).erase p) (diffW p (W N)) ^ 2 ≤ K N := by
  apply cost_square (erase_subset ..) (U_nn hn)
  · intro d hd
    rw [abs_of_nonneg (diffW_le hp hd).1,diffW]
    exact le_trans (sub_le_self _ (W_nonneg ..))
      (W_le hn (powerset_mono.mpr (erase_subset ..) hd))
  · intro d hd hh
    exact le_antisymm (by rw [diffW,W_zero hh]; exact sub_nonpos.mpr (W_nonneg ..))
      (diffW_le hp hd).1


theorem diffW_second (hp : p ∈ primes N) :
    second ((primes N).erase p) (diffW p (W N)) ≤ B N * (Real.log p)^2 := by
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ∑ d ∈ ((primes N).erase p).powerset, mass d ≤ B N from
      sum_le_sum_of_subset_of_nonneg hsub fun _ h _ => (mpos h).le) (sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (diffW_le hp hd).1 (diffW_le hp hd).2 2) (mpos (hsub hd)).le

theorem primes_card (N : ℕ) : (primes N).card ≤ N := by
  apply le_trans (card_le_card (show primes N ⊆ Icc 1 N from filter_subset ..))
  rw [Nat.card_Icc]; omega

theorem K_total (hn : 0 < N) :
    (1+4*((primes N).card:ℝ))*K N ≤ 62*(Real.log N)^2*error N := by
  have ht : 1+4*((primes N).card:ℝ) ≤ 5*N := by
    have : ((primes N).card:ℝ) ≤ N := by exact_mod_cast primes_card N
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  apply le_trans (mul_le_mul_of_nonneg_right ht (K_nn N))
  have he : (N:ℝ) * Real.exp (2*U N) ≤ Real.exp (8.02*Real.log N) := by
    conv_lhs => lhs; rw [← Real.exp_log (by exact_mod_cast hn : (0:ℝ)<N)]
    rw [← Real.exp_add,Real.exp_le_exp,U]
    linarith [Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)]
  have hm := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (Real.log N)^2 * B N ^ 20 by positivity)
  have hi : 0 ≤ Real.exp (8.02*Real.log N) * ((Real.log N)^2 * B N ^ 20) := by positivity
  unfold K U error
  unfold U at hm
  linarith only [hm,hi]


theorem first_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    2.49 * B N * Real.log N ≤ first (primes N) (W N) := by
  apply le_trans _ (A_lower hn (U N))
  rw [mul_comm (2.49 : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (B_pos N).le
  unfold U
  linarith [log_huge hz]

theorem second_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    6 * (B N)^2 * (Real.log N)^2 ≤ (first (primes N) (W N))^2 := by
  have hp := B_pos N
  have ht := log_huge hz
  have h := pow_le_pow_left₀ (by
    have : 0 < Real.log N := by linarith
    positivity)
    (first_lower hn hz) 2
  linarith only [h,show 0 ≤ (B N)^2 * (Real.log N)^2 by positivity]

def short (u : ℝ) : Weight := fun s => cut u (height s)

theorem first_short (N : ℕ) (u : ℝ) : first (primes N) (short u) = G N u := (G_eq N u).symm

theorem second_short (N : ℕ) (u : ℝ) : second (primes N) (short u) = G N u := by
  rw [G_eq]
  refine sum_congr rfl fun d _ => ?_
  unfold short cut
  split <;> norm_num

theorem cost_short (hn : 0 < N) (hp : p ∈ band N) :
    4*cost (primes N) (short (level N p))^2 ≤ 2*error N*g p := by
  have h := cost_square (w:=short (level N p)) (u:=level N p) (W:=1)
    (Subset.refl (primes N)) zero_le_one
    (by intro d _; unfold short cut; split <;> norm_num)
    (by intro d _ h; exact if_neg h.not_ge)
  have ht : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp (band_bounds hn hp).1).1.pos
  have he : 2*level N p = 8.02*Real.log N - Real.log p := by unfold level fee; ring
  rw [he,Real.exp_sub,Real.exp_log ht] at h
  norm_num at h
  unfold error g
  apply le_trans (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num))
  exact le_of_eq (by ring)

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def point (n i : ℕ) := phase n + 2*i
def live (n N H : ℕ) := survivors (padded n) (primes N) (phase n) 2 H

theorem live_spec {i : ℕ} :
    i ∈ live n N H ↔ i < H ∧ ∀ p ∈ primes N, point n i%p ∉ padded n p := by
  simp only [live,survivors,mem_filter,mem_range,point]

theorem prime_odd (hp : p ∈ primes N) : p.Coprime 2 :=
  (Nat.coprime_primes (mem_primes.mp hp).1 Nat.prime_two).mpr
    (by have := (mem_primes.mp hp).2.1; omega)

theorem I_nn (n p x : ℕ) : 0 ≤ I n p x := by unfold I; split <;> norm_num

theorem point_lower (n N x : ℕ) (w : Weight) :
    F n (primes N) w x^2 ≤
    (if ∀ p ∈ primes N, x%p ∉ padded n p then first (primes N) w^2 else 0) +
      ∑ p ∈ primes N, I n p x * F n (primes N) w x^2 := by
  have hn (p : ℕ) (_ : p ∈ primes N) := mul_nonneg (I_nn n p x) (sq_nonneg (F n (primes N) w x))
  split
  next h =>
    apply le_add_of_le_of_nonneg _ (sum_nonneg hn)
    exact le_of_eq (by rw [F_free h])
  next h =>
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    rw [zero_add]
    apply le_trans _ (single_le_sum hn hp)
    rw [I,if_pos he,one_mul]

theorem sample_lower (n N H : ℕ) (w : Weight) :
    (∑ i ∈ range H, F n (primes N) w (point n i)^2) ≤
    (live n N H).card * first (primes N) w^2 +
    ∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i) * F n (primes N) w (point n i)^2 := by
  have h := sum_le_sum (s:=range H) fun i _ => point_lower n N (point n i) w
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm (s:=range H)] at h
  exact h


theorem internal_point (n H : ℕ) (hn : 0 < N) (hp : p ∈ primes N) :
    (∑ i ∈ range H, I n p (point n i) * F n (primes N) (W N) (point n i)^2) ≤
      (H:ℝ)*B N*(g p*(Real.log p)^2) + 4*K N := by
  have h := (abs_le.mp ((approx_F_internal n hp (W N)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).2
  have hm := mul_le_mul_of_nonneg_left (diffW_second hp)
    (show 0 ≤ (H:ℝ)*g p from mul_nonneg (by positivity) (g_range hp).1.le)
  unfold point
  linarith only [h,hm,diffW_cost hn hp]

theorem internal_total (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    (∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i) * F n (primes N) (W N) (point n i)^2) ≤
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (primes N).card*(4*K N) := by
  apply le_trans (sum_le_sum fun p hp => internal_point n H hn hp)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Q_square hn hz)
    (mul_nonneg (by positivity) (B_pos N).le)) le_rfl


theorem live_raw (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    (H:ℝ)*second (primes N) (W N) ≤
      (live n N H).card * first (primes N) (W N)^2 +
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + 62*(Real.log N)^2*error N := by
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (W N)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  change -(cost (primes N) (W N)^2) ≤
    (∑ i ∈ range H, F n (primes N) (W N) (point n i)^2) - _ at h
  linarith only [h,sample_lower n N H (W N),internal_total n H hn hz,W_cost hn,K_total hn]

theorem live_lower (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    0.91 * H ≤ (live n N H).card * B N := by
  have hp := B_pos N
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have hf : 0 < first (primes N) (W N) :=
    lt_of_lt_of_le (by positivity) (first_lower hn hz)
  have he : 100000*B N * error N ≤ H*(B N)^2 :=
    (error_bound hn hz hh).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (B_ge _)))
  have ha := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hb := mul_le_mul_of_nonneg_left (live_raw n H hn hz) hp.le
  have hc := mul_le_mul_of_nonneg_left (first_square N (W N)) (Nat.cast_nonneg (α:=ℝ) H)
  have hd := mul_le_mul_of_nonneg_left (second_lower hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  apply le_of_mul_le_mul_right _ (pow_pos hf 2)
  linarith only [ha,hb,hc,hd,show 0 ≤ (H:ℝ)*B N^2*(Real.log N)^2 by positivity]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def loss (n N H p : ℕ) := ∑ i ∈ live n N H, I n p (point n i)

theorem loss_square (n N H p : ℕ) (u : ℝ) :
    loss n N H p * G N u^2 ≤
    ∑ i ∈ range H, I n p (point n i) * F n (primes N) (short u) (point n i)^2 := by
  rw [loss,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show live n N H ⊆ range H from filter_subset ..)
    (fun i _ _ => mul_nonneg (I_nn ..) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  rw [F_free (live_spec.mp hi).2,first_short]

theorem loss_bound (n H : ℕ) (hn : 0 < N) (hp : p ∈ band N) :
    loss n N H p * G N (level N p)^2 ≤
       (H:ℝ)*(g p*G N (level N p)) + 2*error N*g p := by
  have hc : ∀ q ∈ insert p (primes N), q.Coprime 2 := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact prime_odd (band_bounds hn hp).1
    · exact prime_odd hq
  have h := (abs_le.mp ((approx_F_external n hn hp (short (level N p))).2 (phase n) 2 H hc)).2
  rw [second_short] at h
  apply le_trans (loss_square ..)
  unfold point
  linarith only [h,cost_short hn hp]


theorem loss_fee (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) (hp : p ∈ band N) :
    fee N p * loss n N H p * B N ≤
      (1.26*H)*(g p * max (4*Real.log N) (fee N p)) + (0.00014*Real.log N*H)*g p := by
  have hpt := (g_range (band_bounds hn hp).1).1
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  obtain ⟨hf,hu,hl⟩ := fee_bounds hn hp
  have hg : 1 ≤ G N (level N p) := G_ge (by linarith) N
  have hgp := zero_lt_one.trans_le hg
  have he := mul_le_mul hu (error_bound hn hz hh)
    (mul_nonneg (mul_nonneg (by norm_num) (B_pos _).le) (error_pos _).le) (by positivity)
  have hk := mul_le_mul_of_nonneg_right he hpt.le
  have hi := le_mul_of_one_le_right
    (show 0 ≤ 0.00014*Real.log N*(H:ℝ)*g p by positivity) (one_le_pow₀ hg (n:=2))
  have hm := mul_le_mul_of_nonneg_right (fee_B hn hz hp)
    (show 0 ≤ (H:ℝ)*g p*G N (level N p) by positivity)
  have hs := mul_le_mul_of_nonneg_left (loss_bound n H hn hp) (mul_nonneg hf (B_pos N).le)
  apply le_of_mul_le_mul_right _ (pow_pos hgp 2)
  linarith only [hk,hi,hs,hm]


def debt (n N i : ℕ) := ∑ p ∈ band N, fee N p * I n p (point n i)

def good (n N H : ℕ) := {i ∈ live n N H | debt n N i < 15.5 * Real.log N}

theorem debt_nn (n i : ℕ) (hn : 0 < N) : 0 ≤ debt n N i :=
  sum_nonneg fun p hp => mul_nonneg (fee_bounds hn hp).1 (I_nn ..)

theorem total_debt (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    (∑ i ∈ live n N H, debt n N i)*B N ≤ 13.71*Real.log N*H := by
  have h := sum_le_sum fun p hp => loss_fee n hn hz hh hp
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  unfold debt
  rw [sum_comm,sum_mul]
  simp_rw [← mul_sum]
  apply le_trans h
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have he := mul_le_mul_of_nonneg_left (band_main hn hz) (show 0 ≤ 1.26*(H:ℝ) by positivity)
  have hf := mul_le_mul_of_nonneg_left (R_eight hn hz)
    (show 0 ≤ 0.00014*Real.log N*(H:ℝ) by positivity)
  linarith only [he,hf,show 0 ≤ Real.log N*(H:ℝ) by positivity]

theorem good_raw (n H : ℕ) (hn : 0 < N) :
    (live n N H).card * (15.5*Real.log N) ≤
      (good n N H).card * (15.5*Real.log N) + ∑ i ∈ live n N H, debt n N i := by
  have he (i : ℕ) (_ : i ∈ live n N H) :
      15.5*Real.log N ≤
      (if debt n N i < 15.5*Real.log N then 15.5*Real.log N else 0) + debt n N i := by
    split <;> linarith [debt_nn n i hn]
  have h := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h

theorem good_lower (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    0.025 * H ≤ (good n N H).card * B N := by
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have h₁ := mul_le_mul_of_nonneg_right (good_raw n H hn) (B_pos N).le
  have h₂ := mul_le_mul_of_nonneg_right (live_lower n hn hz hh) ht.le
  apply le_of_mul_le_mul_right _ ht
  linarith only [h₁,h₂,total_debt n hn hz hh,show 0 ≤ Real.log N*(H:ℝ) by positivity]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def reds (b : ℕ) := {p ∈ b.primeFactors | p%4 = 3}

theorem reds_even (hb : Squarefree b) (hr : b%8 = 1) : (reds b).card%2=0 := by
  have h : (b : ZMod 4) = (-1)^(reds b).card := by
    calc
      _ = ∏ p ∈ b.primeFactors, (p : ZMod 4) := by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hb]
      _ = ∏ _ ∈ reds b, (-1:ZMod 4) := by
        rw [reds,prod_filter]
        refine prod_congr rfl fun p hp => ?_
        have ho : p%2 = 1 := odd_dvd (by omega : b%2=1) (Nat.mem_primeFactors.mp hp).2.1
        rw [← ZMod.natCast_mod p 4]
        split
        next h => rw [h]; decide
        next h => rw [show p%4=1 by omega]; decide
      _ = _ := prod_const ..
  rw [← ZMod.natCast_mod b 4,show b%4=1 by omega] at h
  rcases Nat.even_or_odd (reds b).card with he|he
  · exact Nat.even_iff.mp he
  · rw [he.neg_one_pow] at h
    exact False.elim ((by decide : ((1:ℕ) : ZMod 4) ≠ -1) h)

theorem reds_log (hb : 0 < b) : height (reds b) ≤ Real.log b := by
  have hp (p : ℕ) (hp : p ∈ reds b) : 0 < p :=
    (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
  have he : (∏ p ∈ reds b, p) ≤ b :=
    Nat.le_of_dvd hb (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p)
      (show reds b ⊆ b.primeFactors from filter_subset ..)) (Nat.prod_primeFactors_dvd b))
  have ht := Real.log_le_log
    (by exact_mod_cast prod_pos hp : (0:ℝ) < ↑(∏ p ∈ reds b, p)) (by exact_mod_cast he : _ ≤ (b:ℝ))
  rwa [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne')] at ht


theorem red_hit (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H) (hb : b ∣ residual n i)
    (hp : p ∈ reds b) :
    N < p ∧ I n p (point n i) = 1 := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hp
  obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ha
  have he : point n i % p ∈ blocked n p :=
    (residue_divides ht (phase_spec hn (live_spec.mp hi).1).1).mpr (hd.trans hb)
  have hh := (pad_spec n (mem_primes.mpr ⟨ht,hr,le_rfl⟩)).1 he
  refine ⟨lt_of_not_ge fun h => (live_spec.mp hi).2 p (mem_primes.mpr ⟨ht,hr,h⟩) hh,?_⟩
  exact if_pos hh

theorem reds_debt (hN : 0 < N) (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H)
    (hb : b ∣ residual n i) :
    (reds b).card * (8*Real.log N) - height (reds b) ≤ debt n N i := by
  let v := fun p => if p ∈ band N then fee N p * I n p (point n i) else 0
  have h (p : ℕ) (hp : p ∈ reds b) : fee N p ≤ v p := by
    obtain ⟨ha,hm⟩ := mem_filter.mp hp
    have ht := (Nat.mem_primeFactors.mp ha).1
    obtain ⟨hl,he⟩ := red_hit hn hi hb hp
    unfold v
    split
    next => rw [he,mul_one]
    next hu =>
      have h₁ : N^8 < p := by
        apply lt_of_not_ge
        exact fun hx => hu (mem_sdiff.mpr ⟨mem_primes.mpr ⟨ht,hm,hx⟩,fun hg =>
          hl.not_ge (mem_primes.mp hg).2.2⟩)
      have h₂ := Real.log_le_log (by exact_mod_cast pow_pos hN 8 : (0:ℝ) < ↑(N^8:ℕ))
        (by exact_mod_cast h₁.le : ((N^8:ℕ):ℝ) ≤ ↑p)
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₂
      exact sub_nonpos.mpr h₂
  have hh := sum_le_sum h
  unfold fee at hh
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  unfold v
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
    fun _ hp _ => mul_nonneg (fee_bounds hN hp).1 (I_nn ..)


theorem reds_small (hN : 0 < N) (hz : 0 < Real.log N)
    (hn : (2*H)^4 ≤ n) (ht : Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log N)
    (hi : i ∈ good n N H) (hb : b ∣ residual n i) :
    (reds b).card < 6 := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have hr : 0 < residual n i := by unfold Sift.residual; omega
  have hh := Nat.pos_of_dvd_of_pos hb hr
  have hl : (b:ℝ) ≤ 8*(n:ℝ)+1 := by
    have hm := Nat.le_of_dvd hr hb
    unfold Sift.residual at hm
    exact_mod_cast (by omega : b ≤ 8*n+1)
  have he := (reds_log hh).trans (Real.log_le_log (by exact_mod_cast hh) hl)
  by_contra! ha
  have hv := mul_le_mul_of_nonneg_right
    (by exact_mod_cast ha : (6:ℝ) ≤ (reds b).card) hz.le
  linarith only [hv,he,ht,hg,reds_debt hN hn hi hb]

theorem reds_nonempty (hn : (2*H)^4 ≤ n) (hi : i < H)
    (he : k^2*b = residual n i) (hb : Squarefree b)
    (hf : ¬ ∃ y, P n (point n i) y) : (reds b).Nonempty := by
  obtain ⟨hx,h₀⟩ := phase_spec hn hi
  have ht := (squarefree_residue he).2
  have hh : ¬ Allowed b 5 := by
    intro h
    exact hf (classify.mpr ⟨hx,⟨k,b,he,hb,(no_seven_factor ht).mpr (.inr h)⟩,
      fun t hu => (h₀ t hu).elim⟩)
  obtain ⟨p,⟨hp,h₁,h₂⟩,hd,_⟩ := (small_reject ht (.inr rfl)).mp hh
  have ho := odd_dvd (by omega : b%2=1) hd
  exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne_zero⟩,by omega⟩⟩

theorem reds_cases (hN : 0 < N) (hz : 0 < Real.log N)
    (hn : (2*H)^4 ≤ n) (ht : Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log N)
    (hi : i ∈ good n N H) (he : k^2*b = residual n i) (hb : Squarefree b)
    (hf : ¬ ∃ y, P n (point n i) y) :
    ((reds b).card = 2 ∨ (reds b).card = 4) ∧ ∀ p ∈ reds b, N < p := by
  have hd : b ∣ residual n i := by rw [← he]; exact dvd_mul_left ..
  have hl := (mem_filter.mp hi).1
  have hp := card_pos.mpr (reds_nonempty hn (live_spec.mp hl).1 he hb hf)
  have hu := reds_small hN hz hn ht hi hd
  have ha := reds_even hb (squarefree_residue he).2
  exact ⟨by omega,fun _ h => (red_hit hn hl hd h).1⟩

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

variable {r : ℕ}

def radius (r : ℕ) := (2*r^81)^4

theorem radius_le (r : ℕ) : r ≤ radius r :=
  (Nat.le_self_pow (by decide : 81 ≠ 0) r).trans
    ((by omega : r^81 ≤ 2*r^81).trans (Nat.le_self_pow (by decide) _))

theorem exponent (hr : 0 < r) :
    Real.exp (8.1*Real.log ↑(r^10:ℕ)) = ↑(r^81:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    show (8.1:ℝ)*(10*Real.log r) = ((81:ℕ):ℝ)*Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]

theorem aux_log {j : ℕ} (hr : 0 < r) (hu : 8*n+1 ≤ 128*(2*r)^j) :
    Real.log (8*(n:ℝ)+1) ≤ Real.log 128+j*(Real.log 2+Real.log r) := by
  have hp : (0:ℝ)<8*(n:ℝ)+1 := by positivity
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hh
  have h := Real.log_le_log hp hh
  rwa [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)] at h

theorem radius_log (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ))
    (hn : n < radius (r+1)) :
    Real.log (8*(n:ℝ)+1) ≤ 32.5 * Real.log (r^10:ℕ) := by
  have hu : 8*n+1 ≤ 128*(2*r)^324 := by
    have he : radius (r+1) ≤ 16 * (2*r)^324 := by
      apply le_trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 81)) 4)
      rw [mul_pow,← pow_mul]
      norm_num
    exact (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ (hn.trans_le he)
  have h := aux_log hr hu
  rw [Nat.cast_ofNat] at h
  have hl := log_huge hz
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl ⊢
  linarith only [h,hl,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<128)]


theorem good_many (n : ℕ) (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ)) :
    2*r^80 ≤ (good n (r^10) (r^81)).card := by
  have hb := B_pos (r^10)
  have hn := pow_pos hr 10
  have hm : 80*B (r^10) ≤ r := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num) hb.ne']
    have hh := B_log hn hz
    have ht := log_huge hz
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh ht
    linarith only [hh,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<80)]
  have hg := good_lower n hn hz (exponent hr).le
  have hx : 2*(r:ℝ)^80 ≤ (good n (r^10) (r^81)).card := by
    apply le_of_mul_le_mul_right _ hb
    apply le_trans _ hg
    rw [Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ (r:ℝ)^80 by positivity)]
  exact_mod_cast hx

theorem misses_subset (s : Finset ℕ) (hf : ¬GoalAt n) :
    ∃ t : Finset ℕ, t ⊆ s ∧ s.card ≤ t.card + 1 ∧ ∀ i ∈ t, ¬∃ y, P n (point n i) y := by
  classical
  let t := {i ∈ s | ¬∃ y, P n (point n i) y}
  refine ⟨t,filter_subset ..,?_,fun i hi => (mem_filter.mp hi).2⟩
  by_contra! he
  have hl := le_card_sdiff t s
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (s \ t).card by omega)
  have h (a : ℕ) (ha : a ∈ s \ t) : ∃ y, P n (point n a) y := by
    by_contra ha'
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,ha'⟩)
  obtain ⟨u,hu⟩ := h i hi
  obtain ⟨v,hv⟩ := h j hj
  exact hf (ofTwo hu hv (.inl (by unfold point; omega)))


theorem failure_sieve (hr : 0 < r) (hz : 100000*D ≤ Real.log (r^10:ℕ))
    (hn : radius r ≤ n) (hu : n < radius (r+1)) (hf : ¬GoalAt n) :
    ∃ t : Finset ℕ, r^80 ≤ t.card ∧ ∀ i ∈ t, i < r^81 ∧
      (¬∃ y, P n (point n i) y) ∧
      (∀ p ∈ reds (residual n i), r^10 < p) ∧
      (reds (residual n i)).card < 6 ∧
      (∀ k b : ℕ, k^2*b = residual n i → Squarefree b →
        ((reds b).card = 2 ∨ (reds b).card = 4) ∧ ∀ p ∈ reds b, r^10 < p) := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (good n (r^10) (r^81)) hf
  refine ⟨t,?_,?_⟩
  · have := good_many n hr hz
    have := pow_pos hr 80
    omega
  intro i hi
  have hl := (mem_filter.mp (hs hi)).1
  have hn' : (2*(r^81))^4 ≤ n := hn
  have hm := radius_log hr hz hu
  have hp : 0 < Real.log (r^10:ℕ) := by linarith [log_huge hz]
  exact ⟨(live_spec.mp hl).1,ht i hi,fun p h => (red_hit hn' hl (dvd_refl _) h).1,
    reds_small (pow_pos hr 10) hp hn' hm (hs hi) (dvd_refl _),
    fun k b he hb => reds_cases (pow_pos hr 10) hp hn' hm (hs hi) he hb (ht i hi)⟩


theorem failure_scale (hn : radius ⌈Real.exp (100000*D)⌉₊ ≤ n) :
    ∃ r : ℕ, 0 < r ∧ 100000*D ≤ Real.log (r^10:ℕ) ∧ radius r ≤ n ∧ n < radius (r+1) := by
  obtain ⟨r,hr,h,h'⟩ := greedy_step radius radius_le hn
  have hp : Real.exp (100000*D) ≤ r :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have ht : 0 < (r:ℝ) := (Real.exp_pos _).trans_le hp
  refine ⟨r,by exact_mod_cast ht,?_,h,h'⟩
  apply le_trans _ (Real.log_le_log (Real.exp_pos _) (hp.trans
    (by exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) r)))
  rw [Real.log_exp]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem Q_odds (N : ℕ) :
    ∑ p ∈ primes N, odds p * Real.log p ≤ Real.log N + C := by
  by_cases h : N=0
  · have he : primes N = ∅ := by
      ext p
      simp only [mem_primes,notMem_empty,iff_false]
      exact fun ht => (Nat.not_lt_of_ge ht.2.2) (h.symm ▸ ht.1.pos)
    rw [he,sum_empty,h,Nat.cast_zero,Real.log_zero]
    linarith [C_ge]
  · apply le_trans (odds_sum (Nat.pos_of_ne_zero h))
    unfold C
    linarith

theorem integrated_prefix (N : ℕ) (v : ℝ) :
    ∑ p ∈ primes N, odds p * Real.log p * max (v-Real.log p) 0 ≤ v^2/2+C*v+C^2/2 := by
  let w := fun p : ℕ => odds p * Real.log p
  let Y := min N ⌊Real.exp v⌋₊
  have he : ∑ p ∈ primes N, odds p * Real.log p * max (v-Real.log p) 0 =
      ∑ p ∈ primes Y, w p * (v-Real.log p) := by
    change _ = ∑ p ∈ primes (min N ⌊Real.exp v⌋₊), w p * (v-Real.log p)
    rw [← logPrimes_eq,logPrimes,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    next h => rw [max_eq_left (by linarith)]
    next h => rw [max_eq_right (by linarith),mul_zero]
  rw [he]
  have h : ∑ p ∈ primes Y, w p * (v-Real.log p) ≤
      (∑ p ∈ primes Y, w p)*(v+C) - ∑ p ∈ primes Y, w p * (∑ q ∈ primes p, w q) := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (by unfold w; linarith [Q_odds p]) (mul_nonneg (odds_pos hp).le (log_nn hp))
  linarith only [h,prefix_sum (w:=w) Y,sq_nonneg ((∑ p ∈ primes Y,w p)-(v+C)),
    sum_nonneg (s:=primes Y) (fun p _ => sq_nonneg (w p))]


theorem ramp_shift (u : ℝ) (d : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    max (u-(height d+t)) 0 = max (ramp u d-t) 0 := by
  unfold ramp
  rcases le_total (height d) u with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),sub_add_eq_sub_sub]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (by linarith),
      max_eq_right (by linarith)]

theorem ramp_moment (N : ℕ) (u : ℝ) :
    (u-C)*A N u ≤ 1.5*second (primes N) (ramp u) + C^2/2*B N := by
  let f := fun t => max (u-t) 0
  let w := fun p : ℕ => odds p * Real.log p
  have h : ∑ d ∈ (primes N).powerset, mass d * (height d * f (height d)) ≤
      ∑ p ∈ primes N, w p * ∑ d ∈ (primes N).powerset, mass d * f (height d+Real.log p) := by
    rw [primesum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (odds_pos hp).le (log_nn hp))
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..))
      fun d hd _ => mul_nonneg (mpos hd).le (le_max_right ..)
  have he : ∑ d ∈ (primes N).powerset, mass d * (height d * f (height d)) =
      u*A N u - second (primes N) (ramp u) := by
    rw [A,mul_sum,second,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold f ramp
    rcases le_total (height d) u with hu|hu
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  rw [he] at h
  simp only [mul_sum] at h
  rw [sum_comm] at h
  have hi : u*A N u - second (primes N) (ramp u) ≤
      second (primes N) (ramp u)/2 + C*A N u + C^2/2*B N := by
    apply h.trans
    rw [second,sum_div,A,mul_sum,B,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have ht := mul_le_mul_of_nonneg_left (integrated_prefix N (ramp u d)) (mpos hd).le
    rw [mul_sum] at ht
    refine le_trans ?_ (ht.trans (le_of_eq (by ring)))
    refine sum_le_sum fun p hp => ?_
    unfold f w
    rw [ramp_shift u d (log_nn hp)]
    exact le_of_eq (by ring)
  linarith only [hi]


theorem A_base (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0.249*B N*Real.log N ≤ A N (Real.log N) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h := A_quad hn hp (by linarith [D_ge] : D < Real.log N) (by linarith [D_ge])
  have hi : (0.999*Real.log N)^2 ≤ (Real.log N-D)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [D_ge]) 2
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul_of_nonneg_left hi (B_pos N).le,
    mul_nonneg (B_pos N).le (sq_nonneg (Real.log N))]

theorem A_pos (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0 < A N (Real.log N) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hb := B_pos N
  exact lt_of_lt_of_le (by positivity) (A_base hn hz)

theorem ramp_lower (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    0.666*Real.log N*A N (Real.log N) ≤ second (primes N) (ramp (Real.log N)) := by
  have ha := A_pos hn hz
  have hb := B_pos N
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h₁ : C ≤ 0.00001 * Real.log N := by unfold D at hz; linarith
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [C_ge]) h₁ 2) hb.le
  have h₃ := mul_le_mul_of_nonneg_right (A_base hn hz) hp.le
  have h₄ := mul_le_mul_of_nonneg_right h₁ ha.le
  linarith only [h₂,h₃,h₄,mul_pos hp ha,ramp_moment N (Real.log N)]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def penalty (N : ℕ) (v : ℝ) :=
  ∑ p ∈ primes N, g p * min v (Real.log p)^2

theorem penalty_small {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ Real.log N / 10)
    (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    penalty N v ≤ 0.67 * Real.log N * v - 0.08*v^2 := by
  let t := Real.log N / 3
  have he (p : ℕ) (hp : p ∈ primes N) :
      g p * min v (Real.log p)^2 ≤
      (if Real.log p ≤ t then g p * Real.log p * v else 0) +
        g p * Real.log p * (0.3*v) := by
    have ha := (g_range hp).1
    have hl := log_nn hp
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul (min_le_right ..) (min_le_left ..) (le_min hv hl) hl) ha.le
    next h =>
      rw [zero_add,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha.le
      unfold t at h
      rw [min_eq_left (by linarith)]
      linarith only [mul_le_mul_of_nonneg_right
        (by linarith : v ≤ 0.3*Real.log p) hv]
  have ht := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,← sum_mul,← sum_mul] at ht
  let Y := min N ⌊Real.exp t⌋₊
  have hi : Q Y ≤ t+C := by
    obtain ⟨hh,hl,_⟩ := floor_log hn (show 0 ≤ t by unfold t; linarith)
    exact (Q_bounds hh).2.trans (add_le_add hl le_rfl)
  rw [show (primes N).filter (fun p : ℕ => Real.log p ≤ t) = primes Y from logPrimes_eq ..] at ht
  apply le_trans ht
  change Q Y*v+Q N*(0.3*v) ≤ _
  have hh : C ≤ Real.log N/100000 := by unfold D at hz; linarith
  have hj := mul_le_mul_of_nonneg_right hi hv
  unfold t at hj
  linarith only [hj,mul_le_mul_of_nonneg_right (Q_bounds hn).2 hv,
    mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right hh hv,
    mul_nonneg (show 0 ≤ Real.log N by linarith) hv]


theorem log_three_half : Real.log (3/2) ≤ 0.41 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < (3/2)^17)
    (by norm_num : (3/2:ℝ)^17 ≤ 2^10)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at he
  linarith [Real.log_two_lt_d9]

theorem log_tangent {v z : ℝ} (hv : 0 < v) (hz : 0 < z) :
    (Real.log z-Real.log v)*v ≤ 2*z/3 - 0.59*v := by
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < z / ((3/2)*v))
  rw [Real.log_div hz.ne' (by positivity),Real.log_mul (by norm_num) hv.ne'] at he
  have ht : Real.log z - Real.log v + 0.59 ≤ z/((3/2)*v) := by
    linarith only [he,log_three_half]
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem R_tangent {Y : ℕ} {v : ℝ} (hy : 0 < Y) (hY : Y ≤ N)
    (hh : 100000*D ≤ Real.log Y) (hv : 0 < v) (hl : v ≤ Real.log Y + 1) :
    (R N - R Y)*v ≤ 2*Real.log N/3 - 0.589*v := by
  have hp : 0 < Real.log Y := by linarith [D_ge]
  have ht : 0 < Real.log N := hp.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hY))
  have he := Real.log_le_sub_one_of_pos (div_pos hv hp)
  rw [Real.log_div hv.ne' hp.ne'] at he
  have ha : v / Real.log Y ≤ 1.0001 := by
    rw [div_le_iff₀ hp]
    linarith [D_ge]
  have hb : 2*C / Real.log Y ≤ 0.0001 := by
    rw [div_le_iff₀ hp]
    unfold D at hh
    linarith [C_ge]
  have hc : R N - R Y ≤ Real.log (Real.log N)-Real.log v+0.001 := by
    linarith only [he,ha,hb,R_bound hy hp hY]
  linarith only [mul_le_mul_of_nonneg_right hc hv.le,log_tangent hv ht]


theorem penalty_split {Y : ℕ} {v : ℝ} (hv : 0 ≤ v) (hy : Y ≤ N) :
    penalty N v ≤ ∑ p ∈ primes Y, g p*(Real.log p)^2 + (R N-R Y)*v^2 := by
  rw [R,R,← sum_sdiff_eq_sub (primes_mono hy),sum_mul,penalty,
    ← sum_sdiff (primes_mono hy),add_comm]
  refine add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => ?_)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hv (log_nn hp)) (min_le_right ..) 2) (g_range hp).1.le
  · have hi := (mem_sdiff.mp hp).1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hv (log_nn hi)) (min_le_left ..) 2) (g_range hi).1.le

theorem penalty_bound (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ Real.log N) :
    penalty N v ≤ 0.67 * Real.log N * v - 0.08*v^2 := by
  rcases le_total v (Real.log N/10) with hh|hh
  · exact penalty_small hv hh hn (by linarith [D_ge])
  let Y := min N ⌊Real.exp v⌋₊
  obtain ⟨hy,hl,hm⟩ := floor_log hn hv
  rw [min_eq_left hu] at hm
  have ht : 100000 * D ≤ Real.log Y := by unfold Y; linarith [D_ge]
  have hr := R_tangent hy (min_le_left ..) ht (by linarith [D_ge] : 0 < v) hm
  have hq := (Q_square hy ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hy)) hl 2) (by norm_num))
  apply le_trans (penalty_split hv (min_le_left N ⌊Real.exp v⌋₊))
  linarith only [hq,mul_le_mul_of_nonneg_right hr hv,sq_nonneg v,
    mul_nonneg (hv.trans hu) hv]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem diff_ramp (u : ℝ) (hp : p ∈ primes N) (hd : d ∈ ((primes N).erase p).powerset) :
    diffW p (ramp u) d = min (ramp u d) (Real.log p) := by
  have ha : p ∉ d := fun h => notMem_erase p _ (mem_powerset.mp hd h)
  have hb : height (insert p d) = height d + Real.log p := by
    rw [height,height,sum_insert ha,add_comm]
  unfold diffW
  rw [show ramp u (insert p d) = max (u-height (insert p d)) 0 by rfl,hb,ramp_shift u d (log_nn hp)]
  rcases le_total (ramp u d) (Real.log p) with h|h
  · rw [min_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [min_eq_right h,max_eq_left (by linarith)]
    ring

def penaltySum (N : ℕ) (u : ℝ) :=
  ∑ p ∈ primes N, g p * second ((primes N).erase p) (diffW p (ramp u))

theorem penaltySum_le (N : ℕ) (u : ℝ) :
    penaltySum N u ≤ ∑ d ∈ (primes N).powerset, mass d * penalty N (ramp u d) := by
  unfold penaltySum penalty second
  simp only [mul_sum]
  rw [sum_comm (s:=(primes N).powerset)]
  refine sum_le_sum fun p hp => ?_
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ =>
    mul_nonneg (mpos hd).le (mul_nonneg (g_range hp).1.le (sq_nonneg _))))
  refine sum_le_sum fun d hd => ?_
  rw [diff_ramp u hp hd,mul_left_comm (g p)]

theorem penaltySum_bound (hn : 0 < N) (hz : 2000000*D ≤ Real.log N) :
    penaltySum N (Real.log N) ≤
      0.67*Real.log N*A N (Real.log N) - 0.08*second (primes N) (ramp (Real.log N)) := by
  apply le_trans (penaltySum_le ..)
  rw [A,second,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have h : ramp (Real.log N) d ≤ Real.log N :=
    max_le (sub_le_self _ (hpos hd)) (Real.log_nonneg (by exact_mod_cast hn))
  apply le_trans (mul_le_mul_of_nonneg_left (penalty_bound (v:=ramp (Real.log N) d) hn hz (le_max_right ..) h) (mpos hd).le)
  exact le_of_eq (by ring)


theorem A_upper (N : ℕ) (hn : 0 < N) : A N (Real.log N) ≤ B N*Real.log N := by
  rw [B,sum_mul]
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ (hpos hd)) (Real.log_nonneg (by exact_mod_cast hn))) (mpos hd).le

theorem main_margin (hn : 0 < N) (hz : 2000000*D ≤ Real.log N) :
    penaltySum N (Real.log N) + 0.049*Real.log N*A N (Real.log N) ≤
      second (primes N) (ramp (Real.log N)) := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  linarith only [penaltySum_bound hn hz,ramp_lower hn ht,mul_pos hp (A_pos hn ht)]

def budget (N : ℕ) (u : ℝ) := u^2*Real.exp (2*u)*B N^20

theorem budget_nonneg (N : ℕ) (u : ℝ) : 0 ≤ budget N u := by
  unfold budget; positivity

theorem cost_ramp {u : ℝ} (hu : 0 ≤ u) :
    cost (primes N) (ramp u)^2 ≤ budget N u := by
  apply cost_square (Subset.refl (primes N)) hu
  · intro d hd
    rw [abs_of_nonneg (show 0 ≤ ramp u d from le_max_right ..)]
    exact max_le (sub_le_self _ (hpos hd)) hu
  · intro d _ hd
    exact max_eq_right (sub_nonpos.mpr hd.le)

theorem cost_diff_ramp {u : ℝ} (hu : 0 ≤ u) (hp : p ∈ primes N) :
    cost ((primes N).erase p) (diffW p (ramp u))^2 ≤ budget N u := by
  apply le_trans _ (cost_ramp hu)
  apply pow_le_pow_left₀ (cost_nn ..) _ 2
  have hsub := powerset_mono.mpr (erase_subset p (primes N))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
    mul_nonneg (abs_nonneg _) (size_nn d)))
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (size_nn d)
  have hh : 0 ≤ ramp u d := le_max_right ..
  rw [diff_ramp u hp hd,abs_of_nonneg (le_min hh (log_nn hp)),abs_of_nonneg hh]
  exact min_le_left ..

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

theorem ramp_raw (n N H : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (H:ℝ)*second (primes N) (ramp u) ≤
      (live n N H).card * A N u^2 + H*penaltySum N u +
      (1+4*((primes N).card:ℝ))*budget N u := by
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (ramp u)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  have hi (p : ℕ) (hp : p ∈ primes N) :
      (∑ i ∈ range H, I n p (point n i)*F n (primes N) (ramp u) (point n i)^2) ≤
        (H:ℝ)*(g p*second ((primes N).erase p) (diffW p (ramp u)))+4*budget N u := by
    have he := (abs_le.mp ((approx_F_internal n hp (ramp u)).2 (phase n) 2 H
      fun _ hq => prime_odd hq)).2
    unfold point
    linarith only [he,cost_diff_ramp hu hp]
  change -(cost (primes N) (ramp u)^2) ≤
    (∑ i ∈ range H, F n (primes N) (ramp u) (point n i)^2) - _ at h
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  change _ ≤ (H:ℝ)*penaltySum N u + _ at ht
  change _ ≤ (live n N H).card * first (primes N) (ramp u)^2 + _ + _
  linarith only [h,sample_lower n N H (ramp u),ht,cost_ramp (N:=N) hu]

theorem budget_bound (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    (1+4*((primes N).card:ℝ))*budget N (Real.log N) ≤
      0.001*H*Real.log N*A N (Real.log N) := by
  have hb := B_pos N
  have ha : (1+4*((primes N).card:ℝ)) ≤ 5*N := by
    have : ((primes N).card:ℝ) ≤ N := by exact_mod_cast primes_card N
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  have he : 25000 * N * Real.exp (2*Real.log N) * B N^20 ≤ H := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne',
      Real.log_exp, Real.log_pow, Nat.cast_ofNat]
    linarith only [log_huge hz,B_log hn hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<25000)]
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have ht := mul_le_mul_of_nonneg_left (A_base hn hz)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)))
  have hi := mul_le_mul_of_nonneg_right (B_ge N)
    (show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right ha (budget_nonneg ..))
  unfold budget
  linarith only [hf,ht,hi,show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity]


theorem live_high (n : ℕ) (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.09 * H ≤ (live n N H).card * B N := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  have h₁ := mul_le_mul_of_nonneg_left (main_margin hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  have h₂ := ramp_raw n N H hp.le
  have h₃ := budget_bound hn ht hh
  have h₄ : 0.048 * H * Real.log N ≤ (live n N H).card * A N (Real.log N) := by
    apply le_of_mul_le_mul_right _ (A_pos hn ht)
    linarith only [h₁,h₂,h₃]
  have he : A N (Real.log N) ≤ 0.51 * Real.log N * B N := by
    have hm := mul_le_mul (by unfold D at hz; linarith [C_ge] :
      Real.log N+C ≤ 1.02 * Real.log N) (G_le N (Real.log N))
      (zero_le_one.trans (G_ge hp.le N)) (by positivity)
    linarith only [hm,A_z hn]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₄,mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α:=ℝ) (live n N H).card),mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) hp.le]


theorem log_odds_range (hp : p ∈ primes N) :
    g p ≤ Real.log (1+odds p) ∧ Real.log (1+odds p) ≤ odds p := by
  have ht : 0 < 1+odds p := by linarith [odds_pos hp]
  have he : (1+odds p)⁻¹ = 1-g p := by
    apply inv_eq_of_mul_eq_one_right
    linarith only [g_mul_odds hp]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv,he] at hl
  constructor <;> linarith only [hl,Real.log_le_sub_one_of_pos ht]

theorem B_ratio_log {Y : ℕ} (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    Real.log (B N) - Real.log (B Y) ≤
      Real.log (Real.log N) - Real.log (Real.log Y) + 4*C/Real.log Y := by
  have hsub := primes_mono hn
  have h₁ : Real.log (B N) - Real.log (B Y) - (R N-R Y) ≤ 2*C/Real.log Y := by
    rw [B_prod,B_prod,Real.log_prod (fun p hp => by linarith [odds_pos hp]),
       Real.log_prod (fun p hp => by linarith [odds_pos hp]),R,R,
       ← sum_sdiff_eq_sub hsub,← sum_sdiff_eq_sub hsub,← sum_sub_distrib,le_div_iff₀ hl,sum_mul]
    let d (p : ℕ) := odds p * Real.log p - g p * Real.log p
    have hh (p : ℕ) (hp : p ∈ primes N) : 0 ≤ d p := by
      unfold d
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        ((log_odds_range hp).1.trans (log_odds_range hp).2) (log_nn hp))
    have ht : ∑ p ∈ primes N, d p ≤ 2*C := by
      unfold d
      rw [sum_sub_distrib]
      have he := (Q_bounds (hy.trans_le hn)).1
      unfold Q at he
      linarith only [Q_odds N,he]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=primes N) (t:=primes Y))
      (fun p hp _ => hh p hp)).trans ht)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have hu : Y ≤ p := le_of_not_ge fun h => hb
      (mem_primes.mpr ⟨(mem_primes.mp ha).1,(mem_primes.mp ha).2.1,h⟩)
    unfold d
    rw [← sub_mul]
    exact mul_le_mul (sub_le_sub (log_odds_range ha).2 le_rfl)
      (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hu))
      hl.le (sub_nonneg.mpr ((log_odds_range ha).1.trans (log_odds_range ha).2))
  have he : 4*C/Real.log Y = 2*C/Real.log Y + 2*C/Real.log Y := by ring
  linarith only [he,h₁,R_bound hy hl hn]


theorem B_logarithmic (hn : 2 ≤ N) : B N ≤ Real.exp (9*C)*Real.log N := by
  have ht : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp := Real.log_pos (by exact_mod_cast (show 1 < N from hn) : (1:ℝ) < N)
  have he := B_ratio_log (by decide : 0 < 2) (by simpa using ht) hn
  have hs : primes 2 = ∅ := by
    ext p
    simp only [mem_primes,notMem_empty,iff_false]
    omega
  have hb : B 2 = 1 := by simp [B_prod,hs]
  rw [hb,Real.log_one,Nat.cast_ofNat] at he
  have hh : 4*C/Real.log 2 ≤ 8*C := by
    rw [div_le_iff₀ ht]
    nlinarith [C_ge,Real.log_two_gt_d9]
  have hi : -1 ≤ Real.log (Real.log 2) := by
    have ha := Real.log_le_log (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at ha
    linarith [Real.log_two_lt_d9]
  rw [← Real.log_le_log_iff (B_pos N) (by positivity),
    Real.log_mul (by positivity) hp.ne',Real.log_exp]
  linarith only [hh,hi,he,C_ge]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def window (N Y : ℕ) := primes Y \ primes N
def clean (n N H : ℕ) := {i ∈ range H | ∀ p ∈ primes N, ¬ p ∣ Sift.residual n i}
theorem clean_spec : i ∈ clean n N H ↔
    i < H ∧ ∀ p ∈ primes N, ¬ p ∣ Sift.residual n i := by
  simp only [clean,mem_filter,mem_range]

theorem live_clean (hn : (2*H)^4 ≤ n) : live n N H ⊆ clean n N H := by
  intro i hi
  obtain ⟨hl,hs⟩ := live_spec.mp hi
  refine clean_spec.mpr ⟨hl,fun p hp hd => hs p hp ((pad_spec n hp).1 ?_)⟩
  exact (residue_divides (mem_primes.mp hp).1 (phase_spec hn hl).1).mpr hd

def hits (n Y N i : ℕ) :=
  ∑ p ∈ window N Y, if p ∣ Sift.residual n i then (1:ℝ) else 0

theorem log_61 : Real.log 6.1 ≤ 1.82 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < (6.1)^8)
    (by norm_num : (6.1:ℝ)^8 ≤ 2^21)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at he
  linarith only [he,Real.log_two_lt_d9]

theorem reciprocal_window {Y : ℕ} (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hy : Real.log Y ≤ 6.1*Real.log N) :
    ∑ p ∈ window N Y, (1:ℝ)/p ≤ 0.911 := by
  rcases le_total Y N with h|h
  · rw [window,sdiff_eq_empty_iff_subset.mpr (primes_mono h),sum_empty]
    norm_num
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hl := ht.trans_le (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast h : (N:ℝ) ≤ Y))
  have he := Real.log_le_log hl hy
  rw [Real.log_mul (by norm_num) ht.ne'] at he
  have hc : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    unfold D at hz; linarith
  have hw : 2* (∑ p ∈ window N Y, (1:ℝ)/p) = R Y - R N := by
    rw [R,R,← sum_sdiff_eq_sub (primes_mono h),mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold g; ring
  linarith only [he,hc,hw,log_61,R_bound hN ht h]

theorem hits_nn (n Y N i : ℕ) : 0 ≤ hits n Y N i :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem hits_of_miss {Y : ℕ} (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ Y^2)
    (hi : i ∈ clean n N H) (hf : ¬ ∃ y, P n (point n i) y) :
    1 ≤ hits n Y N i := by
  obtain ⟨hx,h₀⟩ := phase_spec hn (clean_spec.mp hi).1
  obtain ⟨p,hp⟩ := ((obstruction_iff hx h₀).mp hf).2
  obtain ⟨ht,_,hd,hs⟩ := obstruct_bound hp
  obtain ⟨_,h₁,h₂⟩ := hp.1
  have ho := odd_dvd (by omega : (8*(n-(phase n+2*i)^4)+1)%2=1) hd
  have hm : p%4=3 := by omega
  have hl : p ≤ Y := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  have hw : p ∈ window N Y := mem_sdiff.mpr ⟨mem_primes.mpr ⟨ht,hm,hl⟩,fun h =>
    (clean_spec.mp hi).2 p h hd⟩
  unfold hits
  apply le_trans _ (single_le_sum (fun q _ => by split <;> norm_num) hw)
  exact le_of_eq (if_pos (show p ∣ Sift.residual n i from hd)).symm


def excess (n N H Y : ℕ) :=
  ∑ p ∈ window N Y, ∑ i ∈ clean n N H,
    ((if p ∣ Sift.residual n i then (1:ℝ) else 0)-1/p)

theorem excess_sum (n N H Y : ℕ) : excess n N H Y =
    (∑ i ∈ clean n N H, hits n Y N i) - (clean n N H).card *
      ∑ p ∈ window N Y, (1:ℝ)/p := by
  unfold excess hits
  rw [sum_comm]
  simp_rw [sum_sub_distrib]
  rw [sum_const,nsmul_eq_mul]

theorem excess_lower {Y : ℕ} (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (hf : ¬GoalAt n) : 0.089 * (clean n N H).card ≤ excess n N H Y + 1 := by
  obtain ⟨t,hs,hc,hm⟩ := misses_subset (clean n N H) hf
  have ht : (t.card:ℝ) ≤ ∑ i ∈ clean n N H, hits n Y N i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hits_nn ..))
    apply le_trans _ (sum_le_sum (s:=t) fun i hi => hits_of_miss hn hy (hs hi) (hm i hi))
    simp
  have hc' : ((clean n N H).card:ℝ) ≤ (t.card:ℝ)+1 := by exact_mod_cast hc
  rw [excess_sum]
  linarith only [ht,hc',mul_le_mul_of_nonneg_left (reciprocal_window hN hz hu)
    (Nat.cast_nonneg (α:=ℝ) (clean n N H).card)]


theorem clean_lower (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.09 * H ≤ (clean n N H).card * B N := by
  apply le_trans (live_high n hN hz hh)
  apply mul_le_mul_of_nonneg_right _ (B_pos _).le
  exact_mod_cast card_le_card (live_clean hn)

theorem excess_bound {Y : ℕ} (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (hf : ¬GoalAt n) : 0.007 * H ≤ excess n N H Y * B N := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hb := B_pos N
  have he : 1000*B N ≤ H := by
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) hb.ne']
    linarith only [B_log hN ht,log_huge ht,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  have hg := mul_le_mul_of_nonneg_right (excess_lower hN ht hn hy hu hf) hb.le
  linarith only [he,hg,clean_lower hN hz hn hh,Nat.cast_nonneg (α:=ℝ) H]

theorem score_test {Y : ℕ} (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (he : excess n N H Y * Real.exp (9*C) * Real.log N < 0.007 * H) :
    GoalAt n := by
  by_contra hf
  have hh' := excess_bound hN hz hn hh hy hu hf
  have hp := (Real.exp_pos _).trans_le hh
  have ha : 0 < excess n N H Y := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hh') (B_pos _).le
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hm := mul_le_mul_of_nonneg_left (B_logarithmic (show 2 ≤ N by
    have := N_large hN ht; omega)) ha.le
  linarith only [he,hh',hm]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

variable {r : ℕ}

def scale (r : ℕ) := (2*r^151)^4
theorem scale_ge (r : ℕ) : r ≤ scale r :=
  (Nat.le_self_pow (by decide : 151 ≠ 0) r).trans
    ((by omega : r^151 ≤ 2*r^151).trans (Nat.le_self_pow (by decide) _))

theorem scale_exp (hr : 0 < r) :
    Real.exp (3.02*Real.log ↑(r^50:ℕ)) = ↑(r^151:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    show (3.02:ℝ)*(50*Real.log r) = ((151:ℕ):ℝ)*Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]

theorem scale_log (r : ℕ) : Real.log (r^305:ℕ) = 6.1*Real.log (r^50:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem compare_height {Y : ℕ} (hy : 0 < Y)
    (h : Real.log (8*(n:ℝ)+1) ≤ Real.log ((Y:ℝ)^2)) : 8*n+1 ≤ Y^2 := by
  have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  exact_mod_cast hl

theorem scale_height (hr : 0 < r) (hz : 2000000*D ≤ Real.log (r^50:ℕ))
    (hn : n < scale (r+1)) : 8*n+1 ≤ (r^305)^2 := by
  have hu : 8*n+1 ≤ 128*(2*r)^604 := by
    have he : scale (r+1) ≤ 16 * (2*r)^604 := by
      apply le_trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 151)) 4)
      rw [mul_pow,← pow_mul]
      norm_num
    exact (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ (hn.trans_le he)
  have h := aux_log hr hu
  rw [Nat.cast_ofNat] at h
  have ht : Real.log (8*(n:ℝ)+1) ≤ Real.log (((r^305:ℕ):ℝ)^2) := by
    rw [Real.log_pow,Nat.cast_ofNat,scale_log]
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hz ⊢
    linarith only [hz,D_ge,h,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<128)]
  exact compare_height (pow_pos hr 305) ht


def minimum := scale ⌈Real.exp (2000000*D)⌉₊

theorem locate (hn : minimum ≤ n) :
    ∃ r : ℕ, 0 < r ∧ 2000000*D ≤ Real.log (r^50:ℕ) ∧ scale r ≤ n ∧ n < scale (r+1) := by
  obtain ⟨r,hr,h,h'⟩ := greedy_step scale scale_ge (i:=⌈Real.exp (2000000*D)⌉₊) hn
  have hp : Real.exp (2000000*D) ≤ r :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have ht : 0 < (r:ℝ) := (Real.exp_pos _).trans_le hp
  refine ⟨r,by exact_mod_cast ht,?_,h,h'⟩
  apply le_trans _ (Real.log_le_log (Real.exp_pos _) (hp.trans
    (by exact_mod_cast Nat.le_self_pow (by decide : 50 ≠ 0) r)))
  rw [Real.log_exp]

theorem prime_failure (hn : minimum ≤ n) (hf : ¬GoalAt n) :
    ∃ r : ℕ, 0 < r ∧ 2000000*D ≤ Real.log (r^50:ℕ) ∧ scale r ≤ n ∧ n < scale (r+1) ∧
      0.007 * (r^151:ℕ) ≤ excess n (r^50) (r^151) (r^305) * B (r^50) := by
  obtain ⟨r,hr,hz,hl,hu⟩ := locate hn
  exact ⟨r,hr,hz,hl,hu,excess_bound (pow_pos hr 50) hz hl (scale_exp hr).le
    (scale_height hr hz hu) (scale_log _).le hf⟩

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def obs (n N i : ℕ) := hits n (N^33) N i - ∑ p ∈ window N (N^33), (1:ℝ)/p
def totalHits (n N i : ℕ) :=
  ∑ p ∈ primes (N^33), if p ∣ Sift.residual n i then (1:ℝ) else 0

theorem baseline (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ window N (N^33), (1:ℝ)/p ≤ 1.76 := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<33)
    (show (33:ℝ) ≤ 32*(33/32) by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), show (32:ℝ) = 2^5 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at hl
  have hh : Real.log (33/32) ≤ 0.03125 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33/32)]
  have ht : 2*(∑ p ∈ window N (N^33), (1:ℝ)/p) = R (N^33) - R N := by
    rw [R,R,← sum_sdiff_eq_sub (primes_mono (Nat.le_self_pow (by decide) N)),mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold g; ring
  have he := R_bound_pow hn hz (k:=33) (by decide)
  rw [Nat.cast_ofNat] at he
  norm_num at hl
  linarith only [hl,hh,ht,he,Real.log_two_lt_d9]

theorem totalHits_lower (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33)
    (hi : i < H) (hf : ¬∃ y, P n (point n i) y) : 2 ≤ totalHits n N i := by
  have hr : 0 < Sift.residual n i := by unfold Sift.residual; omega
  obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos hr
  have ht := card_pos.mpr (reds_nonempty hn hi he hb hf)
  have ha := reds_even hb (squarefree_residue he).2
  have hv : 2 ≤ (reds b).card := by omega
  have hd : b ∣ Sift.residual n i := by rw [← he]; exact dvd_mul_left ..
  let s := {p ∈ primes (N^33) | p ∣ Sift.residual n i}
  have hs : reds b ⊆ s := by
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    have h := h₂.trans hd
    have hl := Nat.le_of_dvd hr h
    unfold Sift.residual at hl
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨h₁,hm,by omega⟩,h⟩
  rw [totalHits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hv.trans (card_le_card hs)


theorem totalHits_upper (hn : (2*H)^4 ≤ n) (hi : i < H) :
    totalHits n N i ≤ hits n (N^33) N i + ∑ p ∈ primes N, I n p (point n i) := by
  rw [totalHits,← sum_sdiff (primes_mono (Nat.le_self_pow (by decide) N))]
  apply add_le_add le_rfl
  refine sum_le_sum fun p hp => ?_
  split
  next h =>
    have hb : point n i % p ∈ blocked n p :=
      (residue_divides (mem_primes.mp hp).1 (phase_spec hn hi).1).mpr h
    rw [I,if_pos ((pad_spec n hp).1 hb)]
  next => exact I_nn ..

theorem Y_abs (n x : ℕ) (hp : p ∈ primes N) : |Y n p x| ≤ 2 := by
  by_cases h : x%p ∈ padded n p
  · rw [one_Y n x h]; norm_num
  · rw [zero_Y n x h,abs_of_pos (odds_pos hp)]
    exact odds_le hp

theorem F_abs (n x N : ℕ) (w : Weight) : |F n (primes N) w x| ≤ cost (primes N) w := by
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Yd,abs_prod,size,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp =>
    (Y_abs n x (mem_powerset.mp hd hp)).trans (by norm_num))

def wt (n N i : ℕ) := F n (primes N) (W N) (point n i) ^ 2

theorem wt_nn (n N i : ℕ) : 0 ≤ wt n N i := sq_nonneg _

theorem wt_le (n i : ℕ) (hN : 0 < N) : wt n N i ≤ K N := by
  rw [wt,← sq_abs]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (F_abs ..) 2) (W_cost hN)

theorem mass_misses (hN : 0 < N) (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33)
    (hf : ¬GoalAt n) :
    2*(∑ i ∈ range H, wt n N i) ≤
      (∑ i ∈ range H, totalHits n N i * wt n N i) + 2*K N := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (range H) hf
  have h₁ : ∑ i ∈ range H \ t, wt n N i ≤ K N := by
    apply le_trans (sum_le_sum fun i _ => wt_le n i hN)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (K_nn N)
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-t.card ≤ 1)
  have h₂ : 2*(∑ i ∈ t, wt n N i) ≤ ∑ i ∈ range H, totalHits n N i * wt n N i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
      mul_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (wt_nn ..)))
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (totalHits_lower hn hy (mem_range.mp (hs hi)) (ht i hi)) (wt_nn ..)
  rw [← sum_sdiff hs (f:=wt n N)]
  linarith


def weighted (n N H : ℕ) := ∑ i ∈ range H, obs n N i * wt n N i

theorem obs_raw (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33) (hf : ¬GoalAt n) :
    0.24*(∑ i ∈ range H, wt n N i) ≤ weighted n N H +
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (2+4*((primes N).card:ℝ))*K N := by
  have h (i : ℕ) (hi : i ∈ range H) : totalHits n N i*wt n N i ≤
      obs n N i*wt n N i + 1.76*wt n N i +
      ∑ p ∈ primes N, I n p (point n i)*wt n N i := by
    rw [← add_mul,← sum_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (wt_nn ..)
    unfold obs
    linarith only [baseline hN hz,totalHits_upper hn (mem_range.mp hi) (N:=N)]
  have ht := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm (s:=range H)] at ht
  have hm := mass_misses hN hn hy hf
  unfold weighted
  have hi : (∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i)*wt n N i) ≤
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (primes N).card*(4*K N) :=
    internal_total n H hN hz
  linarith only [hm,ht,hi]

theorem wt_sum (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    6 * H * B N * (Real.log N)^2 ≤ (∑ i ∈ range H, wt n N i) + K N := by
  have hs : 6*B N*(Real.log N)^2 ≤ second (primes N) (W N) := by
    apply le_of_mul_le_mul_left _ (B_pos N)
    linarith only [second_lower hn hz,first_square N (W N)]
  have ht := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (W N)).2 (phase n) 2 H
    fun p hp => prime_odd hp)).1
  unfold wt point
  linarith only [ht,W_cost hn,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H)]


theorem weighted_lower (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (8.1 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^33) (hf : ¬GoalAt n) :
    0.93 * H * B N * (Real.log N)^2 ≤ weighted n N H := by
  have he : 100000*error N ≤ H*B N := calc
    _ ≤ 100000*B N*error N := by
      linarith only [mul_le_mul_of_nonneg_right (B_ge N) (error_pos N).le]
    _ ≤ H := error_bound hN hz hh
    _ ≤ H*B N := le_mul_of_one_le_right (by positivity) (B_ge N)
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (primes N).card) (K_nn N)
  have hk := B_pos N
  linarith only [obs_raw hN hz hn hy hf,wt_sum n H hN hz,hi,hj,K_total hN,
    show 0 ≤ (H:ℝ)*B N*(Real.log N)^2 by positivity]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def row (H m r : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range H with i%m=r, f i

def Rows (H m : ℕ) (f : ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ r < m, |row H m r f| ≤ T / m

theorem row_class (hp : p ∈ primes N) (hr : r < m) (hm : p.Coprime m)
    (n H : ℕ) (a : ℕ) (ha : a < p) :
    ∃ j < p*m, ∀ f : ℕ → ℝ,
      (∑ i ∈ (range H).filter (fun i => i%m=r) with point n i%p=a, f i) =
      row H (p*m) j f := by
  obtain ⟨s,hs,he⟩ := index_residue (a:=phase n) (prime_odd hp) ha
  let j := Nat.chineseRemainder hm s r
  have hj : j.val < p*m := Nat.chineseRemainder_lt_mul hm s r (by omega) (by omega)
  refine ⟨j.val,hj,?_⟩
  intro f
  unfold row
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,point,he]
  have hv : i%(p*m) = j.val ↔ i ≡ j.val [MOD p*m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hj]
  have hg : j.val%p = s := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hs] using j.property.1
  have hh : j.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using j.property.2
  rw [hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
  simp only [Nat.ModEq,hg,hh]
  tauto

theorem row_hit (hp : p ∈ primes N) (hm : p.Coprime m)
    (hr : r < m) (n : ℕ) (h : Rows H (p*m) f T) :
    |row H m r (fun i => I n p (point n i) * f i)| ≤ g p * (T/m) := by
  let A := (range H).filter (fun i => i%m=r)
  have ha (a : ℕ) (ht : a ∈ padded n p) :
      |∑ i ∈ A with point n i%p=a, f i| ≤ T / ↑(p*m:ℕ) := by
    obtain ⟨j,hj,hk⟩ := row_class hp hr hm n H a (mem_range.mp ((pad_spec n hp).2.1 ht))
    unfold A
    rw [hk]
    exact h j hj
  have hi := le_trans (abs_sum_le_sum_abs ..) (sum_le_sum ha)
  rw [sum_fiberwise_eq_sum_filter,sum_const,(pad_spec n hp).2.2,nsmul_eq_mul,
      Nat.cast_ofNat,Nat.cast_mul] at hi
  unfold row
  simp only [I,ite_mul,one_mul,zero_mul,← sum_filter]
  apply hi.trans
  unfold g
  exact le_of_eq (by ring)


theorem row_linear (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (n : ℕ) (a b : ℝ) :
    Rows H m (fun i => (a+b*I n p (point n i))*f i) ((|a| + |b| * g p)*T) := by
  intro r hr
  have he : row H m r (fun i => (a+b*I n p (point n i))*f i) =
      a*row H m r f + b*row H m r (fun i => I n p (point n i)*f i) := by
    simp only [row,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [he]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h r hr) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (row_hit hp hm hr n h') (abs_nonneg _)))
  exact le_of_eq (by ring)

theorem row_single (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (n : ℕ) :
    Rows H m (fun i => Y n p (point n i)*f i) (2*odds p*T) := by
  have ha := odds_pos hp
  have hh := row_linear hp hm h h' n (odds p) (-(1+odds p))
  rw [abs_neg,abs_of_pos (by linarith : 0 < 1+odds p),abs_of_pos ha,
    mul_comm (1+odds p),g_mul_odds hp,← two_mul] at hh
  simpa only [Y,neg_mul,sub_eq_add_neg] using hh

theorem row_double (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (ht : 0 ≤ T) (n : ℕ) :
    Rows H m (fun i => Y n p (point n i)^2*f i) (4*odds p*T) := by
  have ha := odds_pos hp
  have hh := row_linear hp hm h h' n (odds p^2) (1-odds p^2)
  rw [abs_of_nonneg (sq_nonneg _)] at hh
  have he (x : ℕ) : Y n p x^2 = odds p^2 + (1-odds p^2)*I n p x := by
    unfold Y I
    split <;> ring
  have hb : |1-odds p^2| ≤ 2*(1+odds p) := by
    rw [abs_le]
    constructor <;> nlinarith [odds_le hp]
  have hi : odds p^2 + |1-odds p^2| * g p ≤ 4*odds p := by
    have hx := mul_le_mul_of_nonneg_right hb (g_range hp).1.le
    nlinarith [g_mul_odds hp,odds_le hp]
  intro r hr
  simp only [he]
  exact (hh r hr).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi ht)
    (Nat.cast_nonneg m))

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def modulus (d : Finset ℕ) := ∏ p ∈ d, p

theorem mod_pos (h : d ⊆ primes N) : 0 < modulus d :=
  prod_pos fun _ hp => (mem_primes.mp (h hp)).1.pos

theorem mod_mono (he : e ⊆ primes N) (h : d ⊆ e) : modulus d ≤ modulus e :=
  Nat.le_of_dvd (mod_pos he) (prod_dvd_prod_of_subset _ _ _ h)

def RowsOn (H m : ℕ) (f : ℕ → ℝ) (T : ℝ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Coprime m) ∧ ∀ s ⊆ S, Rows H (modulus s*m) f T

theorem RowsOn.down (h : RowsOn H m f T (insert p S)) :
    RowsOn H m f T S :=
  ⟨fun q hq => h.1 q (mem_insert_of_mem hq),fun s hs => h.2 s (hs.trans (subset_insert ..))⟩

theorem RowsOn.extend (h : RowsOn H m f T (insert p S)) (hs : S ⊆ primes N)
    (hp : p ∈ primes N) (ha : p ∉ S) : RowsOn H (p*m) f T S := by
  refine ⟨fun q hq => (coprime_set hs hp ha q hq).mul_right (h.down.1 q hq),?_⟩
  intro s ht
  have hl : p ∉ s := fun h => ha (ht h)
  have he := h.2 (insert p s) (insert_subset_insert p ht)
  rwa [modulus,prod_insert hl,mul_comm p,mul_assoc] at he

def price (d e : Finset ℕ) := (2:ℝ)^d.card * 2^e.card * mass (d ∪ e)

theorem price_pos (hs : S ⊆ primes N) (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    0 < price d e := by
  have := mpos (N:=N) (s:=d ∪ e) (mem_powerset.mpr
    ((union_subset (mem_powerset.mp hd) (mem_powerset.mp he)).trans hs))
  unfold price; positivity

theorem price_comm (d e : Finset ℕ) : price d e = price e d := by
  rw [price,price,union_comm,mul_comm ((2:ℝ)^d.card)]

theorem price_left (hd : p ∉ d) (he : p ∉ e) :
    price (insert p d) e = 2*odds p*price d e := by
  have ha : p ∉ d ∪ e := by simp [hd,he]
  rw [price,price,card_insert_of_notMem hd,insert_union,mass,mass,prod_insert ha,pow_succ]
  ring

theorem price_both (hd : p ∉ d) (he : p ∉ e) :
    price (insert p d) (insert p e) = 4*odds p*price d e := by
  have ha : p ∉ d ∪ e := by simp [hd,he]
  have hi : insert p d ∪ insert p e = insert p (d ∪ e) := by ext; simp
  rw [price,price,card_insert_of_notMem hd,card_insert_of_notMem he,hi,
    mass,mass,prod_insert ha,pow_succ,pow_succ]
  ring


theorem rows_pair (n : ℕ) (ht : 0 ≤ T) (hs : S ⊆ primes N)
    (h : RowsOn H m f T S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    Rows H m (fun i => Yd n d (point n i) * Yd n e (point n i) * f i) (price d e*T) := by
  induction S using Finset.induction_on generalizing d e m with
  | empty =>
    simp at hd he
    subst d e
    simpa [Yd,price,mass,modulus] using h.2 ∅ (empty_subset _)
  | @insert p S ha ih =>
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hs
    have hm := h.1 p (mem_insert_self ..)
    have hb := h.extend hs hp ha
    have hn (t : Finset ℕ) (ht : t ∈ S.powerset) : p ∉ t :=
      fun h => ha (mem_powerset.mp ht h)
    simp only [powerset_insert,mem_union,mem_image] at hd he
    rcases hd with hd|⟨d,hd,rfl⟩ <;> rcases he with he|⟨e,he,rfl⟩
    · exact ih hs h.down hd he
    · rw [price_comm,price_left (hn e he) (hn d hd),mul_assoc (2*odds p)]
      simp only [mul_comm (Yd n d _),Yd_insert (hn e he)]
      simpa only [mul_assoc] using row_single hp hm
        (ih hs h.down he hd) (ih hs hb he hd) n
    · rw [price_left (hn d hd) (hn e he),mul_assoc (2*odds p)]
      simp only [Yd_insert (hn d hd)]
      simpa only [mul_assoc] using row_single hp hm
        (ih hs h.down hd he) (ih hs hb hd he) n
    · rw [price_both (hn d hd) (hn e he),mul_assoc (4*odds p)]
      have hi (x : ℕ) : Yd n (insert p d) x * Yd n (insert p e) x =
          Y n p x^2 * (Yd n d x * Yd n e x) := by
        rw [Yd_insert (hn d hd),Yd_insert (hn e he)]
        ring
      simp only [hi]
      simpa only [mul_assoc] using row_double hp hm
        (ih hs h.down hd he) (ih hs hb hd he) (mul_nonneg (price_pos hs hd he).le ht) n


theorem price_product (S : Finset ℕ) :
    (∑ d ∈ S.powerset, ∑ e ∈ S.powerset, price d e) =
    ∏ p ∈ S, (1+8*odds p) := by
  induction S using Finset.induction_on with
  | empty => simp [price,mass]
  | @insert p S hp ih =>
    rw [prod_insert hp,← ih,sum_powerset_insert hp,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,
      ← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e he => ?_
    have h₁ : p ∉ d := fun h => hp (mem_powerset.mp hd h)
    have h₂ : p ∉ e := fun h => hp (mem_powerset.mp he h)
    rw [price_comm d (insert p e),price_left h₂ h₁,price_comm e d,price_left h₁ h₂,
      price_both h₁ h₂]
    ring

theorem price_sum (N : ℕ) :
    (∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, price d e) ≤ B N ^ 8 := by
  rw [price_product,B_prod,← prod_pow]
  refine prod_le_prod (fun p hp => by linarith [odds_pos hp]) fun p hp => ?_
  simpa using one_add_mul_le_pow (show -2 ≤ odds p by linarith [odds_pos hp]) 8

theorem height_log (hd : d ⊆ primes N) : height d = Real.log (modulus d) := by
  rw [modulus,Nat.cast_prod,Real.log_prod (fun p hp =>
    by exact_mod_cast (mem_primes.mp (hd hp)).1.ne_zero)]
  rfl

theorem support_le (hn : 0 < N) (hd : d ∈ (primes N).powerset)
    (he : e ∈ (primes N).powerset) (h : W N d * W N e ≠ 0) :
    modulus (d ∪ e) ≤ N^7 := by
  have h₁ : height d ≤ U N := le_of_not_gt fun hx => h (by rw [W_zero hx,zero_mul])
  have h₂ : height e ≤ U N := le_of_not_gt fun hx => h (by rw [W_zero hx,mul_zero])
  have hs := mem_powerset.mp hd
  have ht := mem_powerset.mp he
  have hl : height (d ∪ e) ≤ 7*Real.log N := by
    have heq : height (d ∪ e) + height (d ∩ e) = height d + height e := sum_union_inter ..
    have hi := hpos (N:=N) (mem_powerset.mpr (show d ∩ e ⊆ primes N from inter_subset_left.trans hs))
    unfold U at h₁ h₂
    linarith only [heq,hi,h₁,h₂]
  have hu := union_subset hs ht
  have hv : Real.log (modulus (d ∪ e)) ≤ Real.log (N^7:ℕ) := by
    rw [← height_log hu,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact hl
  have hp : 0 < ((modulus (d ∪ e)):ℝ) := by exact_mod_cast mod_pos hu
  exact_mod_cast (Real.log_le_log_iff hp (by positivity)).mp hv

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def Regular (n N H : ℕ) (T : ℝ) :=
  ∀ s ⊆ primes N, modulus s ≤ N^7 → Rows H (modulus s) (obs n N) T

theorem regular_pair (h : Regular n N H T) (ht : 0 ≤ T)
    (hn : 0 < N) (hd : d ∈ (primes N).powerset) (he : e ∈ (primes N).powerset) :
    |W N d * W N e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * obs n N i| ≤
      price d e * (U N ^2*T) := by
  have ha := (price_pos (Subset.refl (primes N)) hd he).le
  by_cases hw : W N d * W N e = 0
  · rw [hw,zero_mul,abs_zero]
    exact mul_nonneg ha (by positivity)
  have hs := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
  have hm : RowsOn H 1 (obs n N) T (d ∪ e) := by
    refine ⟨fun _ _ => Nat.coprime_one_right _,fun s hsub => ?_⟩
    rw [mul_one]
    exact h s (hsub.trans hs) ((mod_mono hs hsub).trans (support_le hn hd he hw))
  have hh := rows_pair n ht hs hm (mem_powerset.mpr (show d ⊆ d ∪ e from subset_union_left))
    (mem_powerset.mpr (show e ⊆ d ∪ e from subset_union_right)) 0 (by decide)
  simp only [row,Nat.mod_one,filter_true,Nat.cast_one,div_one] at hh
  have hu : |W N d * W N e| ≤ U N^2 := by
    rw [abs_of_nonneg (mul_nonneg (W_nonneg ..) (W_nonneg ..)),sq]
    exact mul_le_mul (W_le hn hd) (W_le hn he) (W_nonneg ..) (U_nn hn)
  rw [abs_mul]
  exact le_trans (mul_le_mul hu hh (abs_nonneg _) (sq_nonneg _)) (le_of_eq (by ring))

theorem weighted_expansion (n N H : ℕ) :
    weighted n N H =
    ∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, W N d * W N e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * obs n N i := by
  simp only [weighted,wt,F,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  ring


theorem regular_bound (h : Regular n N H T) (ht : 0 ≤ T) (hn : 0 < N) :
    weighted n N H ≤ B N ^ 8 * (U N ^2*T) := by
  rw [weighted_expansion]
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_sum N) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_mul]
  exact sum_le_sum fun e he => (le_abs_self _).trans (regular_pair h ht hn hd he)

theorem solve_regular (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (8.1 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^33)
    (hr : Regular n N H (H/(20*B N^7))) : GoalAt n := by
  by_contra hf
  have hb := B_pos N
  have hH := (Real.exp_pos _).trans_le hh
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hw := regular_bound hr (by positivity) hN
  have he : B N ^ 8 * (U N ^ 2 * (H/(20*B N^7))) =
      0.6125 * H * B N * (Real.log N)^2 := by
    unfold U
    field_simp
    ring
  rw [he] at hw
  linarith only [hw,weighted_lower hN hz hn hh hy hf,
    show 0 < (H:ℝ)*B N*(Real.log N)^2 by positivity]



theorem log_height (hN : 0 < N) (hh : Real.log (8*(n:ℝ)+1) ≤ 32.5*Real.log N) :
    8*n+1 ≤ N^33 := by
  have ht : Real.log (8*(n:ℝ)+1) ≤ Real.log ((N:ℝ)^33) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [hh,Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)]
  have he := (Real.log_le_log_iff (by positivity) (by positivity)).mp ht
  exact_mod_cast he

theorem row_failure (hn : radius ⌈Real.exp (100000*D)⌉₊ ≤ n) (hf : ¬GoalAt n) :
    ∃ b : ℕ, 0 < b ∧ 100000*D ≤ Real.log (b^10:ℕ) ∧ radius b ≤ n ∧ n < radius (b+1) ∧
      ∃ s ⊆ primes (b^10), modulus s ≤ b^70 ∧ ∃ r < modulus s,
        (↑(b^81:ℕ):ℝ)/(20*B (b^10)^7)/modulus s <
        |∑ i ∈ range (b^81) with i%modulus s=r, obs n (b^10) i| := by
  obtain ⟨b,hb,hz,hl,hu⟩ := failure_scale hn
  have ht := log_height (pow_pos hb 10) (radius_log hb hz hu)
  have hm : ¬ Regular n (b^10) (b^81) ((↑(b^81:ℕ):ℝ)/(20*B (b^10)^7)) :=
    fun h => hf (solve_regular (pow_pos hb 10) hz hl (exponent hb).le ht h)
  unfold Regular Rows at hm
  push Not at hm
  obtain ⟨s,hs,hh,r,hr,he⟩ := hm
  rw [← pow_mul] at hh
  exact ⟨b,hb,hz,hl,hu,s,hs,hh,r,hr,he⟩

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def sf (m : ℕ) : ℕ :=
  if h : 0 < m then (Nat.sq_mul_squarefree_of_pos h).choose else 1

theorem sf_spec {m : ℕ} (h : 0 < m) :
    ∃ k, k^2 * sf m = m ∧ Squarefree (sf m) := by
  rw [sf,dif_pos h]
  obtain ⟨k,_,_,he,hb⟩ := (Nat.sq_mul_squarefree_of_pos h).choose_spec
  exact ⟨k,he,hb⟩

theorem res_pos (n i : ℕ) : 0 < Sift.residual n i := by unfold Sift.residual; omega

theorem sf_dvd {m : ℕ} (h : 0 < m) : sf m ∣ m := by
  obtain ⟨k,he,_⟩ := sf_spec h
  exact dvd_trans (dvd_mul_left (sf m) (k^2)) (dvd_of_eq he)

def topSet (N b : ℕ) := {p ∈ b.primeFactors | N < p}
def sgnP (p : ℕ) : ℝ := if p%4=3 then -1 else 1
def properSum (S : Finset ℕ) :=
  ∑ d ∈ S.powerset with d ≠ ∅ ∧ d ≠ S, ∏ p ∈ d, sgnP p

def J (n N i : ℕ) := properSum (topSet N (sf (Sift.residual n i)))

theorem proper_eq {S : Finset ℕ} (hs : S ≠ ∅) :
    properSum S = (∏ p ∈ S, (1+sgnP p)) - 1 - ∏ p ∈ S, sgnP p := by
  let w (d : Finset ℕ) := ∏ p ∈ d, sgnP p
  have he : S.powerset.filter (fun d => d ≠ ∅ ∧ d ≠ S) =
      (S.powerset.erase ∅).erase S := by
    ext d
    simp only [mem_filter,mem_erase]
    tauto
  have h₁ : (∅ : Finset ℕ) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have h₂ : S ∈ S.powerset.erase ∅ := mem_erase.mpr ⟨hs,mem_powerset.mpr (Subset.refl _)⟩
  rw [properSum,he,prod_one_add]
  have ht : w ∅ = 1 := by simp [w]
  change (∑ d ∈ (S.powerset.erase ∅).erase S, w d) = (∑ d ∈ S.powerset, w d) - 1 - w S
  linarith only [sum_erase_add _ w h₁,sum_erase_add _ w h₂,ht]


theorem proper_lower (S : Finset ℕ) : -2 ≤ properSum S := by
  by_cases h : S=∅
  · have he : S.powerset.filter (fun d => d ≠ ∅ ∧ d ≠ S) = ∅ := by
      ext d
      simp [h]
    rw [properSum,he,sum_empty]
    norm_num
  have h₁ : 0 ≤ ∏ p ∈ S, (1+sgnP p) := by
    apply prod_nonneg
    intro p _
    unfold sgnP; split <;> norm_num
  have h₂ : |∏ p ∈ S, sgnP p| = 1 := by
    rw [abs_prod]
    simp only [show ∀ p, |sgnP p| = 1 by intro p; unfold sgnP; split <;> norm_num,prod_const_one]
  rw [proper_eq h]
  linarith only [h₁,(le_abs_self _).trans h₂.le]

theorem proper_abs (S : Finset ℕ) : |properSum S| ≤ 2^S.card := by
  apply le_trans (abs_sum_le_sum_abs ..)
  simp only [abs_prod,show ∀ p, |sgnP p| = 1 by intro p; unfold sgnP; split <;> norm_num,
    prod_const_one,sum_const,nsmul_eq_mul,mul_one]
  have ht := card_le_card (filter_subset (fun d => d ≠ ∅ ∧ d ≠ S) S.powerset)
  rw [card_powerset] at ht
  exact_mod_cast ht

theorem J_of_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n N H)
    (hf : ¬∃ y, P n (point n i) y) : J n N i = -2 := by
  let m := Sift.residual n i
  let S := topSet N (sf m)
  have hp : 0 < m := res_pos n i
  obtain ⟨k,he,hb⟩ := sf_spec hp
  have hi' := (live_spec.mp hi).1
  have hne := reds_nonempty hn hi' he hb hf
  have h₁ : (S.filter fun p => p%4=3) = reds (sf m) := by
    ext p
    constructor
    · intro h
      obtain ⟨ht,hm⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hm⟩
    · intro h
      obtain ⟨ht,hm⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,(red_hit hn hi (sf_dvd hp) h).1⟩,hm⟩
  obtain ⟨p,hp⟩ := hne
  rw [← h₁] at hp
  obtain ⟨ha,hm⟩ := mem_filter.mp hp
  have hh : ∏ q ∈ S, sgnP q = 1 := by
    unfold sgnP
    rw [← prod_filter,h₁,prod_const]
    exact (Nat.even_iff.mpr (reds_even hb (squarefree_residue he).2)).neg_one_pow
  have ht : ∏ q ∈ S, (1+sgnP q) = 0 := prod_eq_zero ha (by simp [sgnP,hm])
  change properSum S = -2
  rw [proper_eq (nonempty_iff_ne_empty.mp ⟨p,ha⟩),hh,ht]
  norm_num


theorem top_card (hN : 1 < N) (hb : 0 < b) (hh : b ≤ N^k) :
    (topSet N b).card ≤ k := by
  have ht : N^(topSet N b).card ≤ ∏ p ∈ topSet N b, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (mem_filter.mp hp).2.le
  have hu : (∏ p ∈ topSet N b, p) ≤ b :=
    Nat.le_of_dvd hb (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p)
      (show topSet N b ⊆ b.primeFactors from filter_subset ..)) (Nat.prod_primeFactors_dvd b))
  by_contra! hs
  exact (Nat.pow_lt_pow_right hN hs).not_ge (ht.trans (hu.trans hh))

theorem J_bound (hN : 1 < N) (hh : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (i : ℕ) :
    -2 ≤ J n N i ∧ J n N i ≤ N := by
  refine ⟨proper_lower _,(le_abs_self _).trans ((proper_abs _).trans ?_)⟩
  have hp := res_pos n i
  have hd := sf_dvd hp
  have he : sf (Sift.residual n i) ≤ N ^ k := by
    apply le_trans (Nat.le_of_dvd hp hd)
    unfold Sift.residual
    omega
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (top_card hN (Nat.pos_of_dvd_of_pos hd hp) he)).trans hk

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def mask (n N i : ℕ) := 1 - ∑ p ∈ primes N, I n p (point n i)

def sqRamp (n N i : ℕ) := F n (primes N) (ramp (Real.log N)) (point n i)^2

theorem mask_le (n N i : ℕ) : mask n N i ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => I_nn ..)

theorem mask_miss (hn : (2*H)^4 ≤ n) (hi : i < H)
    (hf : ¬∃ y, P n (point n i) y) : mask n N i*(J n N i+2) ≤ 0 := by
  by_cases h : i ∈ live n N H
  · rw [J_of_miss hn h hf]; norm_num
  rw [live_spec,not_and] at h
  specialize h hi
  push Not at h
  obtain ⟨p,hp,hb⟩ := h
  have ht : mask n N i ≤ 0 := by
    apply sub_nonpos.mpr
    apply le_trans _ (single_le_sum (s:=primes N) (f:=fun q => I n q (point n i))
      (fun q _ => I_nn ..) hp)
    rw [I,if_pos hb]
  have ha : -2 ≤ J n N i := proper_lower _
  exact mul_nonpos_of_nonpos_of_nonneg ht (by linarith)

theorem sqRamp_bound (hn : 0 < N) (n i : ℕ) :
    sqRamp n N i ≤ budget N (Real.log N) := by
  rw [sqRamp,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (F_abs ..) 2).trans
    (cost_ramp (Real.log_nonneg (by exact_mod_cast hn)))

theorem mask_sum (n N H : ℕ) :
    ∑ i ∈ range H, mask n N i*sqRamp n N i =
      (∑ i ∈ range H, sqRamp n N i) -
        ∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i)*sqRamp n N i := by
  simp only [mask,sub_mul,one_mul,sum_mul,sum_sub_distrib]
  rw [sum_comm (s:=range H) (t:=primes N)]

theorem mask_raw (n H : ℕ) (hn : 0 < N) :
    H * (second (primes N) (ramp (Real.log N)) - penaltySum N (Real.log N)) ≤
      (∑ i ∈ range H, mask n N i*sqRamp n N i) +
      (1+4*((primes N).card:ℝ))*budget N (Real.log N) := by
  let u := Real.log N
  have hu : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hn)
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (ramp u)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  have hi (p : ℕ) (hp : p ∈ primes N) :
      (∑ i ∈ range H, I n p (point n i)*sqRamp n N i) ≤
        (H:ℝ)*(g p*second ((primes N).erase p) (diffW p (ramp u)))+4*budget N u := by
    have he := (abs_le.mp ((approx_F_internal n hp (ramp u)).2 (phase n) 2 H
      fun _ hq => prime_odd hq)).2
    change (∑ i ∈ range H, I n p (phase n+2*i)*F n (primes N) (ramp u) (phase n+2*i)^2) ≤ _
    linarith only [he,cost_diff_ramp hu hp]
  change -(cost (primes N) (ramp u)^2) ≤
    (∑ i ∈ range H, sqRamp n N i) - _ at h
  have ht := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  change _ ≤ (H:ℝ)*penaltySum N u + _ at ht
  rw [mask_sum]
  unfold u at *
  linarith only [h,ht,cost_ramp (N:=N) hu]


theorem mask_lower (n : ℕ) (hn : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.011 * H * B N * (Real.log N)^2 ≤ ∑ i ∈ range H, mask n N i*sqRamp n N i := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hp : 0 < Real.log N := by linarith [D_ge]
  have hb := B_pos N
  have h₁ := mul_le_mul_of_nonneg_left (main_margin hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  have h₂ := mul_le_mul_of_nonneg_left (A_base hn ht)
    (show 0 ≤ (H:ℝ)*Real.log N by positivity)
  linarith only [h₁,h₂,mask_raw n H hn,budget_bound hn ht hh,
    show 0 ≤ (H:ℝ)*B N*(Real.log N)^2 by positivity]

theorem single_budget (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    3*N*budget N (Real.log N) ≤ 0.001*H*B N*(Real.log N)^2 := by
  have hb := B_pos N
  have he : 3000 * N * Real.exp (2*Real.log N) * B N^20 ≤ H := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne',
      Real.log_exp, Real.log_pow, Nat.cast_ofNat]
    linarith only [log_huge hz,B_log hn hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3000)]
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hi := mul_le_mul_of_nonneg_right (B_ge N)
    (show 0 ≤ (H:ℝ)*(Real.log N)^2 by positivity)
  unfold budget
  linarith only [hf,hi]

def signedTotal (n N H : ℕ) := ∑ i ∈ range H, mask n N i * J n N i * sqRamp n N i

theorem missed_signed (hN : 1 < N) (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^k)
    (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    signedTotal n N H + 2*(∑ i ∈ range H, mask n N i*sqRamp n N i) ≤
      3*N*budget N (Real.log N) := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (range H) hf
  let v := fun i => mask n N i*(J n N i+2)*sqRamp n N i
  have he (i : ℕ) : v i ≤ 3*N*budget N (Real.log N) := by
    obtain ⟨ha,hb⟩ := J_bound hN hy hk i
    have h₁ := mul_le_mul_of_nonneg_right (mask_le n N i)
      (show 0 ≤ J n N i+2 by linarith)
    apply mul_le_mul _ (sqRamp_bound (by omega) n i) (sq_nonneg _) (by positivity)
    linarith only [h₁,hb,show (1:ℝ) ≤ N by exact_mod_cast hN.le]
  have h₁ : (∑ i ∈ range H \ t, v i) ≤ 3*N*budget N (Real.log N) := by
    apply le_trans (sum_le_sum fun i _ => he i)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (mul_nonneg (by positivity) (budget_nonneg ..))
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-t.card ≤ 1)
  have h₂ : ∑ i ∈ t, v i ≤ 0 := sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
    (mask_miss hn (mem_range.mp (hs hi)) (ht i hi)) (sq_nonneg _)
  have h₃ : (∑ i ∈ range H, v i) =
      signedTotal n N H + 2*(∑ i ∈ range H, mask n N i*sqRamp n N i) := by
    rw [signedTotal,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold v; ring
  rw [← h₃,← sum_sdiff hs]
  exact (add_le_add h₁ h₂).trans (by simp)


theorem signed_upper (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    signedTotal n N H ≤ -(0.021 * H * B N * (Real.log N)^2) := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have h₁ := mask_lower n (by omega : 0 < N) hz hh
  have h₂ := single_budget (by omega : 0 < N) ht hh
  linarith only [h₁,h₂,missed_signed hN hn hy hk hf]

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def OnRows (N H D : ℕ) (f : ℕ → ℝ) (T : ℝ) :=
  ∀ s ⊆ primes N, modulus s ≤ D → Rows H (modulus s) f T

theorem row_hit_dvd (hp : p ∣ m) (hr : r < m) (n : ℕ) (h : Rows H m f T) :
    |row H m r (fun i => I n p (point n i)* f i)| ≤ T/m := by
  have he : row H m r (fun i => I n p (point n i)* f i) = I n p (point n r)*row H m r f := by
    unfold row
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ha : i ≡ r [MOD m] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt hr]
      exact (mem_filter.mp hi).2
    have hh : point n i%p = point n r%p := ((ha.of_dvd hp).mul_left 2).add_left _
    simp only [I,hh]
  rw [he,abs_mul]
  have hh : |I n p (point n r)| ≤ 1 := by unfold I; split <;> norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (h r hr)

theorem row_hit_bound (hh : OnRows N H (N^3) f T) (ht : 0 ≤ T)
    (hN : 0 < N) (hs : S ⊆ primes N) (h : modulus S ≤ N^2)
    (hr : r < modulus S) (n : ℕ) (hp : p ∈ primes N) :
    |row H (modulus S) r (fun i => I n p (point n i)*f i)| ≤
      ((if p ∈ S then 1 else 0) + g p) * (T/modulus S) := by
  by_cases ha : p ∈ S
  · rw [if_pos ha]
    have hl := h.trans (Nat.pow_le_pow_right hN (by decide : 2 ≤ 3))
    apply le_trans (row_hit_dvd (dvd_prod_of_mem (fun p => p) ha) hr n (hh S hs hl))
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (g_range hp).1.le)
  · rw [if_neg ha,zero_add]
    have hm : p.Coprime (modulus S) :=
      Nat.Coprime.prod_right fun q hq => (coprime_set hs hp ha q hq).symm
    apply row_hit hp hm hr
    have hi : modulus (insert p S) = p * modulus S := prod_insert ha
    rw [← hi]
    refine hh _ (insert_subset_iff.mpr ⟨hp,hs⟩) ?_
    rw [hi,pow_succ' N 2]
    exact Nat.mul_le_mul (mem_primes.mp hp).2.2 h

theorem card_small (hs : S ⊆ primes N) (h : modulus S ≤ N^2) :
    (S.card:ℝ) ≤ 4 * Real.log N := by
  have ht (p : ℕ) (hp : p ∈ S) : (0.5:ℝ) ≤ Real.log p := by
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast (mem_primes.mp (hs hp)).1.two_le : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have hh := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at hh
  have hl := Real.log_le_log (by exact_mod_cast mod_pos hs : (0:ℝ)< modulus S)
    (by exact_mod_cast h : (modulus S:ℝ) ≤ ↑(N^2:ℕ))
  rw [← height_log hs,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  unfold height at hl
  linarith


theorem mask_rows (hh : OnRows N H (N^3) f T) (ht : 0 ≤ T)
    (hN : 0 < N) (hz : 100000*D ≤ Real.log N) (n : ℕ) :
    OnRows N H (N^2) (fun i => mask n N i * f i) (6 * Real.log N * T) := by
  intro S hs h r hr
  have hm : row H (modulus S) r (fun i => mask n N i*f i) =
      row H (modulus S) r f -
        ∑ p ∈ primes N, row H (modulus S) r (fun i => I n p (point n i)*f i) := by
    simp only [row,mask,sub_mul,one_mul,sum_mul,sum_sub_distrib]
    rw [sum_comm (t:=primes N)]
  rw [hm]
  have hl := hh S hs (h.trans (Nat.pow_le_pow_right hN (by decide : 2 ≤ 3))) r hr
  apply le_trans (abs_sub ..)
  apply le_trans (add_le_add hl (le_trans (abs_sum_le_sum_abs ..)
    (sum_le_sum fun p hp => row_hit_bound hh ht hN hs h hr n hp)))
  rw [← sum_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,nsmul_eq_mul,mul_one]
  have he : 1+((S.card:ℝ)+R N) ≤ 6*Real.log N := by
    linarith only [R_small hN hz,card_small hs h,log_huge hz]
  have hi := mul_le_mul_of_nonneg_right he (show 0 ≤ T/modulus S by positivity)
  unfold R at hi
  rw [add_mul,one_mul,← mul_div_assoc] at hi
  convert hi using 1 <;> ring

end
end SplitSieve


namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

theorem ramp_support (hN : 0 < N) (hd : d ∈ (primes N).powerset)
    (he : e ∈ (primes N).powerset) (h : ramp (Real.log N) d * ramp (Real.log N) e ≠ 0) :
    modulus (d ∪ e) ≤ N^2 := by
  have h₁ : height d ≤ Real.log N := le_of_not_gt fun hx => h (by
    rw [ramp,max_eq_right (by linarith),zero_mul])
  have h₂ : height e ≤ Real.log N := le_of_not_gt fun hx => h (by
    unfold ramp; rw [max_eq_right (sub_nonpos.mpr hx.le),mul_zero])
  have hs := mem_powerset.mp hd
  have ht := mem_powerset.mp he
  have hl : height (d ∪ e) ≤ 2*Real.log N := by
    have heq : height (d ∪ e) + height (d ∩ e) = height d + height e := sum_union_inter ..
    have hi := hpos (N:=N) (mem_powerset.mpr (show d ∩ e ⊆ primes N from inter_subset_left.trans hs))
    linarith
  have hu := union_subset hs ht
  have hv : Real.log (modulus (d ∪ e)) ≤ Real.log (N^2:ℕ) := by
    rw [← height_log hu,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact hl
  have hp : 0 < ((modulus (d ∪ e)):ℝ) := by exact_mod_cast mod_pos hu
  exact_mod_cast (Real.log_le_log_iff hp (by positivity)).mp hv

theorem ramp_row_pair (h : OnRows N H (N^2) f T) (ht : 0 ≤ T)
    (hn : 0 < N) (n : ℕ) (hd : d ∈ (primes N).powerset) (he : e ∈ (primes N).powerset) :
    |ramp (Real.log N) d * ramp (Real.log N) e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * f i| ≤
      price d e * ((Real.log N)^2*T) := by
  have ha := (price_pos (Subset.refl (primes N)) hd he).le
  by_cases hw : ramp (Real.log N) d * ramp (Real.log N) e = 0
  · rw [hw,zero_mul,abs_zero]
    exact mul_nonneg ha (by positivity)
  have hs := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
  have hm : RowsOn H 1 f T (d ∪ e) := by
    refine ⟨fun _ _ => Nat.coprime_one_right _,fun s hsub => ?_⟩
    rw [mul_one]
    exact h s (hsub.trans hs) ((mod_mono hs hsub).trans (ramp_support hn hd he hw))
  have hh := rows_pair n ht hs hm (mem_powerset.mpr (show d ⊆ d ∪ e from subset_union_left))
    (mem_powerset.mpr (show e ⊆ d ∪ e from subset_union_right)) 0 (by decide)
  simp only [row,Nat.mod_one,filter_true,Nat.cast_one,div_one] at hh
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hu : |ramp (Real.log N) d * ramp (Real.log N) e| ≤ (Real.log N)^2 := by
    unfold ramp
    rw [abs_of_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..)),sq]
    exact mul_le_mul (max_le (sub_le_self _ (hpos hd)) hl)
      (max_le (sub_le_self _ (hpos he)) hl) (le_max_right ..) hl
  rw [abs_mul]
  exact le_trans (mul_le_mul hu hh (abs_nonneg _) (sq_nonneg _)) (le_of_eq (by ring))


theorem ramp_rows_bound (h : OnRows N H (N^2) f T) (ht : 0 ≤ T)
    (hn : 0 < N) (n : ℕ) :
    |∑ i ∈ range H, f i * sqRamp n N i| ≤ B N ^ 8 * ((Real.log N)^2*T) := by
  let w := ramp (Real.log N)
  have he : (∑ i ∈ range H, f i * sqRamp n N i) =
      ∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, w d * w e *
        ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * f i := by
    simp only [w,sqRamp,F,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_sum N) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ramp_row_pair h ht hn n hd he)

theorem signed_bound (h : OnRows N H (N^3) (J n N) T) (ht : 0 ≤ T)
    (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    |signedTotal n N H| ≤ B N ^ 8 * ((Real.log N)^2 * (6*Real.log N*T)) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  exact ramp_rows_bound (mask_rows h ht hn hz n) (by positivity) hn n


theorem solve_signed {k : ℕ} (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N)
    (hr : OnRows N H (N^3) (J n N) (H/(1000*Real.log N*B N^7))) : GoalAt n := by
  by_contra hf
  have hb := B_pos N
  have hH := (Real.exp_pos _).trans_le hh
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hw := (abs_le.mp (signed_bound hr (by positivity) (by omega) (by linarith [D_ge]))).1
  have he : B N ^ 8 * ((Real.log N)^2 * (6*Real.log N*(H/(1000*Real.log N*B N^7)))) =
      0.006 * H * B N * (Real.log N)^2 := by
    field_simp
    ring
  rw [he] at hw
  linarith only [hw,signed_upper hN hz hn hh hy hk hf,
    show 0 < (H:ℝ)*B N*(Real.log N)^2 by positivity]

theorem signed_row_failure {k : ℕ} (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    ∃ s ⊆ primes N, modulus s ≤ N^3 ∧ ∃ r < modulus s,
      (H:ℝ)/(1000*Real.log N*B N^7)/modulus s <
      |∑ i ∈ range H with i%modulus s=r, J n N i| := by
  have hm : ¬OnRows N H (N^3) (J n N) (H/(1000*Real.log N*B N^7)) :=
    fun h => hf (solve_signed hN hz hn hh hy hk h)
  unfold OnRows Rows row at hm
  push Not at hm
  exact hm

end
end SplitSieve


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}

def line (H m r : ℕ) := {i ∈ range H | i%m=r}

def sieveLine (n H : ℕ) (S : Finset ℕ) (m r : ℕ) :=
  {i ∈ line H m r | ∀ p ∈ S, point n i%p ∉ blocked n p}

theorem line_size (hr : r < m) (hh : m ≤ H) :
    ((line H m r).card:ℚ) ≤ 2 * ((H:ℚ)/m) := by
  have h := filter_class (f:=blocked 0) (S:=∅) (a:=0) (m:=2) (H:=H) hr
  simp [survivors] at h
  have h' : (line H m r).card = len m H r := h
  have hp : 0 < m := by omega
  have he : (1:ℚ) ≤ (H:ℚ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast hh)
  rw [h']
  linarith [(abs_le.mp (len_error (H:=H) (r:=r) hp)).2]

theorem line_class (hp : p.Prime) (ho : p ≠ 2) (hm : p.Coprime m) (hr : r < m)
    (n H : ℕ) (S : Finset ℕ) {a : ℕ} (ha : a < p) :
    ∃ k < p*m, (sieveLine n H S m r).filter (fun i => point n i%p=a) =
      sieveLine n H S (p*m) k := by
  obtain ⟨t,ht,he⟩ := index_residue (a:=phase n) ((Nat.coprime_primes hp Nat.prime_two).mpr ho) ha
  let k := Nat.chineseRemainder hm t r
  have hk : k.val < p*m := Nat.chineseRemainder_lt_mul hm t r hp.ne_zero (by omega)
  refine ⟨k.val,hk,?_⟩
  ext i
  have hv : i%(p*m) = k.val ↔ i ≡ k.val [MOD p*m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hk]
  have hg : k.val%p = t := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht] using k.property.1
  have hh : k.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using k.property.2
  unfold sieveLine line
  rw [mem_filter,mem_filter,mem_filter,mem_filter,mem_filter,show point n i%p=a ↔ i%p=t from he i,hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
  simp only [Nat.ModEq,hg,hh]
  tauto

theorem line_recur (n H m r p : ℕ) (S : Finset ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ sieveLine n H (insert p S) m r, f i =
      (∑ i ∈ sieveLine n H S m r, f i) -
      ∑ a ∈ blocked n p, ∑ i ∈ sieveLine n H S m r with point n i%p = a, f i := by
  have he : sieveLine n H (insert p S) m r =
      (sieveLine n H S m r).filter (fun i => point n i%p ∉ blocked n p) := by
    ext i
    simp only [sieveLine,mem_filter,forall_mem_insert]
    tauto
  rw [he,sum_fiberwise_eq_sum_filter,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not ..


def envelope (A M : ℚ) (Q s : ℕ) (w : ℚ) := A*w + 2*M*w^Q/(Q:ℚ)^s

theorem envelope_step (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    {u w : ℚ} (hu : 0 ≤ u) (hw : 0 ≤ w) (s : ℕ) :
    envelope A M Q (s+1) w + u*envelope A M Q s w ≤
      envelope A M Q (s+1) ((1+5*u)*w) := by
  have h₁ : 1 + (Q:ℚ)*u ≤ (1+5*u)^Q := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ 5*u) Q)
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) Q) hu]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*M*w^Q/(Q:ℚ)^(s+1) by positivity)
  have he : u*(2*M*w^Q/(Q:ℚ)^s) = (2*M*w^Q/(Q:ℚ)^(s+1))*((Q:ℚ)*u) := by
    rw [pow_succ]
    field_simp
  unfold envelope
  rw [mul_pow (1+5*u)]
  simp only [div_eq_mul_inv] at he h₂ ⊢
  linarith only [he,h₂,show 0 ≤ A*u*w by positivity]

theorem line_extend (hp : p.Prime) (ho : p ≠ 2) (hm : p.Coprime m) (hr : r < m)
    {X Y : ℚ} (h₁ : |∑ i ∈ sieveLine n H S m r, f i| ≤ H/(m:ℚ)*X)
    (h₂ : ∀ k < p*m, |∑ i ∈ sieveLine n H S (p*m) k, f i| ≤ H/↑(p*m:ℕ)*Y) :
    |∑ i ∈ sieveLine n H (insert p S) m r, f i| ≤
      H/(m:ℚ) * (X + ((blocked n p).card:ℚ)/p*Y) := by
  have he (a : ℕ) (ha : a ∈ blocked n p) :
      |∑ i ∈ sieveLine n H S m r with point n i%p=a, f i| ≤ H/↑(p*m:ℕ)*Y := by
    obtain ⟨k,hk,hw⟩ := line_class hp ho hm hr n H S (mem_range.mp (mem_filter.mp ha).1)
    rw [hw]; exact h₂ k hk
  rw [line_recur]
  apply le_trans (abs_sub ..)
  apply le_trans (add_le_add h₁ ((abs_sum_le_sum_abs ..).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)


def smooth (Z m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p ≤ Z ∧ p ≠ 2

def flat (H Z L : ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ Z^L, smooth Z m → ∀ r < m, |∑ i ∈ line H m r, f i| ≤ H/(m:ℚ)*A

theorem line_zero (hn : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (ha : 0 ≤ A) (hr : r < m) (hh : m ≤ H) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤
       H/(m:ℚ)*envelope A M Q 0 (weight (blocked n) S) := by
  have he : (↑(sieveLine n H S m r).card:ℚ) ≤ 2*(H/(m:ℚ)) :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (line_size hr hh)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun i hi => hf i (mem_range.mp
    (mem_filter.mp (mem_filter.mp hi).1).1))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he hn)
  have hw := weight_ge (blocked n) S
  have hw' := zero_le_one.trans hw
  have hi := one_le_pow₀ (n:=Q) hw
  unfold envelope
  rw [pow_zero,div_one]
  have h : 2*M ≤ A*weight (blocked n) S + 2*M*weight (blocked n) S^Q := by
    apply le_add_of_nonneg_of_le (mul_nonneg ha hw')
    exact le_mul_of_one_le_right (by positivity) hi
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by positivity))

theorem line_bound (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hz : 1 < Z) (hh : Z^L ≤ H) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H Z L f A) (n : ℕ) (hs : S ⊆ primesTo Z)
    (hm : smooth Z m) (hc : ∀ p ∈ S, p.Coprime m)
    (ht : m * Z^s ≤ Z^L) (hr : r < m) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤
      H/(m:ℚ)*envelope A M Q s (weight (blocked n) S) := by
  induction S using Finset.induction_on generalizing s r m with
  | empty =>
    have hm' : m ≤ Z^L := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
    have he : sieveLine n H ∅ m r = line H m r := by simp [sieveLine]
    rw [he,weight,prod_empty,envelope,mul_one]
    apply le_trans (hg m hm' hm r hr)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  | @insert p S hp ih =>
    obtain ⟨hp',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hl,hpr,ho⟩ := mem_primesTo.mp hp'
    have hpm := hc p (mem_insert_self ..)
    have hc' (q : ℕ) (h : q ∈ S) := hc q (mem_insert_of_mem h)
    cases s with
    | zero =>
      rw [pow_zero,mul_one] at ht
      exact line_zero hb hf ha hr (ht.trans hh)
    | succ s =>
      have he : smooth Z (p*m) := by
        intro q hq hd
        rcases hq.dvd_mul.mp hd with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpr).mp h]
          exact ⟨hl,ho⟩
        · exact hm q hq h
      have hu : ∀ q ∈ S, q.Coprime (p*m) := by
        intro q hq
        exact ((Nat.coprime_primes (mem_primesTo.mp (hs' hq)).2.1 hpr).mpr
          (fun h => hp (h ▸ hq))).mul_right (hc' q hq)
      have hv : p*m*Z^s ≤ Z^L := by
        rw [mul_comm p,mul_assoc]
        exact le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hl))
          (by rwa [← pow_succ'])
      have hi := line_extend hpr ho hpm hr (ih hs' hm hc' ht hr)
        (fun k hk => ih hs' he hu hv hk)
      apply hi.trans
      rw [show weight (blocked n) (insert p S) =
          (1+5*(((blocked n p).card:ℚ)/p))*weight (blocked n) S by
            rw [weight,prod_insert hp,weight,mul_div_assoc]]
      exact mul_le_mul_of_nonneg_left
        (envelope_step ha hb hq (by positivity) (zero_le_one.trans (weight_ge ..)) s) (by positivity)


theorem all_weight (n j : ℕ) (hs : S ⊆ primesTo (cutoff j)) :
    weight (blocked n) S ≤ 2^(120*j) := by
  induction j generalizing S with
  | zero =>
    have h : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hl,ht,he⟩ := mem_primesTo.mp (hs hp)
      have := ht.two_le
      norm_num [cutoff] at hl
      omega
    simp [h,weight]
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht : T ⊆ S := filter_subset ..
    have hh : T ⊆ primesTo (cutoff j) := by
      intro p hp
      exact mem_primesTo.mpr ⟨(mem_filter.mp hp).2,(mem_primesTo.mp (hs (ht hp))).2⟩
    have hu (p : ℕ) (hp : p ∈ S \ T) :
        Valid (blocked n) p ∧ cutoff j < p ∧ p ≤ (cutoff j)^2 := by
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      obtain ⟨hl,hpr,ho⟩ := mem_primesTo.mp (hs hp)
      rw [← cutoff_succ]
      exact ⟨block_valid hpr ho,lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨hp,h⟩),hl⟩
    have he : weight (blocked n) S =
        weight (blocked n) (S \ T)*weight (blocked n) T := (prod_sdiff ht).symm
    rw [he,Nat.mul_succ,add_comm,pow_add]
    exact mul_le_mul (weight_le (cutoff_le j) hu) (ih hh)
      (zero_le_one.trans (weight_ge ..)) (by positivity)

theorem sieve_flat (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hh : (cutoff j)^L ≤ H) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H (cutoff j) L f A) (n : ℕ) :
    |∑ i ∈ candidates n H (primesTo (cutoff j)), f i| ≤
      H*envelope A M Q L (2^(120*j)) := by
  have hm : smooth (cutoff j) 1 := fun p hp h => (hp.not_dvd_one h).elim
  have ht := line_bound ha hb hq (cutoff_le j) hh hf hg n
    (Subset.refl (primesTo (cutoff j))) hm (fun _ _ => Nat.coprime_one_right _)
    (by rw [one_mul] : 1*(cutoff j)^L ≤ (cutoff j)^L) (by decide : 0 < 1)
  have he : sieveLine n H (primesTo (cutoff j)) 1 0 =
      candidates n H (primesTo (cutoff j)) := by
    have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
    rw [sieveLine,hl]
    rfl
  rw [he,Nat.cast_one,div_one] at ht
  apply ht.trans
  have hw := all_weight n j (Subset.refl (primesTo (cutoff j)))
  have hx := zero_le_one.trans (weight_ge (blocked n) (primesTo (cutoff j)))
  unfold envelope
  gcongr

end
end Bilinear


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def Rough (Z d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → Z < p

theorem rough_one (Z : ℕ) : Rough Z 1 := fun _ hp h => (hp.not_dvd_one h).elim

theorem rough_of_dvd (h : Rough Z d) (ha : a ∣ d) : Rough Z a :=
  fun _ hp hu => h _ hp (hu.trans ha)

theorem rough_mul : Rough Z (a*b) ↔ Rough Z a ∧ Rough Z b := by
  constructor
  · exact fun h => ⟨rough_of_dvd h (dvd_mul_right ..),rough_of_dvd h (dvd_mul_left ..)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

theorem rough_pow (hp : p.Prime) : Rough Z (p^(k+1)) ↔ Z < p := by
  constructor
  · exact fun h => h p hp (dvd_pow_self _ (by omega))
  · intro h q hq hd
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

theorem rough_coprime (h : Rough Z d) (hm : smooth Z m) : d.Coprime m := by
  by_contra hn
  obtain ⟨p,hp,hd,h₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (h p hp hd).not_ge (hm p hp h₁).1

def rdiv (Z b : ℕ) := {d ∈ b.divisors | Rough Z d}

theorem rdiv_single (hn : ¬∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Z < p) :
    (rdiv Z b).card ≤ 1 := by
  have h (d : ℕ) (hd : d ∈ rdiv Z b) : d=1 := by
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    by_contra he
    obtain ⟨p,hp,ha⟩ := Nat.exists_prime_and_dvd he
    exact hn ⟨p,hp,ha.trans (Nat.mem_divisors.mp hd).1,hr p hp ha⟩
  exact card_le_one.mpr fun a ha d hd => (h a ha).trans (h d hd).symm

theorem rdiv_step (Z : ℕ) (hp : p.Prime) (ha : 0 < a) :
    (rdiv Z (p*a)).card ≤ 2*(rdiv Z a).card := by
  have h : rdiv Z (p*a) ⊆ rdiv Z a ∪ (rdiv Z a).image (p*·) := by
    intro d hd
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    rw [← div_union hp ha] at hd
    rcases mem_union.mp hd with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hr⟩)
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(rough_mul.mp hr).2⟩,rfl⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (by
    rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

theorem rdiv_card (hz : 1 < Z) (hb : 0 < b) (h : b ≤ Z^k) :
    (rdiv Z b).card ≤ 2^k := by
  induction k generalizing b with
  | zero =>
    have : b = 1 := by rw [pow_zero] at h; omega
    exact (card_le_card (show rdiv Z b ⊆ b.divisors from filter_subset ..)).trans (by simp [this])
  | succ k ih =>
    by_cases he : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Z < p
    · obtain ⟨p,hp,⟨a,rfl⟩,ht⟩ := he
      have ha := Nat.pos_of_mul_pos_left hb
      have hl : a ≤ Z^k := by
        rw [pow_succ'] at h
        exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right a ht.le).trans h) (by omega)
      rw [pow_succ']
      exact (rdiv_step Z hp ha).trans (Nat.mul_le_mul_left 2 (ih ha hl))
    · exact (rdiv_single he).trans (Nat.one_le_pow _ _ (by decide))


def restrict (Z : ℕ) (f : ℕ → ℚ) (d : ℕ) := if Rough Z d then f d else 0

theorem partial_restrict (Z : ℕ) (w : Weight) (hp : p.Prime) (k : ℕ) :
    partialSum (restrict Z w.val) p k = if Z < p then partialSum w.val p k else 1 := by
  induction k with
  | zero => simp [partialSum,restrict,rough_one,w.unit]
  | succ k ih =>
    unfold partialSum at *
    rw [sum_range_succ,ih,restrict,sum_range_succ (n:=k+1)]
    simp only [rough_pow hp]
    split <;> simp

def roughWeight (Z : ℕ) (w : Weight) : Weight where
  val := restrict Z w.val
  unit := by simp [restrict,rough_one,w.unit]
  mul := by
    intro a b h
    simp only [restrict,rough_mul,w.mul h]
    split_ifs <;> simp_all
  lower := by
    intro p hp k
    rw [partial_restrict Z w hp]
    split
    · exact w.lower hp k
    · exact ⟨by norm_num,sub_le_self _ (by positivity)⟩
  minor := by
    intro p hp k
    rw [partial_restrict Z w hp]
    split
    · exact w.minor hp k
    · exact ⟨(w.minor hp k).1,sub_le_self _ (by positivity)⟩
  major := by
    intro p hp hs T
    apply le_trans _ (w.major hp hs T)
    refine sum_le_sum fun k _ => ?_
    unfold restrict
    split <;> simp

theorem selected_rough (Z j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t with Rough Z d, center n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  refine ⟨t,ht,hs,fun n => ?_⟩
  have hv (c : ℕ) : 1 ≤ 2^(120*j+1) * ∑ d ∈ t with Rough Z d, single c n d := by
    rw [sum_filter]
    exact h (roughWeight Z (signedWeight c n))
  have he : 2 * (∑ d ∈ t with Rough Z d, center n d) =
      (∑ d ∈ t with Rough Z d, single 1 n d) + ∑ d ∈ t with Rough Z d, single 2 n d := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => center_eq ..
  linarith only [hv 1,hv 2,congrArg (fun x : ℚ => 2^(120*j+1)*x) he]


def valAt (m d : ℕ) : ℚ := if d^2 < m then bias d else 0
def whole (Z b : ℕ) := ∑ d ∈ rdiv Z b, valAt b d
def high (Z : ℕ) (T : Finset ℕ) (b : ℕ) := ∑ d ∈ rdiv Z b \ T, valAt b d

theorem whole_abs (hz : 1 < Z) (hb : 0 < b) (h : b ≤ Z^k) :
    |whole Z b| ≤ 2^k := by
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (d : ℕ) (_ : d ∈ rdiv Z b) : |valAt b d| ≤ 1 := by
    unfold valAt bias
    split_ifs <;> norm_num
  apply le_trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast rdiv_card hz hb h

theorem whole_eq (hn : (2*H)^4 ≤ n) (hi : i ∈ candidates n H (primesTo Z)) :
    whole Z (Sift.residual n i) = (low (res n (point n i)):ℚ) := by
  let b := Sift.residual n i
  have he : rdiv Z b = b.divisors := by
    apply filter_true_of_mem
    exact fun d hd p hp h => large_prime hn hi hp (h.trans (Nat.mem_divisors.mp hd).1)
  change (∑ d ∈ rdiv Z b, valAt b d) = (low b:ℚ)
  rw [he,low,Int.cast_sum]
  exact sum_congr rfl fun _ _ => by simp [valAt]

theorem whole_total (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ candidates n H (primesTo Z), whole Z (Sift.residual n i) ≤ 1 := by
  let S := candidates n H (primesTo Z)
  have hel : ∀ x ∈ S.image (point n), eligible n x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact phase_spec hn (mem_range.mp (mem_filter.mp hi).1)
  have he := low_total hf hel
  rw [sum_image (by intro i _ l _ e; unfold point at e; omega)] at he
  rw [sum_congr rfl (fun i hi => whole_eq hn hi),← Int.cast_sum]
  exact_mod_cast he

end
end Bilinear


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

theorem line_error (H : ℕ) (hr : r < m) :
    |((line H m r).card:ℚ) - H/(m:ℚ)| ≤ 1 := by
  have h := filter_class (f:=blocked 0) (S:=∅) (a:=0) (m:=2) (H:=H) hr
  simp [survivors] at h
  rw [show (line H m r).card = len m H r from h]
  exact len_error (by omega)

theorem line_joint (H n : ℕ) (hd : d%2=1) (hm : d.Coprime m)
    (hr : r < m) (ha : a < d) :
    |(#{i ∈ line H m r | point n i%d=a}:ℚ) - H/↑(d*m:ℕ)| ≤ 1 := by
  obtain ⟨t,ht,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)) ha
  let k := Nat.chineseRemainder hm t r
  have hk : k.val < d*m := Nat.chineseRemainder_lt_mul hm t r (by omega) (by omega)
  have hw : (line H m r).filter (fun i => point n i%d=a) = line H (d*m) k := by
    ext i
    have hv : i%(d*m) = k.val ↔ i ≡ k.val [MOD d*m] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hk]
    have hg : k.val%d = t := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht] using k.property.1
    have hh : k.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using k.property.2
    unfold line
    rw [mem_filter,mem_filter,mem_filter,show point n i%d=a ↔ i%d=t from he i,
      hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
    simp only [Nat.ModEq,hg,hh]
    tauto
  rw [hw]
  exact line_error H hk

theorem line_block (H n : ℕ) (hd : d%2=1) (hm : d.Coprime m) (hr : r < m) :
    |(#{i ∈ line H m r | point n i%d ∈ blocked n d}:ℚ) -
      (blocked n d).card * ((H:ℚ)/↑(d*m:ℕ))| ≤ (blocked n d).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (a : ℕ) : ℚ := #{i ∈ line H m r | point n i%d=a}
  have he : |∑ a ∈ blocked n d, (C a - H/↑(d*m:ℕ))| ≤ ∑ _a ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ ha =>
      line_joint H n hd hm hr (mem_range.mp (mem_filter.mp ha).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


def localScore (n i d : ℕ) := if d ∣ Sift.residual n i then valAt (Sift.residual n i) d else 0

theorem split_whole (Z n i : ℕ) (T : Finset ℕ) :
    whole Z (Sift.residual n i) = high Z T (Sift.residual n i) +
      ∑ d ∈ T with Rough Z d, localScore n i d := by
  let b := Sift.residual n i
  have hs : ((T.filter (Rough Z)).filter (· ∣ b)) ⊆ rdiv Z b := by
    intro d hd
    obtain ⟨ht,hb⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb,(SplitSieve.res_pos ..).ne'⟩,(mem_filter.mp ht).2⟩
  have he : rdiv Z b \ (T.filter (Rough Z)).filter (· ∣ b) = rdiv Z b \ T := by
    ext d
    simp only [rdiv,mem_sdiff,mem_filter,Nat.mem_divisors]
    tauto
  have hu := sum_sdiff hs (f:=valAt b)
  rw [he] at hu
  unfold localScore
  rw [← sum_filter]
  exact hu.symm

theorem score_eq (hd : 0 < d) (hl : 8*(point n i)^4+d^2 ≤ 8*n) :
    localScore n i d = if point n i%d ∈ blocked n d then (bias d:ℚ) else 0 := by
  have h : d^2 < Sift.residual n i := by unfold Sift.residual; unfold point at hl; omega
  have he : d ∣ Sift.residual n i ↔ point n i%d ∈ blocked n d := by
    have hm : point n i%d ≡ point n i [MOD d] := Nat.mod_mod ..
    have ht : point n i%d ∈ blocked n d ↔ 8*(point n i)^4 ≡ 8*n+1 [MOD d] :=
      ⟨fun h => ((hm.pow 4).mul_left 8).symm.trans (mem_filter.mp h).2,blocked_of_mod hd⟩
    rw [ht,Nat.modEq_iff_dvd' (by omega)]
    unfold Sift.residual
    unfold point at *
    rw [show 8*n+1-8*(phase n+2*i)^4=8*(n-(phase n+2*i)^4)+1 by omega]
  simp only [localScore,valAt,if_pos h,he]

theorem line_value (hd : 0 < d) (hm : d.Coprime m) (hr : r < m)
    (hl : ∀ i < H, 8*(point n i)^4+d^2 ≤ 8*n) :
    |(∑ i ∈ line H m r, localScore n i d) - H/(m:ℚ)*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  rw [sum_congr rfl (fun i (hi : i ∈ line H m r) => score_eq hd (hl i (mem_range.mp (mem_filter.mp hi).1))),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (bias d:ℚ)]
  unfold center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)/m*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/↑(d*m:ℕ))) by rw [Nat.cast_mul]; ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (line_block H n ho hm hr) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]


def mainTerm (Z n : ℕ) (T : Finset ℕ) := ∑ d ∈ T with Rough Z d, center n d

theorem line_main {T : Finset ℕ} {R : ℕ} (hm : smooth Z m) (hr : r < m)
    (ht : T ⊆ Icc 1 R) (hj : R ≤ cutoff j)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n) :
    |(∑ i ∈ line H m r, (whole Z (Sift.residual n i) - high Z T (Sift.residual n i))) -
      H/(m:ℚ)*mainTerm Z n T| ≤ R * 2^(240*j) := by
  simp_rw [split_whole Z n _ T,add_sub_cancel_left]
  rw [sum_comm,mainTerm,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ((filter_subset (Rough Z) T).trans ht) hj)
  refine sum_le_sum fun d hd => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  obtain ⟨hp,hq⟩ := mem_Icc.mp (ht ha)
  exact line_value hp (rough_coprime hb hm) hr fun i hi =>
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left hq 2) _) (hl i hi)

end
end Bilinear


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

variable {T : Finset ℕ} {R : ℕ} {c u E : ℚ}

def osc (n Z : ℕ) (c : ℚ) (i : ℕ) :=
  whole Z (Sift.residual n i)/c - 1

def tailFun (n Z : ℕ) (T : Finset ℕ) (i : ℕ) := high Z T (Sift.residual n i)

theorem inv_small (hu : 0 < u) (hc : 1 ≤ u*c) : 0 < c ∧ 1/c ≤ u := by
  have ht : 0 < c := pos_of_mul_pos_right (zero_lt_one.trans_le hc) hu.le
  exact ⟨ht,(div_le_iff₀ ht).mpr hc⟩

theorem osc_abs (hz : 1 < Z) (hy : 8*n+1 ≤ Z^k)
    (hu : 1 ≤ u) (hc : 1 ≤ u*c) (i : ℕ) : |osc n Z c i| ≤ 2*2^k*u := by
  obtain ⟨hp,hv⟩ := inv_small (zero_lt_one.trans_le hu) hc
  have h := whole_abs hz (SplitSieve.res_pos n i)
    (by unfold Sift.residual; omega : Sift.residual n i ≤ Z^k)
  apply le_trans (abs_sub ..)
  rw [abs_div,abs_one,abs_of_pos hp,div_eq_mul_one_div]
  have hm := mul_le_mul h hv (by positivity) (by positivity)
  linarith only [hm,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=k)) hu]

theorem osc_total (hu : 0 < u) (hc : 1 ≤ u*c)
    (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ candidates n H (primesTo Z), osc n Z c i ≤
      u - (candidates n H (primesTo Z)).card := by
  obtain ⟨hp,hv⟩ := inv_small hu hc
  rw [show (∑ i ∈ candidates n H (primesTo Z), osc n Z c i) =
      (∑ i ∈ candidates n H (primesTo Z), whole Z (Sift.residual n i))/c -
      (candidates n H (primesTo Z)).card by
        simp only [osc,sum_sub_distrib,sum_div,sum_const,nsmul_eq_mul,mul_one]]
  exact sub_le_sub ((div_le_div_of_nonneg_right (whole_total hn hf Z) hp.le).trans hv) le_rfl

theorem osc_row (hu : 1 ≤ u) (hc : 1 ≤ u*c)
    (hm : smooth Z m) (hr : r < m)
    (ht : T ⊆ Icc 1 R) (hj : R ≤ cutoff j)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (h₁ : 1 ≤ A*(H/(m:ℚ))) (h₂ : R*2^(240*j) ≤ A*(H/(m:ℚ)))
    (h₃ : |∑ i ∈ line H m r, tailFun n Z T i| ≤ (H/(m:ℚ))*A)
    (he : c = mainTerm Z n T) :
    |∑ i ∈ line H m r, osc n Z c i| ≤ H/(m:ℚ)*(3*A*u) := by
  subst c
  obtain ⟨hp,hv⟩ := inv_small (zero_lt_one.trans_le hu) hc
  have h := line_main hm hr ht hj hl
  rw [sum_sub_distrib] at h
  unfold tailFun at h₃
  have hi : |(∑ i ∈ line H m r, whole Z (Sift.residual n i)) -
      H/(m:ℚ)*mainTerm Z n T| ≤ 2*(A*(H/(m:ℚ))) := by
    rw [abs_le] at h h₃ ⊢
    constructor <;> linarith only [h,h₃,h₂]
  have hv' := mul_le_mul hi hv (by positivity) (by linarith)
  rw [← div_eq_mul_one_div,← abs_of_pos hp,← abs_div,abs_of_pos hp] at hv'
  rw [sub_div,mul_div_cancel_right₀ _ hp.ne'] at hv'
  unfold osc
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one]
  have hi' := line_error H hr
  rw [abs_le] at hv' hi' ⊢
  constructor <;> linarith only [hv',hi',one_le_mul_of_one_le_of_one_le h₁ hu]


theorem flat_osc {a : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ u*mainTerm (cutoff j) n T)
    (ht : T ⊆ Icc 1 R) (hR : 0 < R) (hj : R ≤ cutoff a)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (hE : 0 < E) (htot : E*(cutoff j:ℚ)^L*(R*2^(240*a)) ≤ H)
    (hf : flat H (cutoff j) L (tailFun n (cutoff j) T) (1/E)) :
    flat H (cutoff j) L (osc n (cutoff j) (mainTerm (cutoff j) n T)) (3*(1/E)*u) := by
  intro m hm hs r hr
  have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (m:ℚ) ≤ (cutoff j:ℚ)^L := by exact_mod_cast hm
  have hb : (R:ℚ)*2^(240*a) ≤ 1/E*(H/(m:ℚ)) := by
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hE.le)
      (show 0 ≤ (R:ℚ)*2^(240*a) by positivity)).trans htot
    rw [div_mul_div_comm,one_mul,le_div_iff₀ (by positivity)]
    rwa [mul_comm _ (E*m)]
  have ha := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hR : (1:ℚ) ≤ R) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=240*a))
  exact osc_row hu hc hs hr ht hj hl (ha.trans hb) hb (hf m hm hs r hr) rfl

theorem envelope_upper {w : ℚ} (hu : 1 ≤ u) (hw : 1 ≤ w)
    (he : 48*u*w^2 ≤ E) (hq : 0 < Q)
    (hq' : 64*(2:ℚ)^k*u*w*w^Q ≤ (Q:ℚ)^L) :
    8*w*envelope (3*(1/E)*u) (2*2^k*u) Q L w ≤ 1 := by
  have hw' := zero_lt_one.trans_le hw
  have hu' := zero_lt_one.trans_le hu
  have hp : 0 < E := lt_of_lt_of_le (by positivity) he
  have h₁ : 8*w*(3*(1/E)*u*w) ≤ 1/2 := by
    field_simp
    linarith only [he]
  have h₂ : 8*w*(2*(2*2^k*u)*w^Q/(Q:ℚ)^L) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hq']
  unfold envelope
  linarith only [h₁,h₂]


theorem solve_flat {a : ℕ}
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ (cutoff j)^k)
    (ht : T ⊆ Icc 1 R) (hR : 0 < R) (hj : R ≤ cutoff a)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n)
    (hu : 1 ≤ u) (hc : 1 ≤ u*mainTerm (cutoff j) n T)
    (h₁ : (cutoff j)^498 ≤ H) (h₂ : (cutoff j)^L ≤ H)
    (h₃ : 8*u*2^(120*j) ≤ H)
    (he : 48*u*((2:ℚ)^(120*j))^2 ≤ E)
    (hq : 0 < Q) (hq' : 64*(2:ℚ)^k*u*2^(120*j)*(2^(120*j))^Q ≤ (Q:ℚ)^L)
    (htot : E*(cutoff j:ℚ)^L*(R*2^(240*a)) ≤ H)
    (hf : flat H (cutoff j) L (tailFun n (cutoff j) T) (1/E)) : GoalAt n := by
  by_contra hn'
  have hw : 1 ≤ (2:ℚ)^(120*j) := one_le_pow₀ (by norm_num)
  have hu' := zero_lt_one.trans_le hu
  have hE : 0 < E := lt_of_lt_of_le (by positivity) he
  have hg := flat_osc hu hc ht hR hj hl hE htot hf
  have hs := sieve_flat (by positivity) (by positivity) hq h₂
    (fun i _ => osc_abs (cutoff_le j) hy hu hc i) hg n
  have hh := mul_le_mul_of_nonneg_left (envelope_upper hu hw he hq hq')
    (Nat.cast_nonneg (α:=ℚ) H)
  have hi := mul_le_mul_of_nonneg_left
    ((abs_le.mp hs).1.trans (osc_total hu' hc hn hn' (cutoff j)))
    (show 0 ≤ (2:ℚ)^(120*j) by positivity)
  have hm : (H:ℚ) ≤ 2*2^(120*j)*(candidates n H (primesTo (cutoff j))).card :=
    by exact_mod_cast many_rough n j h₁
  have hp := lt_of_lt_of_le (show 0 < 8*u*2^(120*j) by positivity) h₃
  linarith only [hp,h₃,hh,hi,hm]

end
end Bilinear


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def middleCut (j : ℕ) := cutoff (2*j)
def length (j : ℕ) := (middleCut j)^140000
def start (j : ℕ) := (4*length j)^4
def depth (j : ℕ) := 10000*2^j
def orderCap (j : ℕ) := 2300000*2^j
def saving (j : ℕ) : ℚ := 2^(800*j+10)

theorem mid_eq (j : ℕ) : middleCut j = (cutoff j)^(2^j) := by
  unfold middleCut cutoff
  rw [two_mul,pow_add,← pow_mul]

theorem mid_large (j : ℕ) : 1 < middleCut j := cutoff_le _

theorem mid_step (j : ℕ) : middleCut (j+1) = (middleCut j)^4 := by
  unfold middleCut cutoff
  rw [Nat.mul_succ,pow_add,← pow_mul]
  rfl

theorem len_pos (j : ℕ) : 0 < length j := pow_pos (by have := mid_large j; omega) _

theorem depth_eq (j : ℕ) : (cutoff j)^(depth j) = (middleCut j)^10000 := by
  rw [mid_eq,← pow_mul,depth,mul_comm 10000]

theorem cap_eq (j : ℕ) : (cutoff j)^(orderCap j) = (middleCut j)^2300000 := by
  rw [mid_eq,← pow_mul,orderCap,mul_comm 2300000]

theorem len_fit (j : ℕ) :
    (cutoff j)^498 ≤ length j ∧ (cutoff j)^(depth j) ≤ length j := by
  have hh : (cutoff j)^(depth j) ≤ length j := by
    rw [depth_eq,length]
    exact Nat.pow_le_pow_right (by have := mid_large j; omega) (by decide)
  have hi : 498 ≤ depth j := by unfold depth; have := Nat.one_le_pow j 2 (by decide); omega
  exact ⟨(Nat.pow_le_pow_right (by have := cutoff_le j; omega) hi).trans hh,hh⟩

theorem start_large (j : ℕ) : j ≤ start j := by
  have h : j < 2^j := Nat.lt_two_pow_self
  have h₁ : 2^j ≤ cutoff j := Nat.pow_le_pow_right (by decide) h.le
  have h₂ : cutoff j ≤ length j :=
    (Nat.le_self_pow (by decide : 498 ≠ 0) _).trans (len_fit j).1
  exact (by omega : j ≤ 4*length j).trans (Nat.le_self_pow (by decide) _)

theorem choose_j (hn : start 1024 ≤ n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) :=
  greedy_step start start_large hn


theorem bound_cap (hh : n < start (j+1)) : 8*n+1 ≤ (cutoff j)^(orderCap j) := by
  rw [cap_eq]
  have h₁ : 8*n+1 ≤ 2048 * (middleCut j)^2240000 := by
    have ht : n < 256*(middleCut j)^2240000 := by
      rw [start,length,mid_step,mul_pow,← pow_mul,← pow_mul] at hh
      exact hh
    exact (show ∀ a b : ℕ, a < 256*b → 8*a+1 ≤ 2048*b by intros; omega) _ _ ht
  have he : 2048 ≤ (middleCut j)^60000 := by
    have hm := mid_large j
    apply le_trans (b:=2^11) (by decide)
    exact (Nat.pow_le_pow_left hm 11).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact h₁.trans ((Nat.mul_le_mul_right _ he).trans_eq (by rw [← pow_add]))

theorem size_aux (hn : (4*H)^4 ≤ n) (hR : R ≤ H) (hH : 0 < H) (hi : i < H) :
    8*(point n i)^4+R^2 ≤ 8*n := by
  have ht : point n i < 2*H := by unfold point phase; split <;> omega
  have h₁ := Nat.pow_le_pow_left ht.le 4
  have h₂ := (Nat.pow_le_pow_left hR 2).trans (Nat.pow_le_pow_right hH (by decide : 2 ≤ 4))
  rw [mul_pow] at hn h₁
  norm_num at hn h₁
  omega

theorem start_fit (hn : start j ≤ n) :
    (2*length j)^4 ≤ n ∧
      ∀ i < length j, 8*(point n i)^4+((middleCut j)^65260)^2 ≤ 8*n := by
  have he : (middleCut j)^65260 ≤ length j :=
    Nat.pow_le_pow_right (by have := mid_large j; omega) (by decide)
  exact ⟨(Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) 4).trans hn,
    fun _ hi => size_aux hn he (len_pos j) hi⟩

theorem fit_small (j : ℕ) :
    8*(2:ℚ)^(120*(2*j)+1)*2^(120*j) ≤ length j := by
  have ht : 8*2^(120*(2*j)+1)*2^(120*j) ≤ length j := by
    have hx : 2*j < 2^(2*j) := Nat.lt_two_pow_self
    unfold length middleCut cutoff
    rw [show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast ht

theorem fit_E (j : ℕ) :
    48*(2:ℚ)^(120*(2*j)+1)*(2^(120*j))^2 ≤ saving j := by
  unfold saving
  have ht : (48:ℚ) ≤ 2^6 := by norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (by positivity))
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)


set_option maxRecDepth 8192 in
set_option exponentiation.threshold 256 in
theorem Q_small (hj : 1024 ≤ j) : j*2^500 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show (1024:ℕ) = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ j hj ih =>
    rw [pow_succ,add_mul,one_mul]
    have ht : 2^500 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem fit_Q (hj : 1024 ≤ j) :
    64*(2:ℚ)^(orderCap j)*2^(120*(2*j)+1)*2^(120*j)*(2^(120*j))^(2^500:ℕ) ≤
      ((↑(2^500:ℕ)):ℚ)^(depth j) := by
  have ht := Q_small hj
  have hu : j < 2^j := Nat.lt_two_pow_self
  rw [Nat.cast_pow,Nat.cast_ofNat,show (64:ℚ) = 2^6 by norm_num,
    ← pow_mul _ _ (2^500:ℕ),← pow_mul _ 500,← pow_add,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold orderCap depth
  rw [Nat.mul_assoc 120 j]
  omega

theorem fit_total (j : ℕ) :
    saving j*(cutoff j:ℚ)^(depth j)*
        ((↑((middleCut j)^65260:ℕ)):ℚ)*2^(240*(2*j+16)) ≤ length j := by
  have ht : 2^(800*j+10)*(cutoff j)^(depth j)*(middleCut j)^65260*2^(240*(2*j+16)) ≤
      length j := by
    rw [depth_eq,length]
    have hx : 2*j < 2^(2*j) := Nat.lt_two_pow_self
    unfold middleCut cutoff
    rw [← pow_mul _ _ 10000,← pow_mul _ _ 65260,← pow_mul _ _ 140000,
      ← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold saving
  exact_mod_cast ht

theorem solve_bilinear (hj : 1024 ≤ j) (hn : start j ≤ n) (hy : n < start (j+1))
    {T : Finset ℕ} (ht : T ⊆ Icc 1 ((middleCut j)^65260))
    (hc : 1 ≤ (2:ℚ)^(120*(2*j)+1)*mainTerm (cutoff j) n T)
    (hf : flat (length j) (cutoff j) (depth j) (tailFun n (cutoff j) T) (1/saving j)) :
    GoalAt n := by
  have hh := len_fit j
  apply solve_flat (start_fit hn).1 (bound_cap hy) ht
    (pow_pos (by have := mid_large j; omega) _) (cut_sixteen (2*j)) (start_fit hn).2
    (one_le_pow₀ (by norm_num)) hc hh.1 hh.2 (fit_small j) (fit_E j)
    (pow_pos (by decide) 500) (fit_Q hj) _ hf
  rw [← mul_assoc]
  exact fit_total j

end
end Bilinear


namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def ShortList (j : ℕ) (T : Finset ℕ) : Prop :=
  Icc 1 (middleCut j) ⊆ T ∧ T ⊆ Icc 1 ((middleCut j)^65260) ∧
    ∀ n, 1 ≤ (2:ℚ)^(120*(2*j)+1)*mainTerm (cutoff j) n T

theorem exists_short (j : ℕ) : ∃ T, ShortList j T := selected_rough (cutoff j) (2*j)

theorem raw_failure (hn : start 1024 ≤ n) (hf : ¬GoalAt n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) ∧
      ∀ T, ShortList j T →
      ∃ m ≤ (middleCut j)^10000, smooth (cutoff j) m ∧ ∃ r < m,
        (length j:ℚ)/m*(1/saving j) <
          |∑ i ∈ line (length j) m r, tailFun n (cutoff j) T i| := by
  obtain ⟨j,hj,hl,hu⟩ := choose_j hn
  refine ⟨j,hj,hl,hu,?_⟩
  intro T ht
  have hh : ¬ flat (length j) (cutoff j) (depth j) (tailFun n (cutoff j) T) (1/saving j) :=
    fun h => hf (solve_bilinear hj hl hu ht.2.1 (ht.2.2 n) h)
  unfold flat at hh
  rw [depth_eq] at hh
  push Not at hh
  exact hh

def longSet (j : ℕ) (T : Finset ℕ) (n : ℕ) :=
  {d ∈ Ioc (middleCut j) (8*n).sqrt | d ∉ T ∧ Rough (cutoff j) d}

theorem long_spec {T : Finset ℕ} (ht : ShortList j T) (n i : ℕ) :
    tailFun n (cutoff j) T i =
    ∑ d ∈ longSet j T n,
      if d ∣ Sift.residual n i ∧ d^2 < Sift.residual n i then (bias d:ℚ) else 0 := by
  let b := Sift.residual n i
  have hp : b ≠ 0 := (SplitSieve.res_pos ..).ne'
  have he : ((rdiv (cutoff j) b \ T).filter (fun d => d^2 < b)) =
      ((longSet j T n).filter (fun d => d ∣ b ∧ d^2 < b)) := by
    ext d
    simp only [mem_filter,mem_sdiff,rdiv,Nat.mem_divisors,longSet,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨hd,hb⟩,hr⟩,ho⟩,hs⟩
      have hl := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hb)
      have ht' : middleCut j < d := lt_of_not_ge fun h => ho (ht.1 (mem_Icc.mpr ⟨hl,h⟩))
      have hu : d ≤ (8*n).sqrt := by
        apply Nat.le_sqrt.mpr
        unfold b Sift.residual at hs
        rw [← sq]
        omega
      exact ⟨⟨⟨ht',hu⟩,ho,hr⟩,hd,hs⟩
    · rintro ⟨⟨_,ho,hr⟩,hd,hs⟩
      exact ⟨⟨⟨⟨hd,hp⟩,hr⟩,ho⟩,hs⟩
  unfold tailFun high valAt
  rw [← sum_filter,← sum_filter]
  exact sum_congr he fun _ _ => rfl


def visits (n H m r d : ℕ) :=
  #{i ∈ line H m r | d ∣ Sift.residual n i ∧ d^2 < Sift.residual n i}

def countSign (j : ℕ) (T : Finset ℕ) (n m r : ℕ) :=
  ∑ d ∈ longSet j T n, (bias d:ℚ)*visits n (length j) m r d

theorem countSign_eq {T : Finset ℕ} (ht : ShortList j T) (n m r : ℕ) :
    countSign j T n m r = ∑ i ∈ line (length j) m r, tailFun n (cutoff j) T i := by
  simp_rw [long_spec ht n]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,visits]

theorem large_signed (hn : start 1024 ≤ n) (hf : ¬GoalAt n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) ∧
      ∀ T, ShortList j T → ∃ m ≤ (middleCut j)^10000, smooth (cutoff j) m ∧
        (∀ d ∈ longSet j T n, middleCut j < d ∧ Rough (cutoff j) d ∧ d.Coprime m) ∧
        ∃ r < m, (length j:ℚ) < m * saving j * |countSign j T n m r| := by
  obtain ⟨j,hj,hl,hu,h⟩ := raw_failure hn hf
  refine ⟨j,hj,hl,hu,fun T ht => ?_⟩
  obtain ⟨m,hm,hs,r,hr,he⟩ := h T ht
  refine ⟨m,hm,hs,fun d hd => ?_,r,hr,?_⟩
  · obtain ⟨ht,_,ha⟩ := mem_filter.mp hd
    exact ⟨(mem_Ioc.mp ht).1,ha,rough_coprime ha hs⟩
  · have hp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
    have ht' : 0 < saving j := by unfold saving; positivity
    rw [countSign_eq ht]
    rw [div_mul_div_comm,mul_one,div_lt_iff₀ (by positivity),mul_comm _ ((m:ℚ)*saving j)] at he
    exact he

end
end Bilinear


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def ps (Z X : ℕ) := (Ioc Z X).filter Nat.Prime

def Valid (Z X : ℕ) (a : ℕ → ℝ) := ∀ p ∈ ps Z X,
  |a p| ≤ 4/p ∧ -(if p%4=3 then g p else 0) ≤ a p

def w (a : ℕ → ℝ) (d : Finset ℕ) := ∏ p ∈ d, a p
def V (P : Finset ℕ) (a : ℕ → ℝ) := ∑ d ∈ P.powerset, |w a d|
def part (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ P.powerset, w a d * cut t (height d)
def area (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ P.powerset, w a d * ramp t d

theorem mem_ps : p ∈ ps Z X ↔ Z < p ∧ p ≤ X ∧ p.Prime := by
  simp only [ps,mem_filter,mem_Ioc,and_assoc]

theorem height_nn (hs : ∀ p ∈ P, 0 < p) (hd : d ∈ P.powerset) :
    0 ≤ height d :=
  sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast hs p (mem_powerset.mp hd hp))

theorem V_nn (P : Finset ℕ) (a : ℕ → ℝ) : 0 ≤ V P a := sum_nonneg fun _ _ => abs_nonneg _

theorem part_neg (hs : ∀ p ∈ P, 0 < p) (a : ℕ → ℝ) (ht : t < 0) :
    part P a t = 0 := by
  refine sum_eq_zero fun d hd => ?_
  rw [cut,if_neg (not_le.mpr (ht.trans_le (height_nn hs hd))),mul_zero]

theorem ps_pos (p : ℕ) (hp : p ∈ ps Z X) : 0 < p := (mem_ps.mp hp).2.2.pos

theorem part_start (hz : 0 < Z) (a : ℕ → ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.log Z) :
    part (ps Z X) a t = 1 := by
  unfold part
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [w,height,cut,ht]
  intro d hd he
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  have ha : Real.log Z < Real.log p :=
    Real.log_lt_log (by exact_mod_cast hz) (by exact_mod_cast (mem_ps.mp (mem_powerset.mp hd hp)).1)
  have hb : Real.log p ≤ height d := single_le_sum
    (fun q hq => Real.log_nonneg (by exact_mod_cast ps_pos q (mem_powerset.mp hd hq))) hp
  rw [cut,if_neg (by linarith),mul_zero]


theorem log_first (hx : 0 < X) (ha : Valid Z X a) :
    ∑ p ∈ ps Z X, |a p| * Real.log p ≤ 4*(Real.log X+7) := by
  have hs : ps Z X ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨ps_pos p hp,(mem_ps.mp hp).2.1⟩
  have hm : ∑ p ∈ ps Z X, Λ p / p ≤ Real.log X+7 := by
    apply le_trans _ (mertens_le hx)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [vonMangoldt_apply_prime (mem_ps.mp hp).2.2]
  have he := mul_le_mul_of_nonneg_right (ha p hp).1
    (Real.log_nonneg (by exact_mod_cast ps_pos p hp : (1:ℝ) ≤ p))
  exact he.trans_eq (by ring)

theorem log_second (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a) :
    ∑ p ∈ ps Z X, |a p|^2 * Real.log p ≤ 16*(Real.log X+7)/Z := by
  have he := mul_le_mul_of_nonneg_left (log_first hx ha) (by positivity : (0:ℝ) ≤ 4/Z)
  apply le_trans _ (he.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sq,← mul_assoc]
  have hl : |a p| ≤ 4/Z := (ha p hp).1.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by exact_mod_cast (mem_ps.mp hp).1.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    (Real.log_nonneg (by exact_mod_cast ps_pos p hp))

theorem V_le (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X) (ha : Valid Z X a) :
    V (ps Z X) a ≤ Real.exp (4*(Real.log X+7)/Real.log Z) := by
  have he : ∑ p ∈ ps Z X, |a p| ≤ 4*(Real.log X+7)/Real.log Z := by
    rw [le_div_iff₀ hl,sum_mul]
    apply le_trans _ (log_first hx ha)
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast (mem_ps.mp hp).1.le))
      (abs_nonneg _)
  apply le_trans _ (Real.exp_le_exp.mpr he)
  rw [Real.exp_sum]
  have hv : V (ps Z X) a = ∏ p ∈ ps Z X, (1+|a p|) := by
    simp only [V,w,abs_prod,prod_one_add]
  rw [hv]
  apply prod_le_prod (by intros; positivity)
  intro p _
  linarith [Real.add_one_le_exp |a p|]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

theorem remove (hp : p ∈ P) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    ∑ d ∈ P.powerset, w a d * f d =
      ∑ d ∈ (P.erase p).powerset, w a d * (f d + a p * f (insert p d)) := by
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p P),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => (notMem_erase p _) (mem_powerset.mp hd h)
  rw [w,w,prod_insert he]
  ring

theorem recursion (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    t * part P a t - area P a t =
      ∑ p ∈ P, a p * Real.log p * part (P.erase p) a (t-Real.log p) := by
  let L (p : ℕ) (d : Finset ℕ) :=
    if p ∈ d then Real.log p * cut t (height d) else 0
  have he (d : Finset ℕ) (hd : d ∈ P.powerset) :
      t*(w a d * cut t (height d)) - w a d*ramp t d = ∑ p ∈ P, w a d * L p d := by
    unfold L
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hd),← sum_mul]
    change _ = w a d * (height d * cut t (height d))
    by_cases h : height d ≤ t
    · rw [cut,if_pos h,ramp,max_eq_left (by linarith)]; ring
    · rw [cut,if_neg h,ramp,max_eq_right (by linarith)]; ring
  rw [part,area,mul_sum,← sum_sub_distrib,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [remove hp a (L p),part,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h : p ∉ d := fun h => (notMem_erase p _) (mem_powerset.mp hd h)
  simp only [L,h,if_false,mem_insert_self,if_true,height,sum_insert h,cut,le_sub_iff_add_le']
  ring

theorem part_error (hp : p ∈ P) (a : ℕ → ℝ) (v : ℝ) :
    |part P a v - part (P.erase p) a v| ≤ |a p| * V P a := by
  have hv : V (P.erase p) a ≤ V P a :=
    sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..))
      fun _ _ _ => abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  rw [part,part,remove hp,← sum_sub_distrib,V,mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,add_sub_cancel_left,abs_mul,abs_mul]
  unfold cut
  split
  · simp [mul_comm]
  · simp; positivity


def redTerm (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ p ∈ P with p%4=3, g p * Real.log p * part P a (t-Real.log p)

theorem worst (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a)
    (hh : ∀ v, 0 ≤ v → v ≤ t - Real.log Z → 0 ≤ part (ps Z X) a v) :
    area (ps Z X) a t - redTerm (ps Z X) a t -
        16*(Real.log X+7)/Z*V (ps Z X) a ≤ t*part (ps Z X) a t := by
  let P := ps Z X
  have hl (p : ℕ) (hp : p ∈ P) :
      -(if p%4=3 then g p*Real.log p*part P a (t-Real.log p) else 0) -
        |a p|^2*Real.log p*V P a ≤
          a p*Real.log p*part (P.erase p) a (t-Real.log p) := by
    have ht := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z)
      (by exact_mod_cast (mem_ps.mp hp).1.le : (Z:ℝ) ≤ p)
    have hp' : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ps_pos p hp)
    have he : 0 ≤ part P a (t-Real.log p) := by
      rcases le_or_gt 0 (t-Real.log p) with h|h
      · exact hh _ h (by linarith)
      · rw [part_neg ps_pos a h]
    have h₁ := mul_le_mul_of_nonneg_right (ha p hp).2 (mul_nonneg hp' he)
    have h₂ := mul_le_mul_of_nonneg_left (part_error hp a (t-Real.log p))
      (show 0 ≤ |a p| * Real.log p from mul_nonneg (abs_nonneg _) hp')
    have h₃ := le_abs_self (a p*Real.log p *
      (part P a (t-Real.log p) - part (P.erase p) a (t-Real.log p)))
    rw [abs_mul,abs_mul,abs_of_nonneg hp'] at h₃
    change -(if p%4=3 then g p else 0) * _ ≤ a p * (Real.log p * part P a (t-Real.log p)) at h₁
    split_ifs at h₁ ⊢ <;> linarith only [h₁,h₂,h₃]
  have he := sum_le_sum hl
  rw [sum_sub_distrib,sum_neg_distrib,← sum_filter,← sum_mul,← recursion] at he
  have hq := mul_le_mul_of_nonneg_right (log_second hz hx ha) (V_nn P a)
  unfold redTerm
  unfold P at he hq
  linarith only [he,hq]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def redPrefix (Z X : ℕ) (v : ℝ) :=
  ∑ p ∈ ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v),
    g p * Real.log p

theorem redPrefix_bound (hz : 0 < Z) (hx : 0 < X) (hv : v ≤ Real.log X) :
    |redPrefix Z X v - max (v - Real.log Z) 0| ≤ 2*C := by
  rcases le_or_gt (Real.log Z) v with h|h
  · have ht := (Real.log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ Z)).trans h
    let Y := min X ⌊Real.exp v⌋₊
    obtain ⟨hy,hl,hu⟩ := floor_log hx ht
    rw [min_eq_left hv] at hu
    have he : ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v) =
        logPrimes X v \ primes Z := by
      ext p
      simp only [mem_sdiff,mem_primes,logPrimes,mem_filter,mem_ps]
      grind
    have hm : primes Z ⊆ logPrimes X v := by
      intro p hp
      obtain ⟨ha,hb,hc⟩ := mem_primes.mp hp
      have hj : Z ≤ X := by
        exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hz : (0:ℝ) < Z)
          (by exact_mod_cast hx)).mp (h.trans hv)
      exact mem_filter.mpr ⟨mem_primes.mpr ⟨ha,hb,hc.trans hj⟩,
        (Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast hc : (p:ℝ) ≤ Z)).trans h⟩
    rw [redPrefix,he,sum_sdiff_eq_sub hm,max_eq_left (sub_nonneg.mpr h)]
    have hg := logPrimes_ge hx ht
    rw [min_eq_left hv] at hg
    have hh := (Q_bounds hz).1
    have hi := (Q_bounds hz).2
    unfold Q at hh hi
    rw [abs_le]
    constructor
    · linarith only [hg,hi]
    · rw [logPrimes_eq]
      linarith only [g_sum hy,hl,hh,C_ge]
  · have he : ((ps Z X).filter (fun p => p%4=3)).filter (fun p : ℕ => Real.log p ≤ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hl := (mem_ps.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have ht := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z)
        (by exact_mod_cast hl.le : (Z:ℝ) ≤ p)
      exact h.not_ge (ht.trans (mem_filter.mp hp).2)
    rw [redPrefix,he,sum_empty,max_eq_right (by linarith),sub_zero,abs_zero]
    linarith [C_ge]


theorem red_swap (Z X : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    redTerm (ps Z X) a t =
    ∑ d ∈ (ps Z X).powerset, w a d * redPrefix Z X (t-height d) := by
  simp only [redTerm,part,redPrefix,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter (s := (ps Z X).filter (fun p => p%4=3))]
  refine sum_congr rfl fun p _ => ?_
  simp only [cut,le_sub_iff_add_le,add_comm (height d)]
  split <;> ring

theorem red_bound (hz : 0 < Z) (hx : 0 < X) (a : ℕ → ℝ) (ht : t ≤ Real.log X) :
    redTerm (ps Z X) a t ≤ area (ps Z X) a (t-Real.log Z) + 2*C*V (ps Z X) a := by
  rw [red_swap,← sub_le_iff_le_add',area,V,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,ramp,sub_right_comm t]
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_comm (2*C)]
  exact mul_le_mul_of_nonneg_left (redPrefix_bound hz hx
    ((sub_le_self t (height_nn ps_pos hd)).trans ht)) (abs_nonneg _)

def loss (Z X : ℕ) (a : ℕ → ℝ) := (2*C+16*(Real.log X+7)/Z)*V (ps Z X) a

theorem delay (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a) (ht : t ≤ Real.log X)
    (hh : ∀ v, 0 ≤ v → v ≤ t - Real.log Z → 0 ≤ part (ps Z X) a v) :
    area (ps Z X) a t - area (ps Z X) a (t-Real.log Z) - loss Z X a ≤
      t*part (ps Z X) a t := by
  unfold loss
  linarith only [worst hz hx ha hh,red_bound hz hx a ht]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

def inside (P : Finset ℕ) (u v : ℝ) :=
  P.powerset.filter fun d => u < height d ∧ height d < v

theorem area_step (P : Finset ℕ) (a : ℕ → ℝ) (huv : u ≤ v) (he : inside P u v = ∅) :
    area P a v - area P a u = (v-u)*part P a u := by
  rw [area,area,part,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : height d ≤ u
  · rw [ramp,ramp,cut,if_pos h,max_eq_left (sub_nonneg.mpr (h.trans huv)),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  have hv : v ≤ height d := by
    by_contra! k
    exact (eq_empty_iff_forall_notMem.mp he) d
      (mem_filter.mpr ⟨hd,lt_of_not_ge h,k⟩)
  rw [ramp,ramp,cut,if_neg h,max_eq_right (sub_nonpos.mpr hv),
    max_eq_right (sub_nonpos.mpr (huv.trans hv))]
  ring

theorem area_lower (P : Finset ℕ) (a : ℕ → ℝ) {b u v : ℝ} (huv : u ≤ v)
    (hl : ∀ t, u ≤ t → t ≤ v → b ≤ part P a t) :
    (v-u)*b ≤ area P a v - area P a u := by
  by_cases he : inside P u v = ∅
  · rw [area_step P a huv he]
    exact mul_le_mul_of_nonneg_left (hl u le_rfl huv) (sub_nonneg.mpr huv)
  obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hd
  have hleft : (inside P u (height d)).card < (inside P u v).card := by
    refine card_lt_card ⟨?_,fun h => (lt_irrefl _) (mem_filter.mp (h hd)).2.2⟩
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1,
      (mem_filter.mp he).2.2.trans h₂⟩
  have hright : (inside P (height d) v).card < (inside P u v).card := by
    refine card_lt_card ⟨?_,fun h => (lt_irrefl _) (mem_filter.mp (h hd)).2.1⟩
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,h₁.trans (mem_filter.mp he).2.1,
      (mem_filter.mp he).2.2⟩
  have fl := area_lower P a h₁.le (fun t ht hu => hl t ht (hu.trans h₂.le))
  have fr := area_lower P a h₂.le (fun t ht hu => hl t (h₁.le.trans ht) hu)
  linarith only [fl,fr]
termination_by (inside P u v).card
decreasing_by all_goals assumption


theorem part_min (P : Finset ℕ) (a : ℕ → ℝ) (huv : u ≤ v) :
    ∃ y, u ≤ y ∧ y ≤ v ∧ ∀ t, u ≤ t → t ≤ v → part P a y ≤ part P a t := by
  classical
  let R := (P.powerset.powerset.image (fun s => ∑ d ∈ s, w a d)).filter
    (fun c => ∃ t, u ≤ t ∧ t ≤ v ∧ part P a t = c)
  have hr : ∀ t, u ≤ t → t ≤ v → part P a t ∈ R := by
    intro t h k
    refine mem_filter.mpr ⟨?_,t,h,k,rfl⟩
    refine mem_image.mpr ⟨P.powerset.filter (fun d => height d ≤ t),
      mem_powerset.mpr (filter_subset _ _),?_⟩
    simp [part,cut,sum_filter]
  obtain ⟨c,hc,hl⟩ := exists_min_image R id ⟨_,hr u le_rfl huv⟩
  obtain ⟨y,hy,hy',rfl⟩ := (mem_filter.mp hc).2
  exact ⟨y,hy,hy',fun t ht ht' => hl _ (hr t ht ht')⟩

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

theorem extend (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a)
    {c : ℝ} (hc : 0 < c) (he : loss Z X a ≤ Real.log Z*c/4)
    (h₁ : Real.log Z ≤ u) (h₂ : ∀ v, 0 ≤ v → v ≤ u → v ≤ t → c ≤ part (ps Z X) a v)
    (ht : 0 ≤ t) (htx : t ≤ Real.log X) (htu : t ≤ U * Real.log Z)
    (ht' : t ≤ u + Real.log Z/2) :
    c/(4*U) ≤ part (ps Z X) a t := by
  obtain ⟨v,hv,hvt,hb⟩ := part_min (ps Z X) a ht
  have hp : 0 < 4*U := by linarith
  apply le_trans _ (hb t ht le_rfl)
  by_cases h : v ≤ u
  · exact le_trans (div_le_self hc.le (by linarith)) (h₂ v hv h hvt)
  have h₃ : Real.log Z ≤ v := h₁.trans (le_of_not_ge h)
  have hd := delay hz hx ha (hvt.trans htx) (fun w hw h' =>
    hc.le.trans (h₂ w hw (by linarith) (by linarith)))
  have hf := area_lower (ps Z X) a (u:=v-Real.log Z) (v:=v-Real.log Z/2)
    (by linarith) (fun w hw h' => h₂ w (by linarith) (by linarith) (by linarith))
  have hg := area_lower (ps Z X) a (u:=v-Real.log Z/2) (v:=v)
    (by linarith) (fun w hw h' => hb w (by linarith) (h'.trans hvt))
  have hi : Real.log Z*c/4 ≤ (v-Real.log Z/2)*part (ps Z X) a v := by
    linarith only [hd,hf,hg,he]
  have hj : 0 ≤ part (ps Z X) a v := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg (by linarith : 0 < v-Real.log Z/2) hn
    exact ((show 0 < Real.log Z*c/4 by positivity).trans_le hi).not_ge hm.le
  have hk := mul_le_mul_of_nonneg_right
    (by linarith : v-Real.log Z/2 ≤ U*Real.log Z) hj
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hi,hk]


theorem part_steps (hz : 0 < Z) (hl : 0 < Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (k : ℕ)
    (he : loss Z X a ≤ Real.log Z*(1/(4*U))^k/4)
    (ht : 0 ≤ t) (htx : t ≤ Real.log X) (htu : t ≤ U * Real.log Z)
    (ht' : t ≤ Real.log Z + k*(Real.log Z/2)) :
    (1/(4*U))^k ≤ part (ps Z X) a t := by
  have hp : 0 < 4*U := by linarith
  induction k generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht'
    rw [part_start hz a ht ht',pow_zero]
  | succ k ih =>
    have hs : (1/(4*U))^(k+1) ≤ (1/(4*U))^k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (div_le_self (by norm_num) (by linarith))
    have he' := he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hl.le) (by norm_num))
    rw [pow_succ,← mul_div_assoc,mul_one]
    refine extend hz hl hx hu ha (by positivity) he'
      (u:=Real.log Z + k*(Real.log Z/2)) (by simp; positivity) ?_ ht htx htu ?_
    · exact fun v hv hv' hv'' => ih he' hv (hv''.trans htx) (hv''.trans htu) hv'
    · push_cast at ht'
      linarith only [ht']


def budget (U : ℝ) := (2*C+16*(U+7))*Real.exp (4*(U+7))

theorem loss_le (hz : 0 < Z) (hl : 1 ≤ Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (ht : Real.log X ≤ U * Real.log Z) :
    loss Z X a ≤ budget U := by
  have hp : 0 < Real.log Z := by linarith
  have hq : 4*(Real.log X+7)/Real.log Z ≤ 4*(U+7) := by
    rw [div_le_iff₀ hp]
    linarith only [hl,ht]
  have hn : 16*(Real.log X+7)/Z ≤ 16*(U+7) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < Z)]
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_self (Nat.cast_nonneg Z)) (by linarith : 0 ≤ U+7)
    linarith only [hl,ht,he]
  exact mul_le_mul (add_le_add_right hn _) ((V_le hz hp hx ha).trans
    (Real.exp_le_exp.mpr hq)) (V_nn _ _) (by linarith [C_ge])

theorem positive (hz : 0 < Z) (hl : 1 ≤ Real.log Z) (hx : 0 < X)
    (hu : 1 ≤ U) (ha : Valid Z X a) (ht : Real.log X ≤ U * Real.log Z)
    (k : ℕ) (hk : 2*U ≤ k+2)
    (he : 4*budget U*(4*U)^k ≤ Real.log Z) :
    (1/(4*U))^k ≤ part (ps Z X) a (Real.log X) := by
  refine part_steps hz (by linarith) hx hu ha k ((loss_le hz hl hx hu ha ht).trans ?_)
    (Real.log_nonneg (by exact_mod_cast hx)) le_rfl ht ?_
  · have hq : 0 < 4*U := by linarith
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
      le_div_iff₀ (by positivity)]
    linarith only [he]
  · have hm := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log Z)
    linarith only [hm,ht]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}

def gauss (n m : ℕ) : ℝ := Short.single 1 n m

theorem gauss_eq (n : ℕ) (ho : m%2=1) :
    gauss n m = (chi 1 m:ℝ)*(blocked n m).card/m := by
  simp [gauss,Short.single,ho]

theorem abs_gauss (n : ℕ) (ho : m%2=1) :
    |gauss n m| = ((blocked n m).card:ℝ)/m := by
  have hi : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
  rw [gauss_eq n ho,abs_div,abs_mul,hi,one_mul,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]

theorem gauss_valid (hz : 2 ≤ Z) (X n : ℕ) : Valid Z X (gauss n) := by
  intro p hp
  obtain ⟨h,_,hpr⟩ := mem_ps.mp hp
  have ht : p ≠ 2 := by omega
  have ho := hpr.eq_two_or_odd.resolve_left ht
  constructor
  · rw [abs_gauss n ho]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (block_valid (n:=n) hpr ht).2.1)
      (by positivity)
  split
  next hj =>
    apply le_trans _ (neg_abs_le _)
    rw [abs_gauss n ho]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (by exact_mod_cast bad_roots hpr hj n) (by positivity))
  next hj =>
    have he : DivSum.valid 1 p := by simp [DivSum.valid]; omega
    rw [neg_zero,gauss_eq n ho,chi,if_pos he]
    positivity

theorem mod_val (hd : d ⊆ ps Z X) : 0 < modulus d :=
  prod_pos fun p hp => ps_pos p (hd hp)

theorem mod_primes (hd : d ⊆ ps Z X) : (modulus d).primeFactors = d :=
  Nat.primeFactors_prod fun _ hp => (mem_ps.mp (hd hp)).2.2

theorem mod_rough (hd : d ⊆ ps Z X) : Rough Z (modulus d) := by
  intro p hp hv
  have h := Nat.mem_primeFactors.mpr ⟨hp,hv,(mod_val hd).ne'⟩
  rw [mod_primes hd] at h
  exact (mem_ps.mp (hd h)).1

theorem mod_height (hd : d ⊆ ps Z X) : height d = Real.log (modulus d) := by
  rw [modulus,Nat.cast_prod,Real.log_prod]
  · rfl
  intro p hp
  exact_mod_cast (ps_pos _ (hd hp)).ne'


theorem mod_coprime (hp : p.Prime) (hd : d ⊆ ps Z X) (hn : p ∉ d) :
    p.Coprime (modulus d) := by
  refine hp.coprime_iff_not_dvd.mpr fun h => hn ?_
  rw [← mod_primes hd]
  exact Nat.mem_primeFactors.mpr ⟨hp,h,(mod_val hd).ne'⟩

theorem weight_mod (n : ℕ) (hd : d ⊆ ps Z X) :
    w (gauss n) d = gauss n (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [w,gauss,modulus]
  | @insert p d hp ih =>
    obtain ⟨hm,hd⟩ := insert_subset_iff.mp hd
    have hh := mod_coprime (mem_ps.mp hm).2.2 hd hp
    rw [w,prod_insert hp,modulus,prod_insert hp]
    change gauss n p * w (gauss n) d = gauss n (p*modulus d)
    rw [ih hd,gauss,gauss,gauss,Short.single_mul hh,Rat.cast_mul]

theorem mod_sq (hd : d ⊆ ps Z X) : Squarefree (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p d hp ih =>
    obtain ⟨hm,hd⟩ := insert_subset_iff.mp hd
    have hpr := (mem_ps.mp hm).2.2
    have hh := mod_coprime hpr hd hp
    rw [modulus,prod_insert hp]
    exact (Nat.squarefree_mul hh).mpr ⟨hpr.squarefree,ih hd⟩


open scoped Classical
def shortSet (Z X : ℕ) := {m ∈ Icc 1 X | Rough Z m ∧ Squarefree m}

theorem mem_short : m ∈ shortSet Z X ↔ 0 < m ∧ m ≤ X ∧ Rough Z m ∧ Squarefree m := by
  simp only [shortSet,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

theorem sum_short (hx : 0 < X) (f : ℕ → ℝ) :
    ∑ m ∈ shortSet Z X, f m =
    ∑ d ∈ (ps Z X).powerset with height d ≤ Real.log X, f (modulus d) := by
  symm
  refine sum_bij' (fun d _ => modulus d) (fun m _ => m.primeFactors) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro d hd
    obtain ⟨hs,ht⟩ := mem_filter.mp hd
    replace hs := mem_powerset.mp hs
    rw [mod_height hs,Real.log_le_log_iff (by exact_mod_cast mod_val hs)
      (by exact_mod_cast hx)] at ht
    exact mem_short.mpr ⟨mod_val hs,by exact_mod_cast ht,mod_rough hs,mod_sq hs⟩
  · intro m hm
    obtain ⟨hm,ht,hr,hs⟩ := mem_short.mp hm
    have hh : m.primeFactors ⊆ ps Z X := by
      intro p hp
      obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_ps.mpr ⟨hr p hp hp',(Nat.le_of_dvd hm hp').trans ht,hp⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr hh,?_⟩
    rw [mod_height hh,modulus,Nat.prod_primeFactors_of_squarefree hs]
    exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast ht)
  · exact fun _ hd => mod_primes (mem_powerset.mp (mem_filter.mp hd).1)
  · exact fun _ hm => Nat.prod_primeFactors_of_squarefree (mem_short.mp hm).2.2.2

theorem short_gauss (n : ℕ) (hx : 0 < X) :
    ∑ m ∈ shortSet Z X, gauss n m = part (ps Z X) (gauss n) (Real.log X) := by
  rw [sum_short hx,part,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [weight_mod n (mem_powerset.mp hd)]
  simp [cut]

theorem abs_short (n : ℕ) (hx : 0 < X) :
    ∑ m ∈ shortSet Z X, |gauss n m| ≤ V (ps Z X) (gauss n) := by
  rw [sum_short hx,V]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun d => height d ≤ Real.log X) _) (fun _ _ _ => abs_nonneg _))
  exact le_of_eq (sum_congr rfl fun _ hd =>
    congrArg abs (weight_mod n (mem_powerset.mp (mem_filter.mp hd).1)).symm)

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def delta (n Z : ℕ) : ℝ := (density (blocked n) (primesTo Z):ℚ)

theorem sieve_primes (n Z : ℕ) (p : ℕ) (hp : p ∈ primesTo Z) :
    Sift.Valid (blocked n) p ∧ p ≠ 2 ∧ p ≤ Z := by
  obtain ⟨hl,hpr,ht⟩ := mem_primesTo.mp hp
  exact ⟨block_valid hpr ht,ht,hl⟩

theorem delta_pos (n Z : ℕ) : 0 < delta n Z := by
  unfold delta
  exact_mod_cast density_pos (fun p hp => (sieve_primes n Z p hp).1)

theorem delta_lower (n j : ℕ) : 1 ≤ 2^(120*j) * delta n (cutoff j) := by
  unfold delta
  exact_mod_cast density_lower j (sieve_primes n _)

theorem survive (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    (2:ℝ)^s * |(#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ) -
       (len m H r:ℝ) * delta n (cutoff j)| ≤
       2^241 * (len m H r:ℝ) * delta n (cutoff j) := by
  have hc (p : ℕ) (hp : p ∈ primesTo (cutoff j)) : p.Coprime (2*m) := by
    obtain ⟨hl,hpr,ht⟩ := mem_primesTo.mp hp
    exact ((Nat.coprime_primes hpr Nat.prime_two).mpr ht).mul_right
      (hpr.coprime_iff_not_dvd.mpr (fun h => (hm _ hpr h).not_ge hl))
  have he := sieve_bound j (sieve_primes n _) (phase n+2*r) (2*m) (len m H r) s hc
    (len_lower (by omega) hh)
  unfold estimate at he
  rw [candidates,filter_class hr,delta]
  exact_mod_cast he

theorem progression_size (hm : 0 < m) (hh : m*(cutoff j)^(256+s) ≤ H) :
    (2:ℝ)^s ≤ H/(m:ℝ) := by
  have hz : 2 ≤ cutoff j := cutoff_le _
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast le_trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hz s).trans
    (Nat.pow_le_pow_right (by omega) (by omega : s ≤ 256+s)))) hh


theorem survive' (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ) -
       H/(m:ℝ) * delta n (cutoff j)| ≤
       2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j) := by
  have he := survive n hm hr hh
  have ht := progression_size (by omega) hh
  have hd := (delta_pos n (cutoff j)).le
  have hl := len_real (H:=H) (r:=r) (by omega : 0 < m)
  have hv := abs_sub_le (#{i ∈ candidates n H (primesTo (cutoff j)) | i%m=r}:ℝ)
    ((len m H r:ℝ)*delta n (cutoff j)) (H/(m:ℝ)*delta n (cutoff j))
  rw [← sub_mul,abs_mul,abs_of_nonneg hd] at hv
  have hj := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=s)
  have hk : (len m H r:ℝ) ≤ 2*(H/(m:ℝ)) := by linarith only [hj,ht,(abs_le.mp hl).2]
  have hh' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl hd) (by positivity : (0:ℝ) ≤ 2^s)
  have hb := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2^s)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^s)
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^s ≠ 0)]
  linarith only [hh',hb,he,mul_le_mul_of_nonneg_right ht hd,
    mul_le_mul_of_nonneg_right hk hd,mul_nonneg (zero_le_one.trans (hj.trans ht)) hd]


theorem rough_odd (hz : 2 ≤ Z) (hm : Rough Z m) : m%2=1 := by
  have h : ¬2 ∣ m := fun hd => (hm 2 Nat.prime_two hd).not_ge hz
  omega

theorem survive_point (n : ℕ) (hm : Rough (cutoff j) m) (hr : r < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | point n i%m=r}:ℝ) -
       H/(m:ℝ) * delta n (cutoff j)| ≤
       2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j) := by
  obtain ⟨b,hb,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (rough_odd (cutoff_le j) hm))) hr
  simp only [point,he]
  exact survive' n hm hb hh

theorem survive_block (n : ℕ) (hm : Rough (cutoff j) m)
    (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(#{i ∈ candidates n H (primesTo (cutoff j)) | point n i%m ∈ blocked n m}:ℝ) -
       (blocked n m).card * (H/(m:ℝ) * delta n (cutoff j))| ≤
       (blocked n m).card * (2^243/2^s * (H/(m:ℝ)) * delta n (cutoff j)) := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← sum_const,
    ← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ hr =>
    survive_point n hm (mem_range.mp (mem_filter.mp hr).1) hh)

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def pool (n H Z : ℕ) := candidates n H (primesTo Z)
def scale (n H Z : ℕ) : ℝ := H*delta n Z
def atDiv (n i m : ℕ) : ℝ := if m ∣ Sift.residual n i then (chi 1 m:ℝ) else 0
def partialDiv (Z X n i : ℕ) : ℝ := ∑ m ∈ shortSet Z X, atDiv n i m

theorem block_iff (hm : 0 < m) (hx : (point n i)^4 < n) :
    point n i%m ∈ blocked n m ↔ m ∣ Sift.residual n i := by
  have h : point n i%m ≡ point n i [MOD m] := Nat.mod_mod _ _
  have he := (h.pow 4).mul_left 8
  rw [blocked,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hm)]
  change _ ↔ m ∣ 8*(n-(point n i)^4)+1
  rw [show 8*(n-(point n i)^4)+1 = 8*n+1-8*(point n i)^4 by omega,
    ← Nat.modEq_iff_dvd' (by omega)]
  exact ⟨he.symm.trans, he.trans⟩

theorem pool_lt (hi : i ∈ pool n H Z) : i < H := mem_range.mp (mem_filter.mp hi).1

theorem pool_rough (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z) :
    Rough Z (Sift.residual n i) := by
  intro p hp hd
  by_contra! h
  have ht : p ≠ 2 := by intro h; subst p; unfold Sift.residual at hd; omega
  have he := (mem_filter.mp hi).2 p (mem_primesTo.mpr ⟨h,hp,ht⟩)
  exact he ((block_iff hp.pos (phase_spec hn (pool_lt hi)).1).mpr hd)

theorem atDiv_sum (hn : (2*H)^4 ≤ n) (hm : 0 < m) (Z : ℕ) :
    ∑ i ∈ pool n H Z, atDiv n i m =
    (chi 1 m:ℝ) * #{i ∈ pool n H Z | point n i%m ∈ blocked n m} := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  simp only [atDiv,block_iff hm (phase_spec hn (pool_lt hi)).1]


theorem atDiv_error (hn : (2*H)^4 ≤ n) (hm : 0 < m)
    (hr : Rough (cutoff j) m) (hh : m*(cutoff j)^(256+s) ≤ H) :
    |(∑ i ∈ pool n H (cutoff j), atDiv n i m) - scale n H (cutoff j)*gauss n m| ≤
    scale n H (cutoff j) * (2^243/2^s) * |gauss n m| := by
  have ht := rough_odd (cutoff_le j) hr
  have he : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
  rw [atDiv_sum hn hm,abs_gauss n ht,gauss_eq n ht,scale,
    show (H:ℝ)*delta n (cutoff j)*((chi 1 m:ℝ)*(blocked n m).card/m) =
      (chi 1 m:ℝ)*((blocked n m).card*(H/(m:ℝ)*delta n (cutoff j))) by ring,
    ← mul_sub,abs_mul,he,one_mul]
  exact (survive_block n hr hh).trans_eq (by ring)

theorem scale_nn (n H Z : ℕ) : 0 ≤ scale n H Z :=
  mul_nonneg (by positivity) (delta_pos n Z).le

theorem partial_error (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) :
    |(∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i) -
      scale n H (cutoff j)*part (ps (cutoff j) X) (gauss n) (Real.log X)| ≤
    scale n H (cutoff j) * (2^243/2^s) * V (ps (cutoff j) X) (gauss n) := by
  unfold partialDiv
  rw [sum_comm,← short_gauss n hx,mul_sum,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_short n hx)
    (mul_nonneg (scale_nn ..) (by positivity)))
  rw [mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,hl,hr,_⟩ := mem_short.mp hm
  exact atDiv_error hn hm hr ((Nat.mul_le_mul_right _ hl).trans hh)


theorem partial_lower (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j)) :
    scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7))) ≤
      ∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i := by
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hv := gauss_valid (cutoff_le j) X n
  have h₁ := positive hz hl hx hu hv ht k hk he
  have hp : 0 < Real.log (cutoff j) := by linarith
  have h₂ : V (ps (cutoff j) X) (gauss n) ≤ Real.exp (4*(U+7)) := by
    apply le_trans (V_le hz hp hx hv)
    rw [Real.exp_le_exp,div_le_iff₀ hp]
    linarith only [hl,ht]
  have h₃ := (abs_le.mp (partial_error hn hx hh)).1
  have hs := scale_nn n H (cutoff j)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hs,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hs (by positivity : (0:ℝ) ≤ 2^243/2^s))]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def sqPrimes (Z X : ℕ) := {p ∈ ps Z X | p^2 ≤ X}
def rootRatio (n m : ℕ) : ℝ := (blocked n m).card/(m:ℝ)
def sqHits (n H Z p : ℕ) := {i ∈ pool n H Z | p^2 ∣ Sift.residual n i}
def sqBad (n H Z X : ℕ) := (sqPrimes Z X).biUnion (sqHits n H Z)

theorem hit_le (hn : (2*H)^4 ≤ n) (hm : Rough (cutoff j) m) (hp : 0 < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    (#{i ∈ pool n H (cutoff j) | m ∣ Sift.residual n i}:ℝ) ≤
      2 * scale n H (cutoff j) * rootRatio n m := by
  have he : {i ∈ pool n H (cutoff j) | m ∣ Sift.residual n i} =
      {i ∈ candidates n H (primesTo (cutoff j)) | point n i%m ∈ blocked n m} :=
    filter_congr fun i hi => (block_iff hp (phase_spec hn (pool_lt hi)).1).symm
  rw [he]
  have hh' := (abs_le.mp (survive_block n hm hh)).2
  have ht : (2:ℝ)^243/2^s ≤ 1 := div_le_one_of_le₀
    (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ H/(m:ℝ)))
    (delta_pos n (cutoff j)).le) (Nat.cast_nonneg (blocked n m).card)
  unfold scale rootRatio
  exact (sub_le_iff_le_add.mp (hh'.trans hu)).trans_eq (by ring)

theorem sq_hits_le (hn : (2*H)^4 ≤ n) (hp : p ∈ sqPrimes (cutoff j) X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    ((sqHits n H (cutoff j) p).card:ℝ) ≤
      2 * scale n H (cutoff j) * rootRatio n (p^2) := by
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  obtain ⟨ht,_,hp⟩ := mem_ps.mp hp
  exact hit_le hn ((rough_pow (k:=1) hp).mpr ht) (pow_pos hp.pos _)
    ((Nat.mul_le_mul_right _ hx).trans hh) hs


theorem root_square (hz : 1 < Z) (hp : p ∈ ps Z X) (n : ℕ) :
    rootRatio n (p^2) ≤ 4 * (1/(p:ℝ)^2 +
      if p ∣ 8*n+1 then 1/(Z:ℝ) else 0) := by
  obtain ⟨hl,_,hp⟩ := mem_ps.mp hp
  have ht : p ≠ 2 := by omega
  have he : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid hp ht).2.1
  unfold rootRatio
  rw [Nat.cast_pow]
  split
  next hd =>
    have hi := Local.ratio_anti hp n 1
    norm_num [Local.ratio] at hi
    have hu : ((blocked n (p^2)).card:ℝ)/(p:ℝ)^2 ≤ (blocked n p).card/(p:ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hi
    have hv := (div_le_div_of_nonneg_right he (Nat.cast_nonneg p)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < Z by omega))
        (by exact_mod_cast hl.le : (Z:ℝ) ≤ p))
    exact hu.trans (hv.trans (by simp only [mul_add,mul_one_div]; exact le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 4/(p:ℝ)^2)))
  next hd =>
    rw [sq p,Local.unique_lift hp ht hd (dvd_refl _) hp.pos,add_zero,mul_one_div]
    exact div_le_div_of_nonneg_right he (by positivity)

theorem series_le (hz : 0 < Z) (X : ℕ) :
    ∑ p ∈ Ioc Z X, 1/(p:ℝ)^2 ≤ 1/(Z:ℝ) := by
  let f (i : ℕ) := 1/((Z+i:ℕ):ℝ)
  rw [show Ioc Z X = Ico (Z+1) (X+1) by ext; simp,sum_Ico_eq_sum_range]
  apply le_trans (b:=∑ i ∈ range (X+1-(Z+1)), (f i-f (i+1)))
  · refine sum_le_sum fun i _ => ?_
    unfold f
    rw [show Z+1+i = Z+i+1 by omega,← add_assoc Z i 1,Nat.cast_add (Z+i),Nat.cast_one]
    have hi : (0:ℝ) < ↑(Z+i) := by positivity
    field_simp
    linarith
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])


theorem square_sum (hz : 1 < Z) (hn : 8*n+1 ≤ Z^k) (X : ℕ) :
    ∑ p ∈ sqPrimes Z X, rootRatio n (p^2) ≤ 4 * ((k:ℝ)+1)/Z := by
  have hs : sqPrimes Z X ⊆ Ioc Z X :=
    (filter_subset ..).trans (filter_subset ..)
  have hd : {p ∈ sqPrimes Z X | p ∣ 8*n+1} ⊆ Shift.largeFactors (8*n+1) Z := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hpr⟩ := mem_ps.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩,hl⟩
  have hh := (card_le_card hd).trans ((Shift.factors_le (by omega) hz).trans
    ((Nat.log_monotone hn).trans_eq (Nat.log_pow hz k)))
  have he := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)^2)
    hs (fun _ _ _ => by positivity)).trans (series_le (by omega) X)
  apply le_trans (sum_le_sum (fun p (hp : p ∈ sqPrimes Z X) =>
    root_square hz (mem_filter.mp hp).1 n))
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_right
    (show (#{p ∈ sqPrimes Z X | p ∣ 8*n+1}:ℝ) ≤ k by exact_mod_cast hh)
    (by positivity : (0:ℝ) ≤ 1/Z)
  exact (mul_le_mul_of_nonneg_left (add_le_add he hc) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem bad_card (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^k)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    ((sqBad n H (cutoff j) X).card:ℝ) ≤ scale n H (cutoff j) * (8 * ((k:ℝ)+1)/cutoff j) := by
  have hc : ((sqBad n H (cutoff j) X).card:ℝ) ≤
      ∑ p ∈ sqPrimes (cutoff j) X, ((sqHits n H (cutoff j) p).card:ℝ) := by
    unfold sqBad
    exact_mod_cast card_biUnion_le
  apply le_trans (hc.trans (sum_le_sum (fun p hp => sq_hits_le hn hp hh hs)))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (square_sum (cutoff_le j) hk X)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (scale_nn ..))).trans_eq (by ring)

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

open scoped Classical
def near (X b : ℕ) : ℝ := ∑ m ∈ b.divisors with m ≤ X, (chi 1 m:ℝ)
def missing (X b : ℕ) := {m ∈ b.divisors | m ≤ X ∧ ¬Squarefree m}

theorem short_split (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z) (X : ℕ) :
    near X (Sift.residual n i) = partialDiv Z X n i +
      ∑ m ∈ missing X (Sift.residual n i), (chi 1 m:ℝ) := by
  let b := Sift.residual n i
  have hh : {m ∈ b.divisors | m ≤ X ∧ Squarefree m} =
      {m ∈ shortSet Z X | m ∣ b} := by
    ext m
    simp only [mem_filter,mem_short,Nat.mem_divisors]
    have hb : 0 < b := res_pos n i
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hb,h.2.1,
      rough_of_dvd (pool_rough hn hi) h.1.1,h.2.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hb.ne'⟩,h.1.2.1,h.1.2.2.2⟩⟩
  have he := sum_filter_add_sum_filter_not (b.divisors.filter (· ≤ X))
    Squarefree (fun m => (chi 1 m:ℝ))
  rw [filter_filter,filter_filter,hh] at he
  unfold partialDiv atDiv
  rw [← sum_filter]
  exact he.symm

theorem miss_bad (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hm : m ∈ missing X (Sift.residual n i)) : i ∈ sqBad n H Z X := by
  obtain ⟨hd,hl,hs⟩ := mem_filter.mp hm
  have h₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (res_pos n i)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hv⟩ := hs
  have hh := hv.trans (Nat.mem_divisors.mp hd).1
  have hu := pool_rough hn hi p hp (dvd_trans (dvd_mul_right ..) hh)
  have ha := (Nat.le_of_dvd h₀ hv).trans hl
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_ps.mpr ⟨hu,
    (Nat.le_mul_of_pos_right _ hp.pos).trans ha,hp⟩,by rwa [sq]⟩,
    mem_filter.mpr ⟨hi,by rwa [sq]⟩⟩


theorem miss_card (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hz : 1 < Z) (hk : 8*n+1 ≤ Z^k) (X : ℕ) :
    (missing X (Sift.residual n i)).card ≤ 2^k := by
  apply le_trans _ (rdiv_card hz (res_pos n i) (show Sift.residual n i ≤ Z^k by
    unfold Sift.residual; omega))
  exact card_le_card fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1,
    rough_of_dvd (pool_rough hn hi) (Nat.mem_divisors.mp (mem_filter.mp hm).1).1⟩

theorem near_diff (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hz : 1 < Z) (hk : 8*n+1 ≤ Z^k) (X : ℕ) :
    |near X (Sift.residual n i) - partialDiv Z X n i| ≤
      if i ∈ sqBad n H Z X then (2:ℝ)^k else 0 := by
  rw [short_split hn hi,add_sub_cancel_left]
  split
  next =>
    have he (m : ℕ) : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
    apply le_trans (abs_sum_le_sum_abs ..)
    simp only [he,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast miss_card hn hi hz hk X
  next h =>
    have he : missing X (Sift.residual n i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hm => h (miss_bad hn hi hm)
    simp [he]

theorem near_error (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^k)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    |(∑ i ∈ pool n H (cutoff j), near X (Sift.residual n i)) -
      ∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i| ≤
      scale n H (cutoff j) * (8 * ((k:ℝ)+1) * 2^k / cutoff j) := by
  have hu : sqBad n H (cutoff j) X ⊆ pool n H (cutoff j) := by
    intro i hi
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hp).1
  rw [← sum_sub_distrib]
  apply le_trans ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun _ hi => near_diff hn hi (cutoff_le j) hk X)))
  rw [← sum_filter,show {i ∈ pool n H (cutoff j) | i ∈ sqBad n H (cutoff j) X} =
    sqBad n H (cutoff j) X by ext; simp; exact fun h => hu h,
    sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (bad_card hn hk hh hs) (by positivity)).trans_eq (by ring)

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def halfVal (b m : ℕ) : ℝ :=
  if m < b/m then (chi 1 m:ℝ) else if m = b/m then (chi 1 m:ℝ)/2 else 0

def far (X b : ℕ) : ℝ := ∑ m ∈ b.divisors with X < m, halfVal b m

theorem complement_chi {b : ℕ} (hb : b%8=1) (hm : m ∣ b) :
    chi 1 (b/m) = chi 1 m := by
  have hv : m*(b/m)%8 = 1 := by rw [Nat.mul_div_cancel' hm,hb]
  rw [Nat.mul_mod] at hv
  have hh : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → b.val = a.val := by decide
  have he : b/m%8 = m%8 := hh ⟨m%8,by omega⟩ ⟨b/m%8,by omega⟩ hv
  simp only [chi,valid,he]

theorem half_val {b : ℕ} (hb : b%8=1) (hm : m ∣ b) :
    halfVal b m + halfVal b (b/m) = (chi 1 m:ℝ) := by
  rw [halfVal,halfVal,Nat.div_div_self hm (by omega),complement_chi hb hm]
  rcases lt_trichotomy m (b/m) with h|h|h
  · simp [h,h.not_gt,h.ne']
  · rw [if_neg (by omega : ¬ m < b/m),if_pos h,if_neg (by omega : ¬ b/m < m),if_pos h.symm]
    ring
  · simp [h,h.not_gt,h.ne']

theorem half_sum {b : ℕ} (hb : b%8=1) :
    ∑ m ∈ b.divisors, halfVal b m = (DivSum.sigma 1 b:ℝ)/2 := by
  have he (m : ℕ) (hm : m ∈ b.divisors) : b/m ∈ b.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1,by omega⟩
  have hv (m : ℕ) (hm : m ∈ b.divisors) : b/(b/m) = m :=
    Nat.div_div_self (Nat.mem_divisors.mp hm).1 (by omega)
  have hh : (∑ m ∈ b.divisors, halfVal b (b/m)) = ∑ m ∈ b.divisors, halfVal b m :=
    sum_bij' (fun m _ => b/m) (fun m _ => b/m) he he hv hv (fun _ _ => rfl)
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [← hh]
  rw [← sum_add_distrib,DivSum.sigma,Int.cast_sum]
  exact sum_congr rfl fun _ hm => half_val hb (Nat.mem_divisors.mp hm).1

theorem near_far {b : ℕ} (hb : b%8=1) (hx : X^2 < b) :
    near X b + far X b = (DivSum.sigma 1 b:ℝ)/2 := by
  rw [← half_sum hb]
  have he := sum_filter_add_sum_filter_not b.divisors (fun m => m ≤ X) (halfVal b)
  simp only [not_le] at he
  rw [← he]
  apply congrArg (· + far X b)
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,hl⟩ := mem_filter.mp hm
  have ho := Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
  have ht := (Nat.pow_le_pow_left hl 2).trans_lt hx
  have hu : m < b/m := by nlinarith
  rw [halfVal,if_pos hu]


theorem pool_sigma (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ pool n H Z, (DivSum.sigma 1 (Sift.residual n i):ℝ) ≤ 8 := by
  let S := (pool n H Z).image (point n)
  have h : ∀ x ∈ S, eligible n x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact phase_spec hn (pool_lt hi)
  have hv := second_bound hf h
  unfold total S at hv
  rw [sum_image (by intro i _ j _ hij; unfold point at hij; omega)] at hv
  unfold Sift.residual
  unfold point at hv
  exact_mod_cast hv

theorem pool_size (hn : (4*H)^4 ≤ n) (hx : X ≤ H) (hi : i < H) :
    X^2 < Sift.residual n i := by
  have hp : phase n + 2*i < 2*H := by unfold phase; split <;> omega
  have he := Nat.pow_le_pow_left hp.le 4
  have ht := (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  rw [mul_pow] at he hn
  unfold Sift.residual
  omega

theorem pool_far (hn : (4*H)^4 ≤ n) (hx : X ≤ H) (hf : ¬GoalAt n) (Z : ℕ) :
    (∑ i ∈ pool n H Z, near X (Sift.residual n i)) +
      ∑ i ∈ pool n H Z, far X (Sift.residual n i) ≤ 4 := by
  have he := pool_sigma (le_trans (Nat.pow_le_pow_left (by omega) 4) hn : (2*H)^4 ≤ n) hf Z
  rw [← sum_add_distrib]
  have ht (i : ℕ) (hi : i ∈ pool n H Z) := near_far
    (show (Sift.residual n i)%8=1 by unfold Sift.residual; omega)
    (pool_size hn hx (pool_lt hi))
  rw [sum_congr rfl ht,← sum_div]
  linarith only [he]

end
end Straight


namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

variable {K : ℕ}

theorem near_lower (hn : (2*H)^4 ≤ n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j))
    (hK : 8*n+1 ≤ (cutoff j)^K) :
    scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j) ≤
      ∑ i ∈ pool n H (cutoff j), near X (Sift.residual n i) := by
  have h₁ := partial_lower hn hx hh hl hu ht hk he
  have h₂ := (abs_le.mp (near_error hn hK hh hs)).1
  rw [mul_sub]
  linarith only [h₁,h₂]

theorem far_upper (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n) (hx : 0 < X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) (hl : 1 ≤ Real.log (cutoff j))
    (hu : 1 ≤ U) (ht : Real.log X ≤ U * Real.log (cutoff j))
    (hk : 2*U ≤ k+2) (he : 4*budget U*(4*U)^k ≤ Real.log (cutoff j))
    (hK : 8*n+1 ≤ (cutoff j)^K) :
    ∑ i ∈ pool n H (cutoff j), far X (Sift.residual n i) ≤
      4 - scale n H (cutoff j) * ((1/(4*U))^k - 2^243/2^s * Real.exp (4*(U+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j) := by
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hh' : X ≤ H := (Nat.le_mul_of_pos_right _ (by positivity)).trans hh
  have hn' : (2*H)^4 ≤ n := le_trans (Nat.pow_le_pow_left (by omega) 4) hn
  have hd := near_lower hn' hx hh hs hl hu ht hk he hK
  linarith only [hd,pool_far hn hh' hf (cutoff j)]


set_option exponentiation.threshold 4096

def Ready (j K : ℕ) :=
  1 ≤ Real.log (cutoff j) ∧ 4*budget 10*40^20 ≤ Real.log (cutoff j) ∧
    (2:ℝ)^130 * ((K:ℝ)+1)*2^K ≤ cutoff j

theorem margin (hr : Ready j K) :
    1/(2:ℝ)^120 ≤ (1/(4*10:ℝ))^20 - 2^243/2^744 * Real.exp (4*(10+7)) -
      8*((K:ℝ)+1)*2^K/cutoff j := by
  have he : Real.exp (4*(10+7)) ≤ (3:ℝ)^68 := by
    have hu := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 68
    rw [← Real.exp_nat_mul] at hu
    norm_num at hu ⊢
    exact hu
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hk : 8*((K:ℝ)+1)*2^K/cutoff j ≤ 1/(2:ℝ)^124 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl : 0 ≤ ((K:ℝ)+1)*2^K := by positivity
    linarith only [hl,hr.2.2]
  apply le_trans _ (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^243/2^744)) _) hk)
  norm_num

theorem interval_far (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hh : (cutoff j)^1010 ≤ H) (hr : Ready j K) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    ∑ i ∈ pool n H (cutoff j), far X (Sift.residual n i) ≤
      4 - scale n H (cutoff j) * (1/2^120) := by
  have hl : X*(cutoff j)^(256+744) ≤ H :=
    (Nat.mul_le_mul_right _ hx').trans (by rw [← pow_add]; exact hh)
  have ht : Real.log X ≤ 10 * Real.log (cutoff j) := by
    have he := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X) (by exact_mod_cast hx' :
      (X:ℝ) ≤ ↑((cutoff j)^10))
    rw [Nat.cast_pow,Real.log_pow] at he
    exact_mod_cast he
  exact (far_upper (k:=20) hn hf hx hl (by decide) hr.1 (by norm_num) ht
    (by norm_num) (by rw [show (4:ℝ)*10=40 by norm_num]; exact hr.2.1) hk).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (margin hr) (scale_nn ..)) _)

end
end Straight


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

def Free (m : ℕ) (T : Finset ℕ) := ∀ p ∈ T, Nat.Coprime p m

def Controlled (n H Z B : ℕ) (T : Finset ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ B, smooth Z m → Free m T → ∀ r < m,
    |∑ i ∈ sieveLine n H T m r, f i| ≤ H/(m:ℚ)*A

theorem line_card (ht : T ⊆ primesTo (cutoff j)) (hm : Free m T)
    (hr : r < m) (hh : m*(cutoff j)^498 ≤ H) (n : ℕ) :
    ((sieveLine n H T m r).card:ℚ) ≤
      4 * (H/(m:ℚ)) * density (blocked n) T := by
  have hs (p : ℕ) (hp : p ∈ T) := Straight.sieve_primes n _ p (ht hp)
  have hc (p : ℕ) (hp : p ∈ T) : p.Coprime (2*m) := by
    obtain ⟨_,hpr,ho⟩ := mem_primesTo.mp (ht hp)
    exact ((Nat.coprime_primes hpr Nat.prime_two).mpr ho).mul_right (hm p hp)
  have he := (sieve_half (a:=phase n+2*r) (j:=j) (H:=len m H r)
    hs hc (len_lower (by omega) hh)).2
  have hw : (sieveLine n H T m r).card =
      (survivors (blocked n) T (phase n+2*r) (2*m) (len m H r)).card := by
    rw [← filter_class hr]
    apply congrArg Finset.card
    ext i
    rw [sieveLine,mem_filter,line,mem_filter,mem_filter,survivors,mem_filter]
    unfold point
    tauto
  have hl : (len m H r:ℚ) ≤ 2*(H/(m:ℚ)) := by
    have h₁ := cutoff_le j
    have hv : m ≤ H := (Nat.le_mul_of_pos_right _ (by positivity)).trans hh
    have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hu : (1:ℚ) ≤ H/(m:ℚ) := (one_le_div hp).mpr (by exact_mod_cast hv)
    linarith only [hu,(abs_le.mp (len_error (H:=H) (r:=r) (by omega : 0 < m))).2]
  have hd := (density_pos (fun p hp => (hs p hp).1)).le
  rw [hw]
  linarith only [he,mul_le_mul_of_nonneg_right hl hd,
    mul_nonneg (by positivity : (0:ℚ) ≤ H/(m:ℚ)) hd]


theorem band_zero (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (ht : T ⊆ primesTo (cutoff j)) (hm : Free m T)
    (hr : r < m) (hh : m*(cutoff j)^498 ≤ H) :
    |∑ i ∈ sieveLine n H (V ∪ T) m r, f i| ≤
      H/(m:ℚ)*envelope A (2*M*density (blocked n) T) Q 0 (weight (blocked n) V) := by
  have hs : sieveLine n H (V ∪ T) m r ⊆ sieveLine n H T m r := by
    intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun p hp => hs p (mem_union_right _ hp)⟩
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (line_card ht hm hr hh n)
  have hd := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun i hi => hf i (mem_range.mp
    (mem_filter.mp (mem_filter.mp hi).1).1))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he hb)
  have hw := weight_ge (blocked n) V
  have hw' := zero_le_one.trans hw
  unfold envelope
  rw [pow_zero,div_one]
  have hu : 2*(2*M*density (blocked n) T) ≤ A*weight (blocked n) V +
      2*(2*M*density (blocked n) T)*weight (blocked n) V^Q :=
    le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hw))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu (by positivity))


theorem band_sum (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hf : ∀ i < H, |f i| ≤ M) (ht : T ⊆ primesTo (cutoff j))
    (hh : B*(cutoff j)^498 ≤ H) (hg : Controlled n H Z B T f A)
    (hy : 0 < Y) (hyz : Y ≤ Z) (hv : V ⊆ primesTo Y) (hd : Disjoint V T)
    (hsm : smooth Z m) (hm : Free m T) (hc : Free m V)
    (hl : m*Y^s ≤ B) (hr : r < m) :
    |∑ i ∈ sieveLine n H (V ∪ T) m r, f i| ≤
      H/(m:ℚ)*envelope A (2*M*density (blocked n) T) Q s (weight (blocked n) V) := by
  induction V using Finset.induction_on generalizing m r s with
  | empty =>
    rw [empty_union,weight,prod_empty,envelope,mul_one]
    have hm' : m ≤ B := (Nat.le_mul_of_pos_right _ (by positivity)).trans hl
    have hρ := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
    exact (hg m hm' hsm hm r hr).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  | @insert p V hp ih =>
    obtain ⟨hp',hv⟩ := insert_subset_iff.mp hv
    obtain ⟨hpY,hpr,ho⟩ := mem_primesTo.mp hp'
    obtain ⟨hpT,hd⟩ := disjoint_insert_left.mp hd
    have hpm := hc p (mem_insert_self ..)
    have hc' : Free m V := fun q hq => hc q (mem_insert_of_mem hq)
    cases s with
    | zero =>
      rw [pow_zero,mul_one] at hl
      exact band_zero ha hb hf ht hm hr ((Nat.mul_le_mul_right _ hl).trans hh)
    | succ s =>
      have he : smooth Z (p*m) := by
        intro q hq h
        rcases hq.dvd_mul.mp h with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpr).mp h]
          exact ⟨hpY.trans hyz,ho⟩
        · exact hsm q hq h
      have hu : Free (p*m) V := fun q hq =>
        ((Nat.coprime_primes (mem_primesTo.mp (hv hq)).2.1 hpr).mpr
          (fun h => hp (h ▸ hq))).mul_right (hc' q hq)
      have hu' : Free (p*m) T := fun q hq =>
        ((Nat.coprime_primes (mem_primesTo.mp (ht hq)).2.1 hpr).mpr
          (fun h => hpT (h ▸ hq))).mul_right (hm q hq)
      have hl' : p*m*Y^s ≤ B := by
        rw [mul_comm p,mul_assoc]
        exact le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hpY))
          (by rwa [← pow_succ'])
      have hi := line_extend hpr ho hpm hr (ih hv hd hsm hm hc' hl hr)
        (fun k hk => ih hv hd he hu' hu hl' hk)
      rw [insert_union]
      apply hi.trans
      rw [show weight (blocked n) (insert p V) =
          (1+5*(((blocked n p).card:ℚ)/p))*weight (blocked n) V by
            rw [weight,prod_insert hp,weight,mul_div_assoc]]
      have hρ := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
      exact mul_le_mul_of_nonneg_left
        (envelope_step ha (by positivity) hq (by positivity)
          (zero_le_one.trans (weight_ge ..)) s) (by positivity)

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

def rate : ℚ := 2^256

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem band_cost {w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 2^120)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    8*w*w^Q*rate^s ≤ (Q:ℚ)^s := by
  rw [hq,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg rate_pos.le _)
  calc
    _ ≤ 8*(2:ℚ)^120*((2:ℚ)^120)^Q := by gcongr
    _ = (2:ℚ)^(3+120+120*Q) := by rw [pow_add,pow_add,pow_mul]; norm_num
    _ ≤ 2^s := pow_le_pow_right₀ (by norm_num) (by omega)

theorem cost_alg {w v d e : ℚ} (hm : 0 ≤ M)
    (hd : 0 < d) (he : 0 < e) (hw : 0 ≤ w) (hw' : w ≤ 2^120) (hwe : 1 ≤ w*e)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    envelope (A*v+M*d/rate^(s+1)) (2*M*d) Q s w ≤
      A*(w*v) + M*(e*d)/rate^s := by
  have hr := rate_pos
  have hp : (0:ℚ) < Q := by rw [hq]; positivity
  have h₁ : 2*w*w ≤ rate := by
    unfold rate
    exact (show 2*w*w ≤ 2*(2:ℚ)^120*2^120 by gcongr).trans (by norm_num)
  have h₂ : 2*w ≤ rate*e := by
    linarith only [mul_le_mul_of_nonneg_right h₁ he.le,
      mul_le_mul_of_nonneg_left hwe hw]
  have h₃ : 8*w^Q*rate^s ≤ (Q:ℚ)^s*e := by
    linarith only [mul_le_mul_of_nonneg_right (band_cost hw hw' hq hs) he.le,
      mul_le_mul_of_nonneg_left hwe (by positivity : (0:ℚ) ≤ w^Q*rate^s)]
  have ht : M*d/rate^(s+1)*w ≤ M*(e*d)/rate^s/2 := by
    rw [pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ hm]
  have hu : 2*(2*M*d)*w^Q/(Q:ℚ)^s ≤ M*(e*d)/rate^s/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₃ hm]
  unfold envelope
  linarith only [ht,hu]


def amount (n : ℕ) (S : Finset ℕ) (s : ℕ) (A M : ℚ) :=
  A*weight (blocked n) S + M*density (blocked n) S/rate^s

theorem valid_set (n : ℕ) (ht : S ⊆ primesTo Y) :
    ∀ p ∈ S, Sift.Valid (blocked n) p :=
  fun p hp => (Straight.sieve_primes n _ p (ht hp)).1

theorem amount_nn (n : ℕ) (hs : S ⊆ primesTo Y) (s : ℕ) (ha : 0 ≤ A) (hm : 0 ≤ M) :
    0 ≤ amount n S s A M := by
  have hw := zero_le_one.trans (weight_ge (blocked n) S)
  have hd := density_pos (valid_set n hs)
  have hr := rate_pos
  unfold amount
  positivity

theorem amount_step (n : ℕ) (ht : T ⊆ S) (hy : S ⊆ primesTo Y)
    (hw : weight (blocked n) (S \ T) ≤ 2^120)
    (hm : 0 ≤ M) (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s) :
    envelope (amount n T (s+1) A M) (2*M*density (blocked n) T) Q s
      (weight (blocked n) (S \ T)) ≤ amount n S s A M := by
  have hd := valid_set n ((sdiff_subset (s:=S) (t:=T)).trans hy)
  have hd' := density_pos (valid_set n (ht.trans hy))
  have hw' := zero_le_one.trans (weight_ge (blocked n) (S \ T))
  have he : weight (blocked n) S = weight (blocked n) (S \ T)*weight (blocked n) T :=
    (prod_sdiff ht).symm
  have he' : density (blocked n) S = density (blocked n) (S \ T)*density (blocked n) T :=
    (prod_sdiff ht).symm
  unfold amount
  rw [he,he']
  exact cost_alg hm hd' (density_pos hd) hw' hw (weight_density hd) hq hs


theorem budget_down (hs : 2 ≤ s) (hh : m*cutoff (j+1)^(4*s) ≤ B) :
    (m*cutoff (j+1)^s)*cutoff j^(4*(s+1)) ≤ B := by
  rw [cutoff_succ,← pow_mul] at hh
  rw [cutoff_succ,← pow_mul,mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := cutoff_le j; omega)
    (by omega : 2*s+4*(s+1) ≤ 2*(4*s)))).trans hh

theorem budget_le (hy : 0 < Y) (hh : m*Y^s ≤ B) : m ≤ B :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans hh

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

theorem multi (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : Controlled n H Z B ∅ f A) (hh : B*Z^498 ≤ H)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s)
    (hy : cutoff j ≤ Z) (ht : S ⊆ primesTo (cutoff j))
    (hsm : smooth Z m) (hc : Free m S)
    (hl : m*(cutoff j)^(4*s) ≤ B) (hr : r < m) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤ H/(m:ℚ)*amount n S s A M := by
  induction j generalizing S s m r with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hl,hp,ho⟩ := mem_primesTo.mp (ht hp)
      have := hp.two_le
      norm_num [cutoff] at hl
      omega
    subst S
    have hm := budget_le (by decide : 0 < cutoff 0) hl
    apply le_trans (hg m hm hsm hc r hr)
    have hp := rate_pos
    rw [amount,weight,density,prod_empty,prod_empty,mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht' : T ⊆ S := filter_subset ..
    have hT : T ⊆ primesTo (cutoff j) := fun p hp =>
      mem_primesTo.mpr ⟨(mem_filter.mp hp).2,(mem_primesTo.mp (ht (ht' hp))).2⟩
    have hV : S \ T ⊆ primesTo (cutoff (j+1)) := sdiff_subset.trans ht
    have hd : Disjoint (S \ T) T := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
    have hw : weight (blocked n) (S \ T) ≤ 2^120 := by
      apply weight_le (cutoff_le j)
      intro p hp
      obtain ⟨hv,_,hu⟩ := Straight.sieve_primes n _ p (hV hp)
      rw [cutoff_succ] at hu
      exact ⟨hv,lt_of_not_ge (fun h => (mem_sdiff.mp hp).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)),hu⟩
    have hy' : cutoff j ≤ Z := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((cutoff_succ j).symm.le.trans hy)
    let D := m*cutoff (j+1)^s
    have hD : D*cutoff j^(4*(s+1)) ≤ B := budget_down (by omega) hl
    have hJ := lt_trans Nat.zero_lt_one (cutoff_le j)
    have hh' : D*cutoff j^498 ≤ H := (Nat.mul_le_mul
      (budget_le hJ hD) (Nat.pow_le_pow_left hy' 498)).trans hh
    have ht₁ : Controlled n H Z D T f (amount n T (s+1) A M) := by
      intro d hd hsm' hc' r hr
      exact ih (by omega) hy' hT hsm' hc' ((Nat.mul_le_mul_right _ hd).trans hD) hr
    have hp : 0 < Q := by
      have : (0:ℚ) < Q := by rw [hq]; exact mul_pos (by norm_num) rate_pos
      exact_mod_cast this
    have hv := band_sum (amount_nn n hT (s+1) ha hb) hb hp hf hT hh' ht₁
      (lt_trans Nat.zero_lt_one (cutoff_le (j+1))) hy hV hd hsm
      (fun p h => hc p (ht' h)) (fun p h => hc p (mem_sdiff.mp h).1)
      (show m*cutoff (j+1)^s ≤ D from le_rfl) hr
    rw [sdiff_union_of_subset ht'] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (amount_step n ht' ht hw hb hq hs)
      (by positivity))


set_option exponentiation.threshold 256 in
theorem multi_flat (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H (cutoff j) (4*s) f A) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hs : 120*2^257+124 ≤ s) (n : ℕ) :
    |∑ i ∈ candidates n H (primesTo (cutoff j)), f i| ≤
      H*amount n (primesTo (cutoff j)) s A M := by
  have hv : Controlled n H (cutoff j) ((cutoff j)^(4*s)) ∅ f A := by
    intro m hm he _ r hr
    simpa [sieveLine] using hg m hm he r hr
  have h₁ : smooth (cutoff j) 1 := fun p hp h => (hp.not_dvd_one h).elim
  have h₂ : ((2^257:ℕ):ℚ) = 2*rate := by unfold rate; push_cast; rw [pow_succ']
  rw [pow_add] at hh
  have he := multi ha hb hf hv hh h₂ hs le_rfl (Subset.refl _)
    h₁ (fun _ _ => Nat.coprime_one_right _) (by rw [one_mul]) (by decide : 0 < 1)
  have ht : sieveLine n H (primesTo (cutoff j)) 1 0 =
      candidates n H (primesTo (cutoff j)) := by
    have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
    rw [sieveLine,hl]
    rfl
  rw [ht,Nat.cast_one,div_one] at he
  exact he

def small (j : ℕ) : ℚ := 1/2^(240*j+124)

theorem amount_flat (n : ℕ) (hk : L+124 ≤ 256*s) :
    amount n (primesTo (cutoff j)) s (small j) (2^L) ≤
      density (blocked n) (primesTo (cutoff j)) * (1/2^123) := by
  let S := primesTo (cutoff j)
  have hw : weight (blocked n) S ≤ 2^(120*j) := all_weight n j (Subset.refl _)
  have hd : 1 ≤ 2^(120*j)*density (blocked n) S :=
    density_lower j (Straight.sieve_primes n _)
  have he : small j * weight (blocked n) S ≤ density (blocked n) S/2^124 := by
    rw [small,show 240*j+124 = 120*j+120*j+124 by omega,pow_add,pow_add]
    apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
    field_simp
    linarith only [hd]
  have hp := density_pos (valid_set n (Subset.refl S : S ⊆ primesTo (cutoff j)))
  have hf : (2:ℚ)^L*density (blocked n) S/rate^s ≤ density (blocked n) S/2^124 := by
    unfold rate
    rw [← pow_mul]
    have hg := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk
    rw [pow_add] at hg
    field_simp
    linarith only [hg]
  unfold amount
  change small j * weight (blocked n) S + 2^L*density (blocked n) S/rate^s ≤
    density (blocked n) S * (1/2^123)
  linarith only [he,hf]

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

def entry (b m : ℕ) : ℚ :=
  if m < b/m then (chi 1 m:ℚ) else if m = b/m then (chi 1 m:ℚ)/2 else 0

def beyond (n Z X i : ℕ) : ℚ :=
  ∑ m ∈ rdiv Z (Sift.residual n i) with X < m, entry (Sift.residual n i) m

theorem entry_le (b m : ℕ) : |entry b m| ≤ 1 := by
  have hh : |(chi 1 m:ℚ)| = 1 := by unfold chi; split <;> norm_num
  unfold entry
  split
  · exact hh.le
  split
  · rw [abs_div,hh]; norm_num
  · norm_num

theorem beyond_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K) (X i : ℕ) :
    |beyond n Z X i| ≤ 2^K := by
  have hd := rdiv_card hz (SplitSieve.res_pos n i)
    (show Sift.residual n i ≤ Z^K by unfold Sift.residual; omega)
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun _ _ => entry_le ..)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem beyond_far (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) (X : ℕ) :
    (beyond n Z X i:ℝ) = Straight.far X (Sift.residual n i) := by
  have he : rdiv Z (Sift.residual n i) = (Sift.residual n i).divisors :=
    filter_true_of_mem (fun _ hm => rough_of_dvd (Straight.pool_rough hn hi)
      (Nat.mem_divisors.mp hm).1)
  rw [beyond,he,Rat.cast_sum,Straight.far]
  exact sum_congr rfl fun _ _ => by simp [entry,Straight.halfVal,apply_ite (Rat.cast : ℚ → ℝ)]


theorem flat_small (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hl : K+124 ≤ 256*s)
    (hg : flat H (cutoff j) (4*s) (beyond n (cutoff j) X) (small j)) :
    |∑ i ∈ Straight.pool n H (cutoff j), Straight.far X (Sift.residual n i)| ≤
      Straight.scale n H (cutoff j) * (1/2^123) := by
  have ha : 0 ≤ small j := by unfold small; positivity
  have he := multi_flat ha (by positivity : (0:ℚ) ≤ 2^K)
    (fun i _ => beyond_le (cutoff_le j) hk X i) hg hh hs n
  have hv := he.trans (mul_le_mul_of_nonneg_left (amount_flat n hl) (by positivity))
  have hu := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs,Rat.cast_sum] at hu
  change |∑ i ∈ Straight.pool n H (cutoff j), (beyond n (cutoff j) X i:ℝ)| ≤ _ at hu
  rw [sum_congr rfl (fun i hi => beyond_far hn hi X)] at hu
  push_cast at hu
  unfold Straight.scale Straight.delta Straight.pool
  rw [mul_assoc]
  exact hu

theorem scale_lower (j n : ℕ) (hh : 2^(120*j+124) ≤ H) :
    (2:ℝ)^124 ≤ Straight.scale n H (cutoff j) := by
  have he := mul_le_mul_of_nonneg_right (Straight.delta_lower n j)
    (show (0:ℝ) ≤ 2^124 by positivity)
  rw [one_mul,mul_right_comm,← pow_add] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh)
    (Straight.delta_pos n (cutoff j)).le)


theorem failure_line (hn : (4*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hs : 120*2^257+124 ≤ s)
    (hh : (cutoff j)^(4*s+498) ≤ H) (hl : K+124 ≤ 256*s)
    (hr : Straight.Ready j K) (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
      H/(m:ℚ) * small j < |∑ i ∈ line H m r, beyond n (cutoff j) X i| := by
  suffices h : ¬flat H (cutoff j) (4*s) (beyond n (cutoff j) X) (small j) by
    unfold flat at h
    push Not at h
    exact h
  intro hg
  have h₁ := (abs_le.mp (flat_small
    ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hk hs hh hl hg)).1
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have h₂ := Straight.interval_far hn hf
    ((Nat.pow_le_pow_right hz (by omega : 1010 ≤ 4*s+498)).trans hh) hr hk hx hx'
  have hb : 2^(120*j+124) ≤ H := by
    apply le_trans _ ((Nat.pow_le_pow_right hz (by omega : 498 ≤ 4*s+498)).trans hh)
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  linarith only [h₁,h₂,scale_lower j n hb]

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

def span (s j : ℕ) := (cutoff j)^(30*s)
def threshold (s j : ℕ) := (4*span s j)^4

theorem index_le (j : ℕ) : j ≤ cutoff j := by
  have he : j < 2^j := Nat.lt_two_pow_self
  exact he.le.trans (Nat.pow_le_pow_right (by decide) he.le)

theorem threshold_large (hs : 0 < s) (j : ℕ) : j ≤ threshold s j := by
  have hu : cutoff j ≤ span s j := Nat.le_self_pow (by omega : 30*s ≠ 0) _
  exact (index_le j).trans (hu.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)))

theorem ready_eventually (K : ℕ) : ∃ J, ∀ j ≥ J, Straight.Ready j K := by
  have hz : Filter.Tendsto (fun j => (cutoff j:ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ))
      (fun j => by exact_mod_cast index_le j) tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hz
  apply Filter.eventually_atTop.mp
  filter_upwards [hl.eventually (Filter.eventually_ge_atTop (1:ℝ)),
    hl.eventually (Filter.eventually_ge_atTop (4*Straight.budget 10*40^20)),
    hz.eventually (Filter.eventually_ge_atTop ((2:ℝ)^130*((K:ℝ)+1)*2^K))]
    with j h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

theorem span_cap (hs : 11 ≤ s) (hn : n < threshold s (j+1)) :
    8*n+1 ≤ (cutoff j)^(241*s) := by
  have ht : n < 256*(cutoff j)^(240*s) := by
    rw [threshold,span,cutoff_succ,mul_pow,← pow_mul,← pow_mul,
      show 2*(30*s*4) = 240*s by omega] at hn
    exact hn
  have hz := cutoff_le j
  have he : 2048 ≤ (cutoff j)^s :=
    (Nat.pow_le_pow_left (by omega : 2 ≤ cutoff j) 11).trans
      (Nat.pow_le_pow_right (by omega) hs)
  rw [show 241*s = s+240*s by omega,pow_add]
  exact le_trans (by omega : 8*n+1 ≤ 2048*(cutoff j)^(240*s)) (Nat.mul_le_mul_right _ he)


def deviation (s j n X : ℕ) :=
  ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
    (span s j:ℚ)/(m:ℚ) * small j <
      |∑ i ∈ line (span s j) m r, beyond n (cutoff j) X i|

theorem scale_failure (hs : 120*2^257+124 ≤ s)
    (hr : Straight.Ready j (241*s))
    (hn : threshold s j ≤ n) (hn' : n < threshold s (j+1)) (hf : ¬ GoalAt n) :
    ∀ X, 0 < X → X ≤ (cutoff j)^10 → deviation s j n X := by
  intro X hx hx'
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  exact failure_line hn hf (span_cap (by omega) hn') hs
    (Nat.pow_le_pow_right hz (by omega : 4*s+498 ≤ 30*s))
    (by omega) hr hx hx'

theorem large_failure (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 → deviation s j n X := by
  obtain ⟨J,hJ⟩ := ready_eventually (241*s)
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (threshold s) (threshold_large (by omega)) hn
  exact ⟨j,hj,hl,hu,scale_failure hs (hJ j hj) hl hu hf⟩

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def leftEnd (R L k : ℕ) := (L+k)*R/L
def rightEnd (D R L k : ℕ) := (D*L-1)/((L+k)*R)
def overlap (D R L b m k : ℕ) :=
  m ≤ leftEnd R L k ∧ b/m ≤ rightEnd D R L k

theorem leftEnd_iff (hL : 0 < L) :
    m ≤ leftEnd R L k ↔ L*m ≤ (L+k)*R := by
  rw [leftEnd,Nat.le_div_iff_mul_le hL,mul_comm]

theorem rightEnd_iff (hD : 0 < D) (hR : 0 < R) (hL : 0 < L) :
    m ≤ rightEnd D R L k ↔ (L+k)*R*m < D*L := by
  rw [rightEnd,Nat.le_div_iff_mul_le (by positivity),mul_comm m]
  have : 0 < D*L := by positivity
  omega

theorem covers (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hm : m ∣ b) (k : ℕ) :
    m ≤ leftEnd R L k ∨ b/m ≤ rightEnd D R L k := by
  rw [leftEnd_iff hL,rightEnd_iff (hb.trans_le hb') hR hL]
  apply or_iff_not_imp_left.mpr
  intro h
  have hp := Nat.pos_of_dvd_of_pos hm hb
  have hq := Nat.div_pos (Nat.le_of_dvd hb hm) hp
  calc
    _ < L*m*(b/m) := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) hq
    _ = b*L := by rw [mul_assoc,Nat.mul_div_cancel' hm,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hb'

theorem one_overlap (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (hm : m ∣ b)
    (hk : k < L) (hl : l < L) (h₁ : overlap D R L b m k)
    (h₂ : overlap D R L b m l) : k = l := by
  suffices h : ∀ a c, c < L → overlap D R L b m a → overlap D R L b m c → c ≤ a by
    exact le_antisymm (h l k hk h₂ h₁) (h k l hl h₁ h₂)
  intro a c hc ha hc'
  by_contra! ht
  have he := (leftEnd_iff hL).mp ha.1
  have hf := (rightEnd_iff (hb.trans_le hb') hR hL).mp hc'.2
  have hv := Nat.mul_lt_mul_of_pos_right hf (Nat.pos_of_dvd_of_pos hm hb)
  rw [mul_assoc _ (b/m),Nat.div_mul_cancel hm] at hv
  have hy := (Nat.mul_le_mul_right (D-b) (by omega : L+c ≤ 2*L)).trans hg
  rw [Nat.mul_sub] at hy
  have hz : (L+a)*D ≤ (L+c)*b := by
    have hh := Nat.mul_le_mul_right D (by omega : L+a+1 ≤ L+c)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hu := Nat.mul_le_mul_right R hz
  nlinarith only [hu,hv,Nat.mul_le_mul_left D he]


def pref (Y m : ℕ) : ℝ := if m ≤ Y then (chi 1 m:ℝ) else 0
def defect (D R L b m k : ℕ) : ℝ :=
  pref (leftEnd R L k) m + pref (rightEnd D R L k) (b/m) - (chi 1 m:ℝ)

theorem defect_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (ho : b%8=1) (hm : m ∣ b) :
    ∑ k ∈ range L, |defect D R L b m k| ≤ 1 := by
  have h (k : ℕ) : |defect D R L b m k| =
      if overlap D R L b m k then (1:ℝ) else 0 := by
    have he := covers hR hL hb hb' hm k
    have hi : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
    rw [defect,pref,pref,Straight.complement_chi ho hm,overlap]
    by_cases ha : m ≤ leftEnd R L k <;> by_cases hc : b/m ≤ rightEnd D R L k
    · simp [ha,hc,hi]
    · simp [ha,hc]
    · simp [ha,hc]
    · tauto
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ht : #{k ∈ range L | overlap D R L b m k} ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    exact one_overlap hR hL hb hb' hg hm (mem_range.mp hk) (mem_range.mp hl) hk' hl'
  exact_mod_cast ht

theorem paired_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (ho : b%8=1) :
    ∑ k ∈ range L, |near (leftEnd R L k) b + near (rightEnd D R L k) b -
      (sigma 1 b:ℝ)| ≤ b.divisors.card := by
  have hu (Y : ℕ) : near Y b = ∑ m ∈ b.divisors, pref Y m := by
    rw [Straight.near,sum_filter]; rfl
  have hv (Y : ℕ) : near Y b = ∑ m ∈ b.divisors, pref Y (b/m) := by
    rw [hu]
    have he (m : ℕ) (hm : m ∈ b.divisors) : b/m ∈ b.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1,hb.ne'⟩
    have hi (m : ℕ) (hm : m ∈ b.divisors) : b/(b/m) = m :=
      Nat.div_div_self (Nat.mem_divisors.mp hm).1 hb.ne'
    exact (sum_bij' (fun m _ => b/m) (fun m _ => b/m) he he hi hi (fun _ _ => rfl)).symm
  have he (k : ℕ) : near (leftEnd R L k) b + near (rightEnd D R L k) b -
      (sigma 1 b:ℝ) = ∑ m ∈ b.divisors, defect D R L b m k := by
    rw [hu,hv,sigma,Int.cast_sum,← sum_add_distrib,← sum_sub_distrib]
    rfl
  simp_rw [he]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))
  rw [sum_comm]
  exact (sum_le_sum (fun m hm =>
    defect_sum hR hL hb hb' hg ho (Nat.mem_divisors.mp hm).1)).trans_eq (by simp)

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def window (n Z X Y i : ℕ) : ℚ :=
  ∑ m ∈ rdiv Z (Sift.residual n i) with X < m ∧ m ≤ Y, (chi 1 m:ℚ)

theorem window_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K) (X Y i : ℕ) :
    |window n Z X Y i| ≤ 2^K := by
  have hd := rdiv_card hz (SplitSieve.res_pos n i)
    (show Sift.residual n i ≤ Z^K by unfold Sift.residual; omega)
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (m : ℕ) : |(chi 1 m:ℚ)| = 1 := by unfold chi; split <;> norm_num
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem pool_div (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) :
    rdiv Z (Sift.residual n i) = (Sift.residual n i).divisors :=
  filter_true_of_mem (fun _ hm => rough_of_dvd (Straight.pool_rough hn hi)
    (Nat.mem_divisors.mp hm).1)

theorem window_near (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) (h : X ≤ Y) :
    (window n Z X Y i:ℝ) = near Y (Sift.residual n i) - near X (Sift.residual n i) := by
  rw [window,pool_div hn hi,Rat.cast_sum,Straight.near,Straight.near,
    sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases ht : m ≤ X
  · simp [ht,ht.trans h,not_lt.mpr ht]
  simp [ht,lt_of_not_ge ht]

def prefixTotal (n H Z X : ℕ) := ∑ i ∈ Straight.pool n H Z, near X (Sift.residual n i)

theorem window_flat (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hl : K+124 ≤ 256*s) (h : X ≤ Y)
    (hg : flat H (cutoff j) (4*s) (window n (cutoff j) X Y) (small j)) :
    |prefixTotal n H (cutoff j) Y - prefixTotal n H (cutoff j) X| ≤
      Straight.scale n H (cutoff j) * (1/2^123) := by
  have ha : 0 ≤ small j := by unfold small; positivity
  have he := multi_flat ha (by positivity : (0:ℚ) ≤ 2^K)
    (fun i _ => window_le (cutoff_le j) hk X Y i) hg hh hs n
  have hv := he.trans (mul_le_mul_of_nonneg_left (amount_flat n hl) (by positivity))
  have hu := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs,Rat.cast_sum] at hu
  change |∑ i ∈ Straight.pool n H (cutoff j), (window n (cutoff j) X Y i:ℝ)| ≤ _ at hu
  rw [sum_congr rfl (fun i hi => window_near hn hi h),sum_sub_distrib] at hu
  push_cast at hu
  unfold Straight.scale Straight.delta prefixTotal Straight.pool
  rw [mul_assoc]
  exact hu

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

theorem pool_card (hh : (cutoff j)^498 ≤ H) (n : ℕ) :
    ((Straight.pool n H (cutoff j)).card:ℝ) ≤ 2*Straight.scale n H (cutoff j) := by
  have hv := (sieve_half (a:=phase n) (m:=2) (Straight.sieve_primes n _)
    (fun p hp => (Nat.coprime_primes (mem_primesTo.mp hp).2.1 Nat.prime_two).mpr
      (mem_primesTo.mp hp).2.2) hh).2
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  push_cast at he
  have hn := Straight.scale_nn n H (cutoff j)
  unfold Straight.scale Straight.delta at hn
  unfold Straight.pool candidates Straight.scale Straight.delta
  linarith only [he,hn]

def discrepancy (n H Z D R L k : ℕ) : ℝ :=
  prefixTotal n H Z (leftEnd R L k) + prefixTotal n H Z (rightEnd D R L k) -
    ∑ i ∈ Straight.pool n H Z, (sigma 1 (Sift.residual n i):ℝ)

theorem total_disc (hn : (2*H)^4 ≤ n) (hR : 0 < R) (hL : 0 < L) (hz : 1 < Z)
    (hk : 8*n+1 ≤ Z^K)
    (hg : ∀ i < H, 2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∑ k ∈ range L, discrepancy n H Z (8*n+1) R L k ≤
      (Straight.pool n H Z).card * (2:ℝ)^K := by
  unfold discrepancy prefixTotal
  simp_rw [← sum_add_distrib,← sum_sub_distrib]
  rw [sum_comm]
  apply le_trans _ (le_of_eq (show (∑ _i ∈ Straight.pool n H Z, (2:ℝ)^K) =
    (Straight.pool n H Z).card * (2:ℝ)^K by simp))
  refine sum_le_sum fun i hi => ?_
  have hb : Sift.residual n i ≤ 8*n+1 := by unfold Sift.residual; omega
  have he := paired_sum hR hL (SplitSieve.res_pos n i) hb (hg i (Straight.pool_lt hi))
    (by unfold Sift.residual; omega)
  have ht := rdiv_card hz (SplitSieve.res_pos n i) (hb.trans hk)
  rw [pool_div hn hi] at ht
  exact (sum_le_sum (fun _ _ => le_abs_self _)).trans (he.trans (by exact_mod_cast ht))

theorem some_disc (hn : (2*H)^4 ≤ n) (hR : 0 < R) (hh : (cutoff j)^498 ≤ H)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hl : L = 2^(K+130))
    (hg : ∀ i < H, 2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∃ k < L, discrepancy n H (cutoff j) (8*n+1) R L k ≤
      Straight.scale n H (cutoff j)*(1/2^123) := by
  subst L
  have ht := total_disc hn hR (by positivity) (cutoff_le j) hk hg
  by_contra! h
  have he := sum_lt_sum_of_nonempty (show (range (2^(K+130))).Nonempty from ⟨0,mem_range.mpr (by positivity)⟩)
    (fun k hk => h k (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at he
  have hi := mul_le_mul_of_nonneg_right (pool_card hh n) (by positivity : (0:ℝ) ≤ 2^K)
  linarith only [he,ht,hi,mul_nonneg (Straight.scale_nn n H (cutoff j))
    (by positivity : (0:ℝ) ≤ 2^K)]


theorem endpoints (hR : 2 ≤ R) (hD : R^2 ≤ D) (hD' : D < (R+1)^2)
    (hX : 2*X ≤ R) (hk : k < L) :
    X ≤ leftEnd R L k ∧ leftEnd R L k ≤ 4*R ∧
      X ≤ rightEnd D R L k ∧ rightEnd D R L k ≤ 4*R := by
  have hr : 0 < R := by omega
  have hd : 0 < D := (show 0 < R^2 by positivity).trans_le hD
  have hl : 0 < L := by omega
  have hi : 0 < L*R := by positivity
  refine ⟨(leftEnd_iff hl).mpr (Nat.mul_le_mul (by omega) (by omega)),?_,
    (rightEnd_iff hd hr hl).mpr ?_,?_⟩
  · exact Nat.div_le_of_le_mul (by
      have hh := Nat.mul_le_mul_right R (by omega : L+k ≤ 4*L)
      nlinarith only [hh])
  · by_cases hx : X=0
    · rw [hx,mul_zero]; positivity
    have h₁ := Nat.mul_lt_mul_of_pos_right (by omega : L+k < 2*L)
      (show 0 < R*X by positivity)
    have h₂ := Nat.mul_le_mul_left (L*R) hX
    nlinarith only [h₁,h₂,Nat.mul_le_mul_right L hD]
  · apply Nat.div_le_of_le_mul
    apply Nat.sub_le_of_le_add
    have h₁ : D ≤ 4*R*R := by nlinarith
    have h₂ := Nat.mul_le_mul_left (4*R*R) (Nat.le_add_right L k)
    nlinarith only [h₂,Nat.mul_le_mul_right L h₁]

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

theorem prefix_lower (hn : (2*H)^4 ≤ n)
    (hh : (cutoff j)^1010 ≤ H) (hr : Straight.Ready j K) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hx : 0 < X) (hx' : X ≤ (cutoff j)^10) :
    Straight.scale n H (cutoff j) * (1/2^120) ≤ prefixTotal n H (cutoff j) X := by
  have hl : X*(cutoff j)^(256+744) ≤ H :=
    (Nat.mul_le_mul_right _ hx').trans (by rw [← pow_add]; exact hh)
  have ht : Real.log X ≤ 10 * Real.log (cutoff j) := by
    have he := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X) (by exact_mod_cast hx' :
      (X:ℝ) ≤ ↑((cutoff j)^10))
    rw [Nat.cast_pow,Real.log_pow] at he
    exact_mod_cast he
  exact (mul_le_mul_of_nonneg_left (Straight.margin hr) (Straight.scale_nn ..)).trans
    (Straight.near_lower (k:=20) hn hx hl (by decide) hr.1 (by norm_num) ht
      (by norm_num) (by rw [show (4:ℝ)*10=40 by norm_num]; exact hr.2.1) hk)

theorem fixed_failure (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n)
    (hk : 8*n+1 ≤ (cutoff j)^K) (hs : 120*2^257+124 ≤ s)
    (hh : (cutoff j)^(4*s+498) ≤ H) (hl : K+124 ≤ 256*s)
    (hr : Straight.Ready j K) (hx : 0 < X) (hx' : X ≤ (cutoff j)^10)
    (hR : 2*X ≤ R) (hD : R^2 ≤ 8*n+1) (hD' : 8*n+1 < (R+1)^2)
    (hg : ∀ i < H, 2*2^(K+130)*(8*n+1-Sift.residual n i) ≤ 8*n+1) :
    ∃ Y, X ≤ Y ∧ Y ≤ 4*R ∧ ∃ m ≤ (cutoff j)^(4*s), smooth (cutoff j) m ∧ ∃ r < m,
      H/(m:ℚ) * small j < |∑ i ∈ line H m r, window n (cutoff j) X Y i| := by
  by_contra! he
  have hu (Y : ℕ) (h : X ≤ Y) (h' : Y ≤ 4*R) := (abs_le.mp (window_flat hn hk hs hh hl h
    (fun m hm hs' r hr' => he Y h h' m hm hs' r hr'))).1
  have hz := lt_trans Nat.zero_lt_one (cutoff_le j)
  have hb := (Nat.pow_le_pow_right hz (by omega : 498 ≤ 4*s+498)).trans hh
  obtain ⟨k,hk',hk₀⟩ := some_disc hn (by omega : 0 < R) hb hk rfl hg
  obtain ⟨ha,ha',hc,hc'⟩ := endpoints (by omega) hD hD' hR hk'
  have hp := prefix_lower hn
    ((Nat.pow_le_pow_right hz (by omega : 1010 ≤ 4*s+498)).trans hh) hr hk hx hx'
  have hq : 2^(120*j+124) ≤ H := by
    apply le_trans _ hb
    rw [cutoff,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  unfold discrepancy at hk₀
  linarith only [hu _ ha ha',hu _ hc hc',hp,hk₀,scale_lower j n hq,Straight.pool_sigma hn hf (cutoff j)]

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def span' (s j : ℕ) := (cutoff j)^(30*s-1)

theorem expand_span (hs : 1 ≤ s) (j : ℕ) :
    span s j = cutoff j * span' s j := by
  unfold span span'
  rw [← pow_succ',Nat.sub_add_cancel (by omega)]

theorem gap_size (hn : (4*(Z*H))^4 ≤ n)
    (hl : L ≤ Z) (hi : i < H) :
    2*L*(8*n+1-Sift.residual n i) ≤ 8*n+1 := by
  have hi' : phase n + 2*i ≤ 2*H := by unfold phase; split <;> omega
  have he : 8*n+1-Sift.residual n i ≤ 8*(2*H)^4 := by
    have hu := Nat.pow_le_pow_left hi' 4
    unfold Sift.residual
    omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) he)
  have hh := Nat.mul_le_mul_right (H^4) (Nat.le_self_pow (by decide : 4 ≠ 0) Z)
  rw [mul_pow,mul_pow] at hn
  rw [mul_pow]
  nlinarith only [hh,hn,Nat.zero_le n]

theorem sqrt_size (hn : (2*H)^4 ≤ n) (hx : X ≤ H) :
    2*X ≤ (8*n+1).sqrt := by
  by_cases h : H=0
  · have : X=0 := by omega
    simp [this]
  apply Nat.le_sqrt.mpr
  have hl := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hx) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  nlinarith only [hl,hn,Nat.zero_le n]

theorem ready_bound (hr : Straight.Ready j K) : 2^(K+130) ≤ cutoff j := by
  have he : (2:ℝ)^(K+130) ≤ cutoff j := by
    rw [pow_add,mul_comm]
    apply le_trans _ hr.2.2
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by simp)
  exact_mod_cast he


def fixedDeviation (s j n X : ℕ) :=
  ∃ Y, X ≤ Y ∧ Y ≤ 4*(8*n+1).sqrt ∧ ∃ m ≤ (cutoff j)^(4*s),
    smooth (cutoff j) m ∧ ∃ r < m,
      (span' s j:ℚ)/(m:ℚ) * small j <
        |∑ i ∈ line (span' s j) m r, window n (cutoff j) X Y i|

theorem scale_fixed (hs : 120*2^257+124 ≤ s) (hr : Straight.Ready j (241*s))
    (hn : threshold s j ≤ n) (hn' : n < threshold s (j+1)) (hf : ¬GoalAt n) :
    ∀ X, 0 < X → X ≤ (cutoff j)^10 → fixedDeviation s j n X := by
  intro X hx hx'
  have hz := cutoff_le j
  have he := span_cap (by omega) hn'
  rw [threshold,expand_span (by omega)] at hn
  have hh : (2*span' s j)^4 ≤ n := by
    have hu := Nat.le_mul_of_pos_left (span' s j) (lt_trans Nat.zero_lt_one hz)
    exact (Nat.pow_le_pow_left (by omega) 4).trans hn
  have hX : X ≤ span' s j := hx'.trans
    (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ 30*s-1))
  exact fixed_failure hh hf he hs
    (Nat.pow_le_pow_right (by omega) (by omega : 4*s+498 ≤ 30*s-1))
    (by omega) hr hx hx' (sqrt_size hh hX) (by rw [sq]; exact Nat.sqrt_le _)
    (Nat.lt_succ_sqrt' _) (fun _ hi => gap_size hn (ready_bound hr) hi)

theorem large_fixed (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 → fixedDeviation s j n X := by
  obtain ⟨J,hJ⟩ := ready_eventually (241*s)
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu⟩ := greedy_step (threshold s) (threshold_large (by omega)) hn
  exact ⟨j,hj,hl,hu,scale_fixed hs (hJ j hj) hl hu hf⟩

end
end Bands


namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def modSet (Z X Y : ℕ) := {d ∈ Ioc X Y | Rough Z d}

def freq (n H m r a : ℕ) :=
  #{i ∈ line H m r | point n i%a ∈ blocked n a}

def signed (n H Z X Y m r : ℕ) :=
  ∑ a ∈ modSet Z X Y, (chi 1 a:ℚ)*freq n H m r a

def predict (n Z X Y : ℕ) :=
  ∑ a ∈ modSet Z X Y, Short.single 1 n a

theorem window_eq (hn : (2*H)^4 ≤ n) (hi : i < H) (X Y Z : ℕ) :
    window n Z X Y i =
      ∑ a ∈ modSet Z X Y, if point n i%a ∈ blocked n a then (chi 1 a:ℚ) else 0 := by
  rw [window,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [modSet,rdiv,mem_filter,mem_Ioc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨hd,hb⟩,hr⟩,hl,hu⟩
    exact ⟨⟨⟨hl,hu⟩,hr⟩,(Straight.block_iff (by omega) (phase_spec hn hi).1).mpr hd⟩
  · rintro ⟨⟨⟨hl,hu⟩,hr⟩,hd⟩
    exact ⟨⟨⟨(Straight.block_iff (by omega) (phase_spec hn hi).1).mp hd,
      (SplitSieve.res_pos n i).ne'⟩,hr⟩,hl,hu⟩

theorem signed_eq (hn : (2*H)^4 ≤ n) (X Y Z m r : ℕ) :
    signed n H Z X Y m r = ∑ i ∈ line H m r, window n Z X Y i := by
  rw [sum_congr rfl (fun i (hi : i ∈ line H m r) => window_eq hn
    (mem_range.mp (mem_filter.mp hi).1) X Y Z),sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,freq]


theorem signed_error (hz : 1 < Z) (hm : smooth Z m) (hr : r < m) (n H X Y : ℕ) :
    |signed n H Z X Y m r - (H/(m:ℚ))*predict n Z X Y| ≤
      ∑ a ∈ modSet Z X Y, ((blocked n a).card:ℚ) := by
  unfold signed predict
  rw [mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun a ha => ?_
  have he := (mem_filter.mp ha).2
  have ho := Straight.rough_odd hz he
  have hi : |(chi 1 a:ℚ)| = 1 := by unfold chi; split <;> norm_num
  rw [Short.single,if_pos ho,
    show (H/(m:ℚ))*((chi 1 a:ℚ)*(blocked n a).card/a) =
      (chi 1 a:ℚ)*((blocked n a).card*(H/↑(a*m:ℕ))) by push_cast; ring,
    ← mul_sub,abs_mul,hi,one_mul]
  exact line_block H n ho (rough_coprime he hm) hr

theorem large_signed (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 →
        ∃ Y, X ≤ Y ∧ Y ≤ 4*(8*n+1).sqrt ∧ ∃ m ≤ (cutoff j)^(4*s),
          smooth (cutoff j) m ∧ (∀ a ∈ modSet (cutoff j) X Y, a.Coprime m) ∧ ∃ r < m,
          (span' s j:ℚ)/(m:ℚ) * small j < |signed n (span' s j) (cutoff j) X Y m r| := by
  obtain ⟨J,hJ⟩ := large_fixed hs
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu,h⟩ := hJ n hn hf
  refine ⟨j,hj,hl,hu,?_⟩
  intro X hx hx'
  obtain ⟨Y,hy,hy',m,hm,ht,r,hr,he⟩ := h X hx hx'
  refine ⟨Y,hy,hy',m,hm,ht,fun _ ha => rough_coprime (mem_filter.mp ha).2 ht,r,hr,?_⟩
  have hb : span' s j ≤ span s j := by
    rw [expand_span (by omega)]
    exact Nat.le_mul_of_pos_left _ (lt_trans Nat.zero_lt_one (cutoff_le j))
  rw [signed_eq ((Nat.pow_le_pow_left (by omega : 2*span' s j ≤ 4*span s j) 4).trans hl)]
  exact he

end
end Bands

end A262954
