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
end A262954
#print axioms A262954.Count.density
#print axioms A262954.main_of_tail
#print axioms A262954.unbounded_progression
#print axioms A262954.least_failure
#print axioms A262954.gap_bound
#print axioms A262954.arbitrarily_large_gaps
#print axioms A262954.classify
