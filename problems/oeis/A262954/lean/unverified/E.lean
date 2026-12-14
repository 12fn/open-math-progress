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
    exact sq_ne_eight (t := v/2) (by nlinarith) t he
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
#print axioms eight_iff
