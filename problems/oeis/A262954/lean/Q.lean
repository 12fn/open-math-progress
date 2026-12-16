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
#print axioms square_pair
