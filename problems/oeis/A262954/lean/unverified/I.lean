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
#print axioms pair_iff
#check Nat.exists_infinite_primes
#check Nat.exists_infinite_primes_modEq
#check Nat.forall_exists_prime_gt_and_modEq
#check Nat.chineseRemainder
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfList
#check Nat.ModEq.add_mul_right
#check Nat.ModEq.of_dvd
#check Nat.ModEq.dvd_iff
#check Nat.modEq_iff_dvd'
#check Nat.ModEq.add_mul_right_right
#check Nat.Prime.coprime_pow_of_not_dvd
#check Nat.Coprime.pow_right
#check Nat.Coprime.mul_right
#check Nat.Coprime.pow_left
#check Nat.coprime_iff_isRelPrime
