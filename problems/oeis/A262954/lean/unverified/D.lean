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
#print axioms least_failure
#print axioms fourth_check
