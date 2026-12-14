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
#print axioms gaussian_turn
