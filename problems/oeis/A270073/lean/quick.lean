import Mathlib

namespace FourSquareRefinement

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]

lemma scale {n : ℕ} (s : ℕ) (h : Good n) : Good (s^2 * n) := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := h
  refine ofInt ((s:ℤ)*x) (s*y) (s*z) (s*w) (s*t) (by positivity) ?_ ?_
  · push_cast
    rw [hn]
    ring
  · linear_combination (s:ℤ)^2 * ht

lemma ofSquarefree (h : ∀ n : ℕ, Squarefree n → Good n) (n : ℕ) : Good n := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree n
  exact scale b (h a ha)


lemma center (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2*(b-a*k) ∧ 2*(b-a*k) ≤ a := by
  let k := b / a
  have h : b % a + a*k = b := Int.emod_add_mul_ediv b a
  have h₀ := Int.emod_nonneg b ha.ne'
  have h₁ := Int.emod_lt_of_pos b ha
  by_cases h₂ : 2*(b-a*k) ≤ a
  · exact ⟨k, by omega, h₂⟩
  · refine ⟨k+1, ?_⟩
    rw [mul_add, mul_one]
    omega


def ReducedRep (D n : ℤ) : Prop :=
  ∃ a b c u v : ℤ, 0 < a ∧ 0 ≤ b ∧ 2*b ≤ a ∧ a ≤ c ∧ 3*a^2 ≤ 4*D ∧
    a*c = D+b^2 ∧ n = a*u^2+2*b*u*v+c*v^2

lemma reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a)
    (hd : a*c = D+b^2) (hn : n = a*u^2+2*b*u*v+c*v^2) : ReducedRep D n := by
  obtain ⟨k,hk,hk'⟩ := center a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  let t := u+k*v
  have h₁ : a*s = D+r^2 := by unfold s r; linear_combination hd
  have h₂ : n = a*t^2+2*r*t*v+s*v^2 := by unfold s r t; linear_combination hn
  rcases lt_or_ge s a with hsa|has
  · have hs : 0 < s := pos_of_mul_pos_right (by rw [h₁]; positivity : 0 < a*s) ha.le
    exact reduceForm hD s r a v t hs (by rw [mul_comm, h₁]) (by rw [h₂]; ring)
  · have hbound : 3*a^2 ≤ 4*D := by
      change -a ≤ 2*r at hk
      change 2*r ≤ a at hk'
      nlinarith [mul_nonneg (show 0 ≤ a+2*r by omega) (show 0 ≤ a-2*r by omega)]
    rcases le_total 0 r with hr|hr
    · exact ⟨a,r,s,t,v,ha,hr,hk',has,hbound,h₁,h₂⟩
    · exact ⟨a,-r,s,-t,v,ha,neg_nonneg.mpr hr,by change -a ≤ 2*r at hk; omega,
        has,hbound,by rw [neg_sq,h₁],by rw [h₂]; ring⟩
termination_by a.toNat
decreasing_by omega


lemma reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D)
    (h : IsSquare (-(D : ZMod n))) : ReducedRep D n := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := h
  have hd : (n : ℤ) ∣ D+(r.val : ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr, add_neg_cancel]
  obtain ⟨c,hc⟩ := hd
  exact reduceForm hD n r.val c 1 0 (by exact_mod_cast hn) hc.symm (by ring)

lemma ofTwoSquares {n u v : ℕ} (hn : n = u^2 + v^2) : Good n :=
  ofInt 0 u v 0 0 (by simp) (by rw [hn]; push_cast; ring) (by ring)

lemma ofRootTwo {n : ℕ} (hn : 0 < n) (h : IsSquare (-2 : ZMod n)) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,_,hbound,hd,he⟩ :=
    reducedOfRoot (D := 2) hn (by decide) (by simpa)
  have : a = 1 := by nlinarith
  subst a
  have : b = 0 := by omega
  subst b
  have : c = 2 := by norm_num at hd; exact hd
  subst c
  exact ofInt v v u 0 v (mul_self_nonneg _) (by rw [he]; ring) (by ring)


lemma smallForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hbound : 3*a^2 ≤ 4*D) (hd : a*c = D+b^2)
    (hs : D = 5 ∨ D = 10 ∨ D = 14) :
    (a = 1 ∧ b = 0 ∧ c = D) ∨
    (D = 5 ∧ a = 2 ∧ b = 1 ∧ c = 3) ∨
    (D = 10 ∧ a = 2 ∧ b = 0 ∧ c = 5) ∨
    (D = 14 ∧ a = 2 ∧ b = 0 ∧ c = 7) ∨
    (D = 14 ∧ a = 3 ∧ b = 1 ∧ c = 5) := by
  have h₁ : a ≤ 4 := by nlinarith [show D ≤ 14 by omega]
  have h₂ : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hd ⊢ <;> omega


lemma ofRootTen {n : ℕ} (hn : 0 < n) (h : IsSquare (-10 : ZMod n))
    (h₅ : ¬IsSquare (n : ZMod 5)) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 10) hn (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exfalso
    apply h₅
    refine ⟨u, ?_⟩
    have hh := congrArg (fun x : ℤ => (x : ZMod 5)) he
    push_cast at hh
    rw [hh, show (10 : ZMod 5) = 0 by decide]
    ring
  · exact ofInt |u| (2*|v|) |u| (-|v|) 0 (by positivity)
      (by rw [he]; ring_nf; simp [sq_abs]) (by ring)


lemma ofRootFourteen {n : ℕ} (hn : 0 < n) (h : IsSquare (-14 : ZMod n))
    (h₇ : ¬IsSquare (n : ZMod 7)) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 14) hn (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exfalso
    apply h₇
    refine ⟨u, ?_⟩
    have hh := congrArg (fun x : ℤ => (x : ZMod 7)) he
    push_cast at hh
    rw [hh, show (14 : ZMod 7) = 0 by decide]
    ring
  · exact ofInt (|u|+|v|) (2*|v|) (|u|-|v|) (-|v|) (2*|v|) (by positivity)
      (by rw [he]; ring_nf; simp [sq_abs]) (by ring)
  · exact ofInt u u (u+v) (2*v) (u+2*v) (mul_self_nonneg _) (by rw [he]; ring) (by ring)

lemma ofRootFive {n : ℕ} (hn : 0 < n) (h : IsSquare (-5 : ZMod n))
    (h₅ : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 5) hn (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ofInt 0 u (2*v) v (2*v) (by simp) (by rw [he]; ring) (by ring)
  · have hh := congrArg (fun x : ℤ => (x : ZMod 5)) he
    push_cast at hh
    rw [hh] at h₅
    have hbad : ∀ i j : ZMod 5, ¬ (2*i^2+2*1*i*j+3*j^2 = 1 ∨ 2*i^2+2*1*i*j+3*j^2 = 4) :=
      by decide
    exact False.elim (hbad u v h₅)


lemma rootTenPrime {p : ℕ} [Fact p.Prime] (hp : p % 8 = 7)
    (h₅ : ¬IsSquare (p : ZMod 5)) : IsSquare (-10 : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hs : legendreSym p (-2) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : legendreSym p 5 = -1 := by
    have hq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 5) (q := p) (by decide) hp2)
    have hr := (legendreSym.eq_neg_one_iff' p (a := 5)).mpr (mt hq.mpr h₅)
    simpa using hr
  by_contra h
  have h' := (legendreSym.eq_neg_one_iff p (a := -2*5)).mpr (by norm_num; exact h)
  rw [legendreSym.mul, hs, ht] at h'
  norm_num at h'

lemma goodPrime {p : ℕ} (hp : p.Prime) (hp₁ : p % 40 ≠ 31) (hp₂ : p % 40 ≠ 39) :
    Good p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h₄ : p % 4 ≠ 3
  · obtain ⟨u,v,h⟩ := Nat.Prime.sq_add_sq h₄
    exact ofTwoSquares h.symm
  by_cases h₈ : p % 8 = 3
  · exact ofRootTwo hp.pos ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (.inr h₈))
  have h₅ : p % 5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
  have hs : ¬IsSquare (p : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    have hh : ∀ a : ZMod 5, (2 : ZMod 5) ≠ a*a ∧ (3 : ZMod 5) ≠ a*a := by decide
    rintro ⟨r,hr⟩
    rcases (show p % 5 = 2 ∨ p % 5 = 3 by omega) with h|h
    · exact (hh r).1 (by simpa [h] using hr)
    · exact (hh r).2 (by simpa [h] using hr)
  exact ofRootTen hp.pos (rootTenPrime (by omega) hs) hs


lemma divideSquare {d m : ℕ} (hd : Squarefree d) (hm : 0 < m)
    {t : ℤ} (h : (m : ℤ)^2 * d ∣ t^2) : (m : ℤ) * d ∣ t := by
  have h' : (m:ℤ)^2 ∣ t^2 := dvd_trans (dvd_mul_right _ _) h
  obtain ⟨s,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h'
  rw [mul_pow, mul_dvd_mul_iff_left (by positivity : (m:ℤ)^2 ≠ 0)] at h
  rw [Int.natCast_dvd, Int.natAbs_pow] at h
  exact mul_dvd_mul_left _ (Int.natCast_dvd.mpr (hd.isRadical 2 _ h))

lemma coprimeLinear {a b : ℤ} (hab : IsCoprime a b) (r s : ℤ)
    (h : a*r = b*s) : ∃ k : ℤ, r = k*b ∧ s = k*a := by
  obtain ⟨u,v,huv⟩ := hab
  refine ⟨u*s+v*r, ?_, ?_⟩
  · linear_combination u*h - r*huv
  · linear_combination -v*h - s*huv


def BinaryFamily (n : ℕ) : Prop :=
  ∃ d m a b e f k : ℤ, 0 ≤ (d*m^2*a)*(d*e^2*a+k*b) ∧
    4*(n:ℤ) = 4*(d*m^2)^2*(a^2+b^2) + 4*(d*e^2*a+k*b)^2 +
      (d*f^2*b+(2*d*e*f-k)*a)^2

lemma ofFamily {n : ℕ} (h : BinaryFamily n) : Good n := by
  obtain ⟨d,m,a,b,e,f,k,hxy,hn⟩ := h
  let l := d*f^2*b+(2*d*e*f-k)*a
  have h₁ : (2:ℤ)^2 ∣ l^2 := by
    refine ⟨(n:ℤ) - (d*m^2)^2*(a^2+b^2) - (d*e^2*a+k*b)^2, ?_⟩
    unfold l
    linear_combination -hn
  obtain ⟨w,hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h₁
  unfold l at hw
  rw [hw] at hn
  refine ofInt (d*m^2*a) (d*e^2*a+k*b) (d*m^2*b) w (d*m*(e*a+f*b)) hxy ?_ ?_
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hn
  · linear_combination -d*m^2*b * hw


lemma parameterize {d m : ℕ} (hd : Squarefree d) (hm : 0 < m)
    {a b : ℤ} (hab : IsCoprime a b) (y w t : ℤ)
    (ht : (d:ℤ)*m^2*a*y + 2*(d*m^2*b)*w = t^2) :
    ∃ e f k : ℤ, y = d*e^2*a+k*b ∧ 2*w = d*f^2*b+(2*d*e*f-k)*a := by
  have hn : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  obtain ⟨s,hs⟩ := divideSquare hd hm (t := t) ⟨a*y+2*b*w, by rw [← ht]; ring⟩
  have h : a*y+2*b*w = (d:ℤ)*s^2 := by
    apply mul_left_cancel₀ (by positivity : (d:ℤ)*m^2 ≠ 0)
    rw [hs] at ht
    linear_combination ht
  obtain ⟨u,v,huv⟩ := hab
  let e := s*u
  let f := s*v
  have he : s = e*a+f*b := by unfold e f; linear_combination -s*huv
  rw [he] at h
  obtain ⟨k,hk,hk'⟩ := coprimeLinear ⟨u,v,huv⟩ (y-d*e^2*a)
    (2*d*e*f*a+d*f^2*b-2*w) (by linear_combination h)
  refine ⟨e,f,k,?_,?_⟩
  · linear_combination hk
  · linear_combination -hk'


lemma familyOfGood {n : ℕ} (h : Good n) : BinaryFamily n := by
  obtain ⟨x,y,z,w,_,hw,hn,t,ht⟩ := h
  by_cases hz : Nat.gcd x z = 0
  · have hx := Nat.gcd_eq_zero_iff.mp hz
    obtain ⟨rfl,rfl⟩ := hx
    have : w = 0 := by simpa using hw
    subst w
    exact ⟨1,0,0,1,0,0,y,by simp,by rw [hn]; ring⟩
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.exists_coprime x z
  obtain ⟨d,m,_,hm,hg,hd⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hz)
  have hx : (x:ℤ) = (d:ℤ)*m^2*a := by
    rw [← hg] at ha
    exact_mod_cast (show x = d*m^2*a by rw [ha]; ring)
  have hz' : (z:ℤ) = (d:ℤ)*m^2*b := by
    rw [← hg] at hb
    exact_mod_cast (show z = d*m^2*b by rw [hb]; ring)
  rw [hx,hz',← sq] at ht
  obtain ⟨e,f,k,hy,h2w⟩ := parameterize hd hm hab.isCoprime y w t ht
  refine ⟨d,m,a,b,e,f,k,?_,?_⟩
  · rw [← hx,← hy]
    positivity
  · rw [← h2w,← hy,hn,hx,hz']
    ring

theorem family_iff (n : ℕ) : BinaryFamily n ↔ Good n := ⟨ofFamily, familyOfGood⟩


lemma combineRoots {m n : ℕ} {D : ℤ} (hc : m.Coprime n)
    (h₁ : IsSquare (D : ZMod m)) (h₂ : IsSquare (D : ZMod n)) :
    IsSquare (D : ZMod (m*n)) := by
  rw [← map_intCast (ZMod.chineseRemainder hc).symm D]
  apply IsSquare.map
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  exact ⟨(u,v), Prod.ext hu hv⟩


lemma localRoots {n : ℕ} (hs : Squarefree n) (D : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → IsSquare (D : ZMod p)) : IsSquare (D : ZMod n) := by
  induction n using induction_on_primes with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p m hp ih =>
    have hc : p.Coprime m := by
      by_contra hh
      exact hp.not_isUnit (hs p (mul_dvd_mul_left p (hp.dvd_iff_not_coprime.mpr hh)))
    exact combineRoots hc (h p hp (dvd_mul_right _ _)) (ih hs.of_mul_right
      fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))

lemma primeObstruction {n : ℕ} (hs : Squarefree n) (D : ℤ)
    (h : ¬IsSquare (D : ZMod n)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (D : ZMod p) := by
  by_contra! hh
  exact h (localRoots hs D hh)


lemma middleForms {D a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hbound : 3*a^2 ≤ 4*D) (hd : a*c = D+b^2) (hs : D=85 ∨ D=130) :
    (a=1 ∧ b=0 ∧ c=D) ∨
    (D=85 ∧ a=2 ∧ b=1 ∧ c=43) ∨
    (D=85 ∧ a=5 ∧ b=0 ∧ c=17) ∨
    (D=85 ∧ a=10 ∧ b=5 ∧ c=11) ∨
    (D=130 ∧ a=2 ∧ b=0 ∧ c=65) ∨
    (D=130 ∧ a=5 ∧ b=0 ∧ c=26) ∨
    (D=130 ∧ a=10 ∧ b=0 ∧ c=13) := by
  have hcheck : ∀ x : Fin 14, ∀ y : Fin 7, ∀ t : Fin 2,
      let i : ℤ := x.val
      let j : ℤ := y.val
      let d : ℤ := if t.val = 0 then 85 else 130
      0 < i → 2*j ≤ i → i^2 ≤ d+j^2 → i ∣ d+j^2 →
        (i=1 ∧ j=0) ∨ (d=85 ∧ i=2 ∧ j=1) ∨ (d=85 ∧ i=5 ∧ j=0) ∨
        (d=85 ∧ i=10 ∧ j=5) ∨ (d=130 ∧ i=2 ∧ j=0) ∨ (d=130 ∧ i=5 ∧ j=0) ∨
        (d=130 ∧ i=10 ∧ j=0) := by decide +kernel
  have ha' : a ≤ 13 := by nlinarith [show D ≤ 130 by omega]
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, (if t.val = 0 then (85:ℤ) else 130) = D := by
    rcases hs with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  specialize hcheck ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ t
  simp only [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,ht] at hcheck
  specialize hcheck ha hab (by nlinarith) ⟨c,hd.symm⟩
  rcases hcheck with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at hd ⊢ <;> omega


lemma castForm {n : ℕ} {a b c u v : ℤ} (h : (n:ℤ) = a*u^2+2*b*u*v+c*v^2) (m : ℕ) :
    (n : ZMod m) = (a:ZMod m)*u^2+2*b*u*v+c*v^2 := by
  have ht := congrArg (fun x : ℤ => (x : ZMod m)) h
  push_cast at ht
  exact ht

lemma ofRoot85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85 : ZMod n))
    (hs : (n:ZMod 8)=1 ∨ (n:ZMod 8)=5 ∨ (n:ZMod 8)=6) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 85) hn (by decide) (by simpa)
  have cases := middleForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  have hn' := castForm he 8
  rw [hn'] at hs
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ofInt 0 u (9*v) (2*v) (6*v) (by simp) (by rw [he]; ring) (by ring)
  · have hc : ∀ i j : ZMod 8, let z := 2*i^2+2*1*i*j+43*j^2
                              ¬(z=1 ∨ z=5 ∨ z=6) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exact ofInt |u| (4*|v|) (2*|u|) (-|v|) 0 (by positivity)
      (by rw [he]; ring_nf; simp [sq_abs]) (by ring)
  · have hc : ∀ i j : ZMod 8, let z := 10*i^2+2*5*i*j+11*j^2
                              ¬(z=1 ∨ z=5 ∨ z=6) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim


lemma ofRoot130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130 : ZMod n))
    (hs : (n:ZMod 8)=5 ∨ (n:ZMod 8)=7) (h₅ : ¬IsSquare (n : ZMod 5)) : Good n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 130) hn (by decide) (by simpa)
  have cases := middleForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rw [castForm he 8] at hs
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hc : ∀ i j : ZMod 8, let z := 1*i^2+2*0*i*j+130*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · have hc : ∀ i j : ZMod 8, let z := 2*i^2+2*0*i*j+65*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exfalso
    apply h₅
    rw [castForm he 5]
    push_cast
    refine ⟨v,?_⟩
    rw [show (5 : ZMod 5) = 0 by decide, show (26 : ZMod 5) = 1 by decide]
    ring
  · exact ofInt (3*|u|) (2*|v|) |u| (-(3*|v|)) 0 (by positivity)
      (by rw [he]; ring_nf; simp [sq_abs]) (by ring)


structure Residual (n : ℕ) : Prop where
  sf : Squarefree n
  prime_case : n.Prime → n % 40 = 31 ∨ n % 40 = 39
  negOne : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3
  negTwo : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)
  negFive : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (-5 : ZMod p)
  negTen : ¬IsSquare (n : ZMod 5) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (-10 : ZMod p)
  negFourteen : ¬IsSquare (n : ZMod 7) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (-14 : ZMod p)

  neg85 : (n:ZMod 8)=1 ∨ (n:ZMod 8)=5 ∨ (n:ZMod 8)=6 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (-85 : ZMod p)
  neg130 : (n:ZMod 8)=5 ∨ (n:ZMod 8)=7 → ¬IsSquare (n : ZMod 5) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬IsSquare (-130 : ZMod p)

lemma residualOfFailure {n : ℕ} (hs : Squarefree n) (hf : ¬ Good n) : Residual n := by
  have hn := Nat.pos_of_ne_zero hs.ne_zero
  constructor
  · exact hs
  · intro hp
    by_contra! h
    exact hf (goodPrime hp h.1 h.2)
  · have h : ¬IsSquare (-1 : ZMod n) := by
      intro h
      obtain ⟨u,v,huv⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
      exact hf (ofTwoSquares huv)
    obtain ⟨p,hp,hpd,hq⟩ := primeObstruction hs (-1) (by simpa)
    have : Fact p.Prime := ⟨hp⟩
    push_cast at hq
    exact ⟨p,hp,hpd,not_ne_iff.mp (mt ZMod.exists_sq_eq_neg_one_iff.mpr hq)⟩
  · have h : ¬IsSquare (-2 : ZMod n) := mt (ofRootTwo hn) hf
    obtain ⟨p,hp,hpd,hq⟩ := primeObstruction hs (-2) (by simpa)
    have : Fact p.Prime := ⟨hp⟩
    push_cast at hq
    have hp' : p ≠ 2 := by
      rintro rfl
      exact hq ⟨0, by rw [zero_mul, neg_eq_zero]; exact ZMod.natCast_self 2⟩
    rw [ZMod.exists_sq_eq_neg_two_iff hp'] at hq
    have := hp.mod_two_eq_one_iff_ne_two.mpr hp'
    exact ⟨p,hp,hpd,by omega⟩
  · intro hr
    simpa using primeObstruction hs (-5) (fun h => hf (ofRootFive hn (by simpa using h) hr))
  · intro hr
    simpa using primeObstruction hs (-10) (fun h => hf (ofRootTen hn (by simpa using h) hr))
  · intro hr
    simpa using primeObstruction hs (-14) (fun h => hf (ofRootFourteen hn (by simpa using h) hr))

  · intro hr
    simpa using primeObstruction hs (-85) (fun h => hf (ofRoot85 hn (by simpa using h) hr))
  · intro hr ht
    simpa using primeObstruction hs (-130) (fun h => hf (ofRoot130 hn (by simpa using h) hr ht))

theorem reduceToResidual (h : ∀ n : ℕ, Residual n → BinaryFamily n) (n : ℕ) : Good n := by
  refine ofSquarefree ?_ n
  intro m hs
  by_contra hf
  exact hf (ofFamily (h m (residualOfFailure hs hf)))


structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  t : ℤ

namespace Point

def N (v : Point) := v.x^2+v.y^2+v.z^2+v.w^2
def Q (v : Point) := v.x*v.y+2*v.z*v.w-v.t^2
def dot (v u : Point) := v.x*u.x+v.y*u.y+v.z*u.z+v.w*u.w
def polar (v u : Point) := v.x*u.y+v.y*u.x+2*v.z*u.w+2*v.w*u.z-2*v.t*u.t
def comb (v u : Point) (a b : ℤ) : Point :=
  ⟨a*v.x+b*u.x,a*v.y+b*u.y,a*v.z+b*u.z,a*v.w+b*u.w,a*v.t+b*u.t⟩

lemma norm_comb (v u : Point) (a b : ℤ) :
    (v.comb u a b).N = a^2*v.N + 2*a*b*(v.dot u) + b^2*u.N := by
  simp only [N,comb,dot]
  ring

lemma cone_comb {v u : Point} (hv : v.Q=0) (hu : u.Q=0) (hp : v.polar u=0)
    (a b : ℤ) : (v.comb u a b).Q=0 := by
  simp only [Q,comb,polar] at *
  linear_combination a^2*hv + b^2*hu + a*b*hp

def reflect (v u : Point) (n s : ℤ) :=
  v.comb u (u.N-n) (2*(s*n-v.dot u))

def denominator (v u : Point) (n s : ℤ) :=
  s*(n+u.N)-2*v.dot u

lemma norm_reflect {v : Point} (u : Point) {n s : ℤ} (h : v.N=n*s^2) :
    (v.reflect u n s).N=n*(v.denominator u n s)^2 := by
  rw [reflect,norm_comb,denominator,h]
  ring

lemma distance {v : Point} (u : Point) {n s : ℤ} (h : v.N=n*s^2) :
    (v.comb u 1 (-s)).N=s*(v.denominator u n s) := by
  rw [norm_comb,denominator,h]
  ring


def Rep (v : Point) (n s : ℤ) : Prop :=
  v.Q=0 ∧ v.N=n*s^2 ∧ 0 ≤ v.x*v.y

def CanReflect (v : Point) (n s : ℤ) : Prop :=
  ∃ u : Point, u.Q=0 ∧ v.polar u=0 ∧ 0 < (v.comb u 1 (-s)).N ∧
    (v.comb u 1 (-s)).N < s^2 ∧ 0 ≤ (v.reflect u n s).x*(v.reflect u n s).y

lemma decrease {v : Point} {n s : ℤ} (hs : 0 < s) (hv : v.Rep n s)
    (hc : v.CanReflect n s) : ∃ m : ℤ, 0 < m ∧ m < s ∧ ∃ w : Point, w.Rep n m := by
  obtain ⟨u,hu,hp,h₁,h₂,hsgn⟩ := hc
  rw [distance u hv.2.1] at h₁ h₂
  refine ⟨v.denominator u n s,pos_of_mul_pos_right h₁ hs.le,?_,v.reflect u n s,
    cone_comb hv.1 hu hp _ _, norm_reflect u hv.2.1,hsgn⟩
  rw [sq] at h₂
  exact lt_of_mul_lt_mul_left h₂ hs.le

lemma two_blocked {v : Point} (hx : Odd v.x) (hy : Odd v.y)
    (hz : Odd v.z) (hw : Odd v.w) (n : ℤ) : ¬v.CanReflect n 2 := by
  rintro ⟨u,_,_,_,h,_⟩
  have bound {a : ℤ} (ha : Odd a) (b : ℤ) : 1 ≤ (1*a+ -2*b)^2 := by
    obtain ⟨r,hr⟩ := ha
    rcases (show 1 ≤ 1*a + -2*b ∨ 1*a + -2*b ≤ -1 by omega) with h|h <;> nlinarith
  simp only [comb,N] at h
  linarith [bound hx u.x,bound hy u.y,bound hz u.z,bound hw u.w]

lemma no_universal_reflection :
    ∃ n : ℤ, 0 < n ∧ ∃ v : Point, v.Rep n 2 ∧ ¬v.CanReflect n 2 := by
  refine ⟨31,by decide,⟨1,11,1,-1,3⟩,?_,two_blocked ?_ ?_ ?_ ?_ _⟩
  · unfold Rep Q N
    norm_num
  · exact ⟨0,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨-1,rfl⟩

end Point

structure LeastMultiplier (n m : ℕ) : Prop where
  positive : 0 < m
  rep : Good (n*m)
  least : ∀ k : ℕ, 0 < k → Good (n*k) → m ≤ k

lemma leastExists {n : ℕ} (hn : 0 < n) : ∃ m, LeastMultiplier n m := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ Good (n*k) := by
    refine ⟨n,hn,?_⟩
    exact ofInt n 0 0 0 0 (by simp) (by push_cast; ring) (by ring)
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun _ hp hg => Nat.find_min' h ⟨hp,hg⟩⟩

lemma primeLift {n m p r : ℕ} (hn : 0 < n) (h : LeastMultiplier n m)
    (hp : p ∣ n) (hr : 0 < r) (hg : Good (p*r)) : m ≤ n/p*r := by
  have hd := Nat.mul_div_cancel' hp
  have hq : 0 < n/p := Nat.pos_of_mul_pos_left (hd.symm ▸ hn : 0 < p*(n/p))
  apply h.least _ (Nat.mul_pos hq hr)
  have he : n*(n/p*r) = (n/p)^2*(p*r) := by
    rw [← mul_assoc,← mul_assoc,show n*(n/p) = (n/p)^2*p by
      calc n*(n/p) = (p*(n/p))*(n/p) := by rw [hd]
           _ = _ := by ring]
  rw [he]
  exact scale _ hg


lemma boundLift {n m p r : ℕ} (hn : 0 < n) (h : LeastMultiplier n m)
    (hp : p ∣ n) (hr : 0 < r) (hr' : 4*r < 3*p) (hg : Good (p*r)) : 4*m < 3*n := by
  have ha := primeLift hn h hp hr hg
  have hd := Nat.mul_div_cancel' hp
  have hq : 0 < n/p := Nat.pos_of_mul_pos_left (hd.symm ▸ hn : 0 < p*(n/p))
  nlinarith [Nat.mul_lt_mul_of_pos_left hr' hq]

lemma leastBound {n m : ℕ} (hn : 1 < n) (h : LeastMultiplier n m)
    (hl : ∀ d : ℕ, d<n → Good d) : m ≤ n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdiv := Nat.div_lt_self (show 0 < n by omega) hp.one_lt
  apply h.least _ hp.pos
  have he : n*n.minFac = n.minFac^2*(n/n.minFac) := by
    rw [sq,mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd _), mul_comm]
  rw [he]
  exact scale _ (hl _ hdiv)

lemma coprimeOfSmall {n m : ℕ} (hm : 0 < m) (h : m < n.minFac) : n.Coprime m := by
  by_contra hh
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hh)
  obtain ⟨hpn,hpm⟩ := Nat.dvd_gcd_iff.mp hg
  exact (not_le.mpr h) ((Nat.minFac_le_of_dvd hp.two_le hpn).trans (Nat.le_of_dvd hm hpm))

lemma squareFactor {q n m : ℕ} (hq : q.Prime) (hs : Squarefree n) (hc : n.Coprime m)
    (hd : q^2 ∣ n*m) : q^2 ∣ m := by
  have he : q ∣ n*m := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  rcases hq.dvd_mul.mp he with h|h
  · have hnc := (hc.of_dvd_left h)
    exact ((Nat.squarefree_iff_prime_squarefree.mp hs q hq)
      (by rw [← sq]; exact (hnc.pow_left _).dvd_of_dvd_mul_right hd)).elim
  exact ((hc.of_dvd_right h).symm.pow_left _).dvd_of_dvd_mul_left hd


lemma primitive {n m q : ℕ} (hm : LeastMultiplier n m) (hs : Squarefree n)
    (hc : n.Coprime m) (hq : q.Prime) (x y z w t : ℤ)
    (hn : (↑(n*m) : ℤ) = (q:ℤ)^2*(x^2+y^2+z^2+w^2))
    (hxy : 0 ≤ x*y) (ht : (q:ℤ)^2*(x*y+2*z*w) = t^2) : False := by
  have hd : q^2 ∣ n*m := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow]
    exact ⟨_,hn⟩
  have he := squareFactor hq hs hc hd
  obtain ⟨r,hr⟩ := he
  have hp : 1 < q^2 := by have := hq.two_le; nlinarith
  have hr₀ := Nat.pos_of_mul_pos_left (hr ▸ hm.positive : 0 < q^2*r)
  have hq' : (q:ℤ)^2 ≠ 0 := by exact_mod_cast (by omega : q^2 ≠ 0)
  obtain ⟨s,hs⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (q:ℤ)^2 ∣ t^2 from ⟨_,ht.symm⟩)
  have hnorm : (↑(n*r) : ℤ) = x^2+y^2+z^2+w^2 := by
    apply mul_left_cancel₀ hq'
    rw [← hn,hr]
    push_cast
    ring
  have heq : x*y+2*z*w=s^2 := by
    rw [hs,mul_pow] at ht
    exact mul_left_cancel₀ hq' ht
  have hle := hm.least r hr₀ (ofInt x y z w s hxy hnorm heq)
  nlinarith

namespace Point

def delta (v u : Point) := v.N*u.N-(v.dot u)^2

lemma newNorm {n m : ℤ} {v : Point} (hv : v.N=n*m) (u : Point) (k : ℤ) :
    (v.comb u k (-n)).N=n*(m*k^2-2*k*v.dot u+n*u.N) := by
  rw [norm_comb,hv]
  ring

lemma newMultiplier {n m : ℤ} {v : Point} (hv : v.N=n*m) (u : Point) (k : ℤ) :
    m*(m*k^2-2*k*v.dot u+n*u.N)=(m*k-v.dot u)^2+v.delta u := by
  rw [delta,hv]
  ring

lemma center (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2*(b-a*k) ∧ 2*(b-a*k) ≤ a := by
  let k := b / a
  have h : b % a + a*k = b := Int.emod_add_mul_ediv b a
  have h₀ := Int.emod_nonneg b ha.ne'
  have h₁ := Int.emod_lt_of_pos b ha
  by_cases h₂ : 2*(b-a*k) ≤ a
  · exact ⟨k, by omega, h₂⟩
  · refine ⟨k+1, ?_⟩
    rw [mul_add, mul_one]
    omega



lemma determinantBound {n m : ℕ} {v u : Point} (hm : LeastMultiplier n m)
    (hv : v.N=(n:ℤ)*m) (hq : v.Q=0) (hu : u.Q=0) (hp : v.polar u=0)
    (hd : 0 < v.delta u)
    (hs : ∀ k : ℤ, -(m:ℤ) ≤ 2*(v.dot u - m*k) → 2*(v.dot u - m*k) ≤ (m:ℤ) →
      0 ≤ (v.comb u k (-n)).x*(v.comb u k (-n)).y) :
    3*(m:ℤ)^2 ≤ 4*v.delta u := by
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm.positive
  obtain ⟨k,h₁,h₂⟩ := center _ (v.dot u) hm'
  let s := (m:ℤ)*k^2-2*k*v.dot u+n*u.N
  have he : m*s=(m*k-v.dot u)^2+v.delta u := newMultiplier hv u k
  have hsp : 0 < s :=
    pos_of_mul_pos_right (show 0 < (m:ℤ)*s by rw [he]; positivity) hm'.le
  have hg : Good (n*s.toNat) := by
    let w := v.comb u k (-n)
    refine ofInt w.x w.y w.z w.w w.t (hs k h₁ h₂) ?_ (sub_eq_zero.mp (cone_comb hq hu hp k _))
    rw [Nat.cast_mul,Int.toNat_of_nonneg hsp.le]
    exact (newNorm hv u k).symm
  have hl : (m:ℤ) ≤ s := by
    have := hm.least s.toNat (by omega) hg
    omega
  nlinarith only [he,mul_le_mul_of_nonneg_left hl hm'.le,
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

end Point

namespace Fractions
open Finset

def box (R : ℕ) := Icc 1 R ×ˢ Icc 1 R
def pairs (R : ℕ) := (box R).filter (fun v => v.1.Coprime v.2)
def multiples (R d : ℕ) := (box (R/d)).image fun v => (v.1*d, v.2*d)

lemma box_card (R : ℕ) : #(box R) = R^2 := by
  simp [box,card_product,Nat.card_Icc,sq]

lemma multiple_count (R d : ℕ) : d^2 * #(multiples R d) ≤ R^2 := by
  have hb : #(multiples R d) ≤ (R/d)^2 := (card_image_le.trans (box_card _).le)
  apply (Nat.mul_le_mul_left (d^2) hb).trans
  rw [← mul_pow,mul_comm d]
  exact Nat.pow_le_pow_left (Nat.div_mul_le_self R d) _

lemma multiple_mem {v : ℕ × ℕ} {R d : ℕ} (hv : v ∈ box R)
    (hd : 0 < d) (h₁ : d ∣ v.1) (h₂ : d ∣ v.2) : v ∈ multiples R d := by
  obtain ⟨a,b⟩ := v
  simp only [box,mem_product,mem_Icc] at hv
  have aux (x : ℕ) (hx : 1 ≤ x ∧ x ≤ R) (h : d ∣ x) : x/d ∈ Icc 1 (R/d) :=
    mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hx.1 h),
      Nat.div_le_div_right hx.2⟩
  exact mem_image.mpr ⟨(a/d,b/d),mem_product.mpr ⟨aux _ hv.1 h₁,aux _ hv.2 h₂⟩,
    Prod.ext (Nat.div_mul_cancel h₁) (Nat.div_mul_cancel h₂)⟩


def tailSet (R k : ℕ) := (range k).biUnion (fun i => multiples R (2*i+5))

lemma tail_bound (R k : ℕ) : 8*(k+2)*#(tailSet R k) ≤ k*R^2 := by
  induction k with
  | zero => simp [tailSet]
  | succ k ih =>
    have h : #(tailSet R (k+1)) ≤ #(tailSet R k) + #(multiples R (2*k+5)) := by
      unfold tailSet
      rw [range_add_one,biUnion_insert,add_comm (#_)]
      exact card_union_le _ _
    have ht : 4*(k+2)*(k+3) * #(multiples R (2*k+5)) ≤ R^2 :=
      (Nat.mul_le_mul_right _ (by nlinarith : 4*(k+2)*(k+3) ≤ (2*k+5)^2)).trans
        (multiple_count _ _)
    refine (Nat.mul_le_mul_left _ h).trans ?_
    apply (Nat.mul_le_mul_left_iff (show 0 < k+2 by omega)).mp
    nlinarith only [Nat.mul_le_mul_left (k+3) ih, ht]

lemma cover (R : ℕ) : box R ⊆ pairs R ∪ multiples R 2 ∪ multiples R 3 ∪ tailSet R R := by
  intro v hv
  by_cases h : v.1.Coprime v.2
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)))
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr h)
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hg
  have hm := multiple_mem hv hp.pos h₁ h₂
  rcases hp.eq_two_or_odd with h2|h2
  · subst p
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hm))
  by_cases h3 : p = 3
  · subst p
    exact mem_union_left _ (mem_union_right _ hm)
  have ha := mem_Icc.mp (mem_product.mp hv).1
  have hle := (Nat.le_of_dvd ha.1 h₁).trans ha.2
  have := hp.two_le
  refine mem_union_right _ (mem_biUnion.mpr ⟨(p-5)/2,mem_range.mpr (by omega),?_⟩)
  rwa [show 2*((p-5)/2)+5=p by omega]


lemma lower (R : ℕ) : 37*R^2 ≤ 72*#(pairs R) := by
  have ht : 8*#(tailSet R R) ≤ R^2 := by
    apply (Nat.mul_le_mul_left_iff (show 0 < R+2 by omega)).mp
    nlinarith only [tail_bound R R,Nat.zero_le (R^2)]
  have hu := card_le_card (cover R)
  rw [box_card] at hu
  have hu₁ := card_union_le (pairs R) (multiples R 2)
  have hu₂ := card_union_le (pairs R ∪ multiples R 2) (multiples R 3)
  have hu₃ := card_union_le (pairs R ∪ multiples R 2 ∪ multiples R 3) (tailSet R R)
  linarith only [hu,hu₁,hu₂,hu₃,ht,multiple_count R 2,multiple_count R 3]

lemma many {p : ℕ} (hp : 200000 < p) : p < 4*#(pairs (p/2).sqrt) := by
  have h : 100 ≤ (p/2).sqrt := Nat.le_sqrt.mpr (by omega)
  have hl := Nat.lt_succ_sqrt (p/2)
  simp only [Nat.succ_eq_add_one] at hl
  have hb := lower (p/2).sqrt
  have hh : p < 2*((p/2).sqrt+1)^2 := by rw [sq]; omega
  nlinarith


lemma nd {p a : ℕ} (ha : 0 < a) (hl : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha hl

lemma smallN {R a b : ℕ} (ha : a ≤ R) (hb : b ≤ R) :
    a*b ≤ R^2 := by simpa [sq] using Nat.mul_le_mul ha hb

lemma sameFraction {a b c d : ℕ} (ha : 0 < a) (_hc : 0 < c)
    (hab : a.Coprime b) (hcd : c.Coprime d) (h : a*d=c*b) : a=c ∧ b=d := by
  have hu : a ∣ c := hab.dvd_of_dvd_mul_right (h ▸ (dvd_mul_right a d) : a ∣ c*b)
  have hv : c ∣ a := hcd.dvd_of_dvd_mul_right (h.symm ▸ (dvd_mul_right c b) : c ∣ a*d)
  have he := Nat.dvd_antisymm hu hv
  subst c
  exact ⟨rfl,mul_left_cancel₀ ha.ne' h.symm⟩



variable {p R : ℕ} [Fact p.Prime]

def ratio (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) : ZMod p := (v.1:ZMod p)/(v.2:ZMod p)

lemma info (v : ↥(pairs R)) :
    (0 < v.val.1 ∧ v.val.1 ≤ R) ∧ (0 < v.val.2 ∧ v.val.2 ≤ R) ∧
      v.val.1.Coprime v.val.2 := by
  have h := mem_filter.mp v.property
  obtain ⟨h₁,h₂⟩ := mem_product.mp h.1
  exact ⟨mem_Icc.mp h₁,mem_Icc.mp h₂,h.2⟩

lemma ratioNe (hR : 2*R^2 < p) (v : ↥(pairs R)) : ratio p v.val ≠ 0 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := info v
  exact div_ne_zero (nd (p:=p) h₁ (by nlinarith)) (nd (p:=p) h₃ (by nlinarith))

lemma squareInjective (hR : 2*R^2 < p) (u v : ↥(pairs R))
    (h : ratio p u.val ^ 2 = ratio p v.val ^ 2) : u = v := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hab⟩ := info u
  obtain ⟨⟨hc,hc'⟩,⟨hd,hd'⟩,hcd⟩ := info v
  have hb0 : (u.val.2 : ZMod p) ≠ 0 := nd hb (by nlinarith)
  have hd0 : (v.val.2 : ZMod p) ≠ 0 := nd hd (by nlinarith)
  have had := smallN ha' hd'
  have hcb := smallN hc' hb'
  unfold ratio at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · have he := (div_eq_div_iff hb0 hd0).mp h
    rw [← Nat.cast_mul,← Nat.cast_mul] at he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have hf := sameFraction ha hc hab hcd (hm.eq_of_lt_of_lt (by omega) (by omega))
    exact Subtype.ext (Prod.ext hf.1 hf.2)
  · rw [← neg_div] at h
    have he := (div_eq_div_iff hb0 hd0).mp h
    exfalso
    apply nd (p := p) (show 0 < u.val.1*v.val.2+v.val.1*u.val.2 by positivity) (by omega)
    push_cast
    rw [he,neg_mul,neg_add_cancel]


lemma noOpposite (hs : ¬IsSquare (-1 : ZMod p)) {u v : ZMod p} (h : v ≠ 0) :
    u^2 ≠ -(v^2) := by
  intro he
  apply hs
  refine ⟨u/v,?_⟩
  rw [← sq,div_pow,he,neg_div,div_self (pow_ne_zero _ h)]

lemma pointUnique (h₂ : (2 : ZMod p) ≠ 0) {u v U V : ZMod p}
    (h : u^2=1+v^2) (h' : U^2=1+V^2) (he : u+v=U+V) : u=U ∧ v=V := by
  have ha : (u+v)*(u-v) = 1 := by linear_combination h
  have hb : (U+V)*(U-V) = 1 := by linear_combination h'
  rw [← he] at hb
  have hne : u+v ≠ 0 := by intro e; simp [e] at ha
  have hd := mul_left_cancel₀ hne (ha.trans hb.symm)
  constructor
  · apply mul_left_cancel₀ h₂
    linear_combination he + hd
  · apply mul_left_cancel₀ h₂
    linear_combination he - hd

def sgn (b : Bool) (x : ZMod p) := if b then -x else x

lemma sgn_sq (b : Bool) (x : ZMod p) : (sgn b x)^2=x^2 := by
  cases b <;> simp [sgn]

lemma signInj (h₂ : (2 : ZMod p) ≠ 0) {x : ZMod p} (hx : x ≠ 0)
    {b c : Bool} (he : sgn b x=sgn c x) : b=c := by
  have h : x ≠ -x := fun hh => (mul_ne_zero h₂ hx) (by linear_combination hh)
  cases b <;> cases c <;> simp_all [sgn,h.symm]


lemma upper (hs : ¬IsSquare (-1 : ZMod p)) (h₂ : (2 : ZMod p) ≠ 0)
    (hR : 2*R^2 < p) (g : ↥(pairs R) → ZMod p)
    (hg : ∀ v, (g v)^2 = 1 + (ratio p v.val ^ 2)^2) :
    4*#(pairs R) ≤ p := by
  let f : (↥(pairs R) × Bool × Bool) → ZMod p :=
    fun a => sgn a.2.1 (g a.1) + sgn a.2.2 (ratio p a.1.val ^ 2)
  have hi : Function.Injective f := by
    rintro ⟨x,b,c⟩ ⟨y,d,e⟩ he
    have aux (v : ↥(pairs R)) (i j : Bool) :
        sgn i (g v) ^ 2 = 1 + sgn j (ratio p v.val ^ 2) ^ 2 := by
      rw [sgn_sq,sgn_sq,hg]
    obtain ⟨h₁,h₂'⟩ := pointUnique h₂ (aux x b c) (aux y d e) he
    have hs' := congrArg (fun z : ZMod p => z^2) h₂'
    simp only [sgn_sq] at hs'
    have hx := squareInjective hR x y ((sq_eq_sq_iff_eq_or_eq_neg.mp hs').resolve_right
      (noOpposite hs (ratioNe hR y)))
    subst y
    have hx' : g x ≠ 0 := by
      intro h
      have ht := hg x
      rw [h,zero_pow (by decide : 2 ≠ 0)] at ht
      exact hs ⟨ratio p x.val ^ 2,by linear_combination ht⟩
    have hbd := signInj h₂ hx' h₁
    have hce := signInj h₂ (pow_ne_zero _ (ratioNe hR x)) h₂'
    rw [hbd,hce]
  have hc := Fintype.card_le_of_injective _ hi
  rw [ZMod.card,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe] at hc
  omega
lemma sqSign {p : ℕ} [Fact p.Prime] (h : ¬IsSquare (-1 : ZMod p)) (c : ZMod p) :
    IsSquare c ∨ IsSquare (-c) := by
  by_cases hc : IsSquare c
  · exact .inl hc
  right
  by_contra hh
  have hn := (legendreSym.eq_neg_one_iff p (a := -1)).mpr (by simpa using h)
  have hp := (legendreSym.eq_neg_one_iff p (a := c.val)).mpr (by simpa using hc)
  have hq := (legendreSym.eq_neg_one_iff p (a := (-1)*c.val)).mpr (by simpa using hh)
  rw [legendreSym.mul, hn, hp] at hq
  norm_num at hq


lemma goodRatio (h₄ : p%4=3) (hp : 200000 < p) :
    ∃ v : ↥(pairs (p/2).sqrt), IsSquare (-(1 + (ratio p v.val ^ 2)^2)) := by
  have hs : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using nd (p := p) (a:=2) (by omega) (by omega)
  have hR : 2*(p/2).sqrt^2 < p := by rw [sq]; have := Nat.sqrt_le (p/2); omega
  by_contra! hf
  have hsq (v : ↥(pairs (p/2).sqrt)) : ∃ u : ZMod p, u^2=1 + (ratio p v.val ^ 2)^2 := by
    obtain ⟨u,hu⟩ := (sqSign hs _).resolve_right (hf v)
    exact ⟨u,by rw [sq]; exact hu.symm⟩
  choose g hg using hsq
  exact (not_le.mpr (many hp)) (upper hs h₂ hR g hg)

lemma starterRoot (h₄ : p%4=3) (hp : 200000 < p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 2*a^2 < p ∧ 2*b^2 < p ∧
      ∃ z : ZMod p, (a:ZMod p)^4+(b:ZMod p)^4+z^2=0 := by
  obtain ⟨v,t,ht⟩ := goodRatio h₄ hp
  obtain ⟨⟨ha,h₁⟩,⟨hb,h₂⟩,hc⟩ := info v
  have hR : 2*(p/2).sqrt^2 < p := by rw [sq]; have := Nat.sqrt_le (p/2); omega
  have ha' := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₁ 2)).trans_lt hR
  have hb' := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₂ 2)).trans_lt hR
  refine ⟨v.val.1,v.val.2,ha,hb,hc,ha',hb',t*(v.val.2:ZMod p)^2,?_⟩
  have h₀ : (v.val.2:ZMod p) ≠ 0 := nd hb (by nlinarith)
  unfold ratio at ht
  field_simp at ht
  linear_combination -ht

theorem properMultiple (h₄ : p%4=3) (hp : 200000 < p) :
    ∃ a b c m : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 2*a^2 < p ∧ 2*b^2 < p ∧
      2*c < p ∧ 0 < m ∧ 4*m < 3*p ∧ a^4+b^4+c^2 = p*m := by
  obtain ⟨a,b,ha,hb,hc,ha',hb',z,hz⟩ := starterRoot h₄ hp
  let c := z.valMinAbs.natAbs
  have hle : 2*c < p := by
    have : c ≤ p/2 := ZMod.natAbs_valMinAbs_le _
    omega
  have he : (c:ZMod p)^2 = z^2 := by
    have hu : (c:ℤ)^2 = z.valMinAbs^2 := by rw [Int.natCast_natAbs,sq_abs]
    have h := congrArg (fun x : ℤ => (x:ZMod p)) hu
    push_cast at h
    exact h
  have hd : p ∣ a^4+b^4+c^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [he,hz]
  obtain ⟨m,hm⟩ := hd
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hm]; positivity : 0 < p*m)
  refine ⟨a,b,c,m,ha,hb,hc,ha',hb',hle,hm',?_,hm⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
  nlinarith only [hm,Nat.pow_lt_pow_left ha' (by decide : 2 ≠ 0),
    Nat.pow_lt_pow_left hb' (by decide : 2 ≠ 0),Nat.pow_lt_pow_left hle (by decide : 2 ≠ 0)]

end Fractions
lemma leastRatio (hsmall : ∀ n : ℕ, n ≤ 200000 → Good n) {n m : ℕ} (hn : 1 < n)
    (hm : LeastMultiplier n m) : 4*m < 3*n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hh : 0 < n := by omega
  have hp' := hp.two_le
  by_cases hg : Good p
  · exact boundLift hh hm hd (r := 1) (by decide) (by omega) (by simpa)
  have hl : 200000 < p := lt_of_not_ge (mt (hsmall p) hg)
  have hr : p%40=31 ∨ p%40=39 := by
    by_contra! hf
    exact hg (goodPrime hp hf.1 hf.2)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,r,_,_,_,_,_,_,hr₁,hr₂,he⟩ := Fractions.properMultiple (by omega : p%4=3) hl
  refine boundLift hh hm hd hr₁ hr₂ ?_
  refine ofInt ((a:ℤ)^2) ((b:ℤ)^2) c 0 (a*b) (by positivity) ?_ (by ring)
  rw [← he]
  push_cast
  ring

structure MinimalFailure (n m : ℕ) : Prop where
  large : 200000 < n
  residual : Residual n
  lower : ∀ k : ℕ, k<n → Good k
  failure : ¬ Good n
  least : LeastMultiplier n m
  nontrivial : 1 < m
  small : 4*m < 3*n
  first : m ≤ n.minFac
  coprime : n.Coprime m ∨ (m = n.minFac ∧ m^2 ≤ n)

lemma minimalFailure (hsmall : ∀ n : ℕ, n ≤ 200000 → Good n)
    (hf : ∃ n, ¬ Good n) : ∃ n m, MinimalFailure n m := by
  classical
  let n := Nat.find hf
  have hn : ¬ Good n := Nat.find_spec hf
  have hl : ∀ k : ℕ, k<n → Good k := fun k h => not_not.mp (Nat.find_min hf h)
  have hlarge : 200000 < n := lt_of_not_ge (mt (hsmall n) hn)
  have h₁ : 1 < n := by omega
  have hs : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    obtain ⟨k,hk⟩ := hd
    have hp' : 1 < p*p := by have := hp.two_le; nlinarith
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*p*k by omega)
    have hk'' : k < n := by nlinarith
    apply hn
    rw [hk,← sq]
    exact scale p (hl k hk'')
  obtain ⟨m,hm⟩ := leastExists (show 0 < n by omega)
  have hb := leastBound h₁ hm hl
  have he := leastRatio hsmall h₁ hm
  refine ⟨n,m,hlarge,residualOfFailure hs hn,hl,hn,hm,?_,he,hb,?_⟩
  · by_contra! hc
    have hm' : m=1 := by have := hm.positive; omega
    exact hn (by simpa [hm'] using hm.rep)
  rcases hb.eq_or_lt with heq|hlt
  · refine .inr ⟨heq,?_⟩
    rw [heq]
    apply Nat.minFac_sq_le_self (by omega)
    intro hp
    have hh := hp.minFac_eq
    omega
  exact .inl (coprimeOfSmall hm.positive hlt)
