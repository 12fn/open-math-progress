import OMAStatements.S_oeis_a270073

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

def bigFactor (n : ℕ) := n / n.gcd 191493523207727120601415087551766204404608484596397087837302416918033571261029442699459456672945910512622972616820713775968406244545878519818592641731975681962693979350300943921205768447779988201714373126009106150075969196334765508675528632076340408544492237655810651247662396834133570016146931813688758459989531435632784097981007102589764098392353215515757134535756955715145429072280907483643294437280583015359413349999080643374114321510646164794589316185047371543232230890057135026460459545808808694206339569172288025165339906305495458139696541940738616182658569397234222888890667096404574245991952186965219276278077025500456133571037175292062683262582446626482739158216986488306277839088414228323796224520805188750492748970471130813282149277135840946940229538208658498078755707806619342620327071187095287734032459800716067328319081029969752649609890763774863102275040613161574072320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def bad4 := 789684529530902304011073578312353048912552970050768911426492033575714115764956253572501433337
def bad8 := 894077780024060440141125145668099428717352187971926250127353799084890584767521972648616241806885

lemma largeFactor {n p : ℕ} (hn : n ≤ 200000) (hn' : 0 < n)
    (hp : p.Prime) (hd : p ∣ n) (hl : 447 < p) : bigFactor n = p := by
  have hf : 191493523207727120601415087551766204404608484596397087837302416918033571261029442699459456672945910512622972616820713775968406244545878519818592641731975681962693979350300943921205768447779988201714373126009106150075969196334765508675528632076340408544492237655810651247662396834133570016146931813688758459989531435632784097981007102589764098392353215515757134535756955715145429072280907483643294437280583015359413349999080643374114321510646164794589316185047371543232230890057135026460459545808808694206339569172288025165339906305495458139696541940738616182658569397234222888890667096404574245991952186965219276278077025500456133571037175292062683262582446626482739158216986488306277839088414228323796224520805188750492748970471130813282149277135840946940229538208658498078755707806619342620327071187095287734032459800716067328319081029969752649609890763774863102275040613161574072320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = Nat.factorial 447 := by decide +kernel
  obtain ⟨m,rfl⟩ := hd
  have hm := Nat.pos_of_mul_pos_left hn'
  have hm' : m ≤ 447 := by nlinarith
  have hc := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le_of_gt hl))
  unfold bigFactor
  rw [hf,hc.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_factorial hm hm'),Nat.mul_div_cancel _ hm]

def passes (n : ℕ) : Bool :=
  n % 4 != 0 && n % 9 != 0 && n % 25 != 0 && n % 49 != 0 &&
    (n.gcd bad4 != 1 || bigFactor n % 4 == 3) &&
    (n.gcd bad8 != 1 || bigFactor n % 8 == 5 || bigFactor n % 8 == 7)

def possiblePrime (p : ℕ) : Prop :=
  p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p.gcd 121645100408832000 = 1

instance (p : ℕ) : Decidable (possiblePrime p) := by unfold possiblePrime; infer_instance

lemma possibleOfPrime {p : ℕ} (hp : p.Prime) : possiblePrime p := by
  have h := hp.two_le
  rcases le_or_gt p 19 with h'|h'
  · interval_cases p <;> first | decide | norm_num at hp
  · have hc := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le_of_gt h'))
    have he : Nat.factorial 19 = 121645100408832000 := by decide
    rw [he] at hc
    unfold possiblePrime
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc.gcd_eq_one)))))))

lemma passesOf {n : ℕ} (hn : n ≤ 200000) (hs : Squarefree n)
    (h₄ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3)
    (h₈ : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 8 = 5 ∨ p % 8 = 7)) :
    passes n = true := by
  have hn' := Nat.pos_of_ne_zero hs.ne_zero
  have hbad (p : ℕ) (hp : 1 < p) : n % (p*p) ≠ 0 := fun he =>
    (show ¬IsUnit p by rw [Nat.isUnit_iff]; omega) (hs p (Nat.dvd_of_mod_eq_zero he))
  have h₁ : n.gcd bad4 ≠ 1 ∨ bigFactor n % 4 = 3 := by
    obtain ⟨p,hp,hd,hm⟩ := h₄
    rcases lt_or_ge 447 p with hl|hl
    · exact .inr (by rw [largeFactor hn hn' hp hd hl,hm])
    · have hh : ∀ i : Fin 448, possiblePrime i.val → i.val % 4 = 3 → i.val ∣ bad4 := by decide +kernel
      exact .inl (fun he => hp.not_dvd_one (he ▸ Nat.dvd_gcd hd (hh ⟨p,by omega⟩ (possibleOfPrime hp) hm)))
  have h₂ : n.gcd bad8 ≠ 1 ∨ bigFactor n % 8 = 5 ∨ bigFactor n % 8 = 7 := by
    obtain ⟨p,hp,hd,hm⟩ := h₈
    rcases lt_or_ge 447 p with hl|hl
    · exact .inr (by rwa [largeFactor hn hn' hp hd hl])
    · have hh : ∀ i : Fin 448, possiblePrime i.val → i.val % 8 = 5 ∨ i.val % 8 = 7 → i.val ∣ bad8 :=
        by decide +kernel
      exact .inl (fun he => hp.not_dvd_one (he ▸ Nat.dvd_gcd hd (hh ⟨p,by omega⟩ (possibleOfPrime hp) hm)))
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  have h := hbad 2 (by decide)
  have h' := hbad 3 (by decide)
  have h'' := hbad 5 (by decide)
  have h''' := hbad 7 (by decide)
  omega

def record (n x y z w t : ℕ) : Bool :=
  (n == x*x+y*y+z*z+w*w) &&
    ((x*y+2*z*w == t*t) || (x*y == t*t+2*z*w))

lemma ofRecord {n x y z w t : ℕ} (h : record n x y z w t = true) : Good n := by
  simp only [record, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hn,hp⟩ := h
  rcases hp with hp|hp
  · exact ofInt x y z w t (by positivity)
      (by exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2))
      (by rw [sq]; exact_mod_cast hp)
  · refine ofInt x y z (-w) t (by positivity) ?_ ?_
    · rw [neg_sq]
      exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2)
    · zify at hp
      linear_combination hp


def stepRoot (n g : ℕ) := (g+n/g)/2

def guessRoot (n : ℕ) : ℕ :=
  let g := if n ≥ 65536 then (if n ≥ 262144 then 1024 else 512)
    else if n ≥ 4096 then (if n ≥ 16384 then 256 else 128)
    else if n ≥ 256 then (if n ≥ 1024 then 64 else 32)
    else if n ≥ 16 then (if n ≥ 64 then 16 else 8)
    else if n ≥ 4 then 4 else 2
  stepRoot n (stepRoot n (stepRoot n g))

def key8 (n t : ℕ) := n%8*8+t%8

def count8 (n t : ℕ) : ℕ :=
  (0x2409024090220882208803014030140000000000200802008022088220880500c0500c0000000000 >>> (5*key8 n t))%32

def lookup8 (n t i : ℕ) : ℕ :=
  (0x35fee9000000c77e8eb8aa9e57e6b55d1cd30000000000000000000000007fba4d000000bbacf747554e79a4ea2be5f10000000000000000000000007e937b000000b8ed535f7795cfe2aa47ac5a0000000000000000000000007cdee9000000dde54eceef97293eb5ab16910000000000000000000000006edfc9000000000000000000207078a180c5000000000000000000000000fed25b0000000000000000003278658dcf2c000000000000000000000000fed6c9000000000000000000e01203147a18000000000000000000000000b5bfc90000000000000000009dc33c961b23000000000000000000000000000000000000000000f0c9ec720864963100000000000000000000000000000000d85207a16c265220d2190e32d0160200000000000000000000000000000000000000000072397c82c12790c0210000000000000000000000000000006050d0a381d40462349968b0d920b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc9b5b000000000000000000000000000000000000000000000000000000fc96ed000000000000000000000000000000000000000000000000000000fdbb4900000000000000000000000000000000000000000000000000000027fb5b000000000000000000000000000000000000000000000000000000b7f25b000000000000000000967f2385cb0c000000000000000000000000b49fdb0000000000000000002050d8e28047000000000000000000000000b5b27f00000000000000000070cb258e7f2100000000000000000000000026dfdb000000000000000000a076381480c1000000000000000000000000000000f2c9b69e2846330972d160a341c5120000000000000000000000000000000000000000009081c415804303882800000000000000000000000000000096c594327722c069bcd828d2d328500000000000000000000000000000000000000000001c3604824005a01e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (6*(20*key8 n t+i)))%64

def key5 (n t : ℕ) := n%5*5+t%5

def count5 (n t : ℕ) : ℕ :=
  (0x842105421088210844108420a94a528 >>> (5*key5 n t))%32

def lookup5 (n t i : ℕ) : ℕ :=
  (0x78d4968ab100000000005624c3086f0000000000c484a1b0cf0000000000ac5225346f00000000000000a1804f000000000045b0d81a2e000000000094ee93b17500000000006497799d3500000000006a30eb44d0bcd0e3c9507d9a258d910000000000438cdc42d1000000000049e576557300000000004dcf35b25500000000007610685a2da3913c2605ad8813dccb0000000000c5241618a40000000000224b10d2ad0000000000234a9a4435000000000061258350a100000000000001428480000000000cacaf301d690000000011362d06b90000000000106991676011000000000964ea75dc12000000000008e8f51482 >>> (5*(16*key5 n t+i)))%32

def blockCount (n : ℕ) : ℕ :=
  (0xf3aebae78e38e37db6db5d75d74d34cf3cb2cb1befbadb6db6db6db2baebae9a69a279a69a69a69648e38e38a28a07df7de79e75d75d75c6db6586186175d75d65555544d34924514504103cd34d34d30c2ca2492482081c61451440c3081 >>> (6*(n/1600)))%64

def blockPair (n h : ℕ) : ℕ :=
  (0xa5b2b1b096a487a395a2a186a07794938576929190847583668274818065737264557170635462616053445251435042334140323130222120111000 >>> (8*(h%blockCount n)))%256

def tagT (n r : ℕ) : ℕ :=
  (0x10080310080610040210080510080110080410040210000040680120080340240420080a40680820080c40240420000020220420080620220420080c20220420080820220420000000000000000000000000000000000000000000000080000080780d40181b40980b40381380581540181140980f40300040480320080540280120080c40480820080a40280620000020040420280a20040620280c200404202808200406202000000000000000000000000000000000000000000000800 >>> (12*(n%8*16+r%16)))%4096

def prefixT (n r : ℕ) : ℕ :=
  if r%16=15 then r/16%80 else tagT n r % 128

def restT (n r : ℕ) : ℕ :=
  if r%16=15 then r/1280 else r/(tagT n r/128)


def verify (n r : ℕ) : Bool :=
  let t := prefixT n r
  let u := restT n r
  let a := lookup8 n t (u%count8 n t)
  let v := u/count8 n t
  let b := lookup5 n t (v%count5 n t)
  let h := v/count5 n t
  let x := (25*(a%8)+16*(b%5))%40 + 40*(blockPair n h%16)
  let y := (25*(a/8)+16*(b/5))%40 + 40*(blockPair n h/16)
  let s := n - x*x - y*y
  let a := guessRoot (s+t*t-x*y)
  let b := guessRoot (s+x*y-t*t)
  record n x y ((a+b)/2) (((a-b)+(b-a))/2) t

def nextCode (n r : ℕ) :=
  let t := prefixT n r
  restT n r/count8 n t/count5 n t/blockCount n

def checkPart (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, r => if passes (s+k)
      then verify (s+k) r && checkPart s k (nextCode (s+k) r)
      else checkPart s k r

def Filtered (s k : ℕ) : Prop := ∀ n, s ≤ n → n < s+k → passes n = true → Good n

lemma checked (s k r : ℕ) (h : checkPart s k r = true) : Filtered s k := by
  induction k generalizing r with
  | zero => intro n hn hl; omega
  | succ k ih =>
    intro n hn hl hp
    rw [checkPart] at h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases (show n < s+k ∨ n = s+k by omega) with h'|rfl
      · exact ih _ h.2 n hn h' hp
      · exact ofRecord h.1
    · exact ih _ h n hn (by by_contra! h'; have : n=s+k := (by omega); subst n; contradiction) hp

lemma merge {s a b : ℕ} (h : Filtered s a) (h' : Filtered (s+a) b) :
    Filtered s (a+b) := by
  intro n hn hm
  rcases lt_or_ge n (s+a) with h''|h''
  · exact h n hn h''
  · exact h' n h'' (by omega)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem filtered : Filtered 0 200001 :=
  (merge
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 0 781 0x1dd32a97853e0ee2c395e3cd914870e1f7f10db4f176b08fa5d792c1a66b96f9582477363724bdae654812c3b9f10acaaab55a418991791d0c27d6de3ca40640c5e88c91513d6fc822ef6c0048a81c2b49211703ec6afb91ead44a518a37b26c3e751d882111264282543caeb42921a3a812ee5910fffb783f0f06ed604ba6c66a9e365821b63c845f6ef995848b504ec85c673e2ba8b90b27c226d9d83ba0b512481a32669455aca3265c11d9f806ecc4704304e3472a9e92e1988d668a57276ba8b3932232810722d9850de3cb805bcd9f02cd366617c5413a67c5f33648ff20214ac630aec85cbe22a4b98b33a5ec0a75d680e87712f3197a30820da319e13073022f9ae356633bd707b (by decide +kernel))
         (checked 781 781 0x510fdc4ec537224febc49e594a3edecd8f49d6bfcc1afcdd4e4c7bf2d9761ec7d0cfa220b99c80b56c02b2aab4620076c806ca7be19586c12bb425628ca739becc325d8966ff1f851effe95f9a6a9520ca9796b9be86f8b642abddd6a0676bbe2c1d1da23a9e6fdb78d5f50315e9a49815ba9da59e9b28842a7f11e733dfde545568e55050359ea3302b6f5b194e7bf9255544144f4cb5c6314ca72d6d0495f273cef433b93185087384a219ed1aad162f5133db7d85233932bd6bb5274f131da816309d5051b903b6076ae7a7c939f083446a2e218d20ab8e733fb981c38f26dfd0009837170e7c87675bf2bee5d9caca687ef26a8f686c80731ba3e2d370d6aaa6e56817067ed0fa092bcf7861f8a9c593d85a18617b1e1beb2a8aa5a6d93197b8756dbf318157a5827eef7d7007 (by decide +kernel)))
        (merge
         (checked 1562 781 0xaeaa4a9e0ad73f98ea54a6cac8425438993db3998de0fc2f2c475d4567ef74a359551f2281bfc8e710b77e7dc5c17fe4c9432daf489299e3563705b4c784f906f758c19983a66c5f8368f25c042a463fe22de76872a18667351cdf3d55b364d00c57effd9c6371609e064c94811a8bd2382d824cce3f6f7279167095e5d3d94e5e9df8f6c5fbc8a49217afb14d22154891692fe8483beaef9d0cba7132e501f0b458402dad1cb9c0e5a0ed2b685cefc41be67971b0f01b0bfc83fd14b18eab6b7ee42989a0d9eb2254c7199583616454a187169464370b7ba587bf3bdd95ef7189eda433cfc746519c3a9b9d8ca0be5c8971e409f7d5da5d6c1d2fda219167978818333e53dfad6193793e6be4ba50126ad06d07b6934449c4dc4fbf387b7ef108a58f17aeaa73a87d85fc0ca050a5b330537c5f332b82a60776021cef4ab70db814643090052ff7ae3117c71251c543c186be4c (by decide +kernel))
         (checked 2343 782 0x6ac9de522f913c7401b5a92da58a7dbdac3df5ced8643d90f6e0cd825db4b6af02991d2388e4cc32de6350b242f84040b2869a999a7ba200339b932741e513f22af95fd6992c45cc92d6f92f10890cdb1c304b6b6bc17ba3baf68699726074c2ecc7d134454b0635c340a781b9a49d6243c7555b7d970fce8b117dfcbe37ea6aad0e512dd6b797deeebcf6971957a514fe3afcafaa6f17654d3c01c80262c9293d29f28a003f8bbc2e5453eea7e4e29c32d4b5eb85e87de7119b8627b2a16d80b5c58235e9f7332dfc0f3dcb00e3391694cc5eb6e51065e2fbb1455fe4c04e1745b19569190fd51326b0d40faf9146512521fbbc2b4b332afe272c85ad32b0407f9265ae4667a9c9e67fddf7c13a55667da4b014ea944f7c304b147ad0d9942b94b1fbe6c6c48927c83ee668d0d391aae6a66e652d1ee05f1a3a0ee237fa75576102bce93742905946ab940fb476b6955c89a8b38e5d6ff4f26a017f52f81c450 (by decide +kernel))))
       (merge
        (merge
         (checked 3125 781 0x2871131163bf97d7c0162d42a813b1eadf41f2a0d21fc1e7547f8f663820f05aafe2e1769b4df45967df401d77f264752c7e4d42bd8fec763e3f7b439ce7aa60404f445304c41420bdd3bc7fba06dc063c396cce0cd42d152e65a2210227325ace966e82de3aefd849eeb6dcce5bdb02ce8854bd39765c1cea6800c3b2f1530e7977b44a84306d965fa00bd0312300fa36cdeb08056f3a114511465685a2503e125bc6290d0833b81b49f7e3c8bb3ff4d93f396eabf66994d08ab7a297800aef68a109460772e579771c5da6e5ce469e517b53080a979dad020a0169ff9cc3e8f5c0a94746a12aebc585aeb16b72f8df58ecefc7e7007fcdadca8e960df95415b5febeb0cf26dcabdac611acadde7b218b821fe4134eb7c418d46de5b7d89b74b23978ee41039deb317544457aa3c97f9140022a93b7d3572dc76a59af1c4d97c19df39f42ad1209c14ad1b9d51b90cde6342be3da4b33b856dc5dfe4ab3299b24c1db1bfdf473eeee986a4a (by decide +kernel))
         (checked 3906 781 0x2667a72d57e128584d59d797c150ae03cf4c6eba8e3a269ad01ca2d4ac30714222b1740217a6e2b4526eac644b02f4f1b3745cc4ad303afcab550691a1ceaabd41a7435062309644326a62acb5791bfa1aa04cf8f7e2caa40b9ad3c2bc2106f9f3257ae455371c4468f6a49cb8fed1e2c4614f830e0a1c79793012b1225c65861b0bce9784c2b8143fb9ca30c9e149af66514f4ad4b47b91cd74134699f069177b079e4ad7e7563aeff5869f342b0288c405c236e2ba869ba3bf3c48ffc6ca701e78058d53ee7cc412c7c946682c21ff6cb0cd8cdb0a1d9bd33f9d02b7360a562aca176251471cb71fb961188c30f755af38b71c059af5bcef11c64c31371e67b2f81ba4f5e2fe1ab9d494d90fa09ce4a070151046d22129611050b60d392981bdc779c2c112b38c71ba37bee122a8154638bcedcf6ebe05f374cbb2381f2683b17ad5ae1c3d34d59fb5b98d8718271ebbb4b6e8c119b38ea14a1e224f37f991610cd2891727f324bd13b4ade42a94afba29997a180f68aa7528500ab5 (by decide +kernel)))
        (merge
         (checked 4687 781 0x1c594d9a09412fc2bfd0d7cc71aec904c8b3f58920c9eddf3e2326cb5e5432f23e844a0c939c50a8085254c56ea07cf91a6e129c3af15241bbddc51e23cc91ab593cdd4df3b0373c8588d63fcd13c1af7e03281221e1b6de46fb906f5dbbf477f17a090630eb57846d6fd48ba73db0725833c99b65085c8885d991f8607b5f035413112f0a8cf383cc1937372ca3da66f05c051f61c77f75b7b976cec6d4506dc9751a998d08a7e575b087e707cbe0300f5ff4dc3d3ba123ba6069d0b2ccf652a63d70eb57786b33335b146efa3ba5e34bbb31b46684419bef68e150529357ee72a14f7aac28c1eec06d03452d1e3927a73bd012acd2b775465d2d1304b471f607af602211f9a2fa0bee2f361f40efa855d34e8a528562724a6a3cbbdc4ad38613772976ca04bd87aecb071a33222f1e9b10c178a93e20f665b1a5974bc165ec58b5f5163a2fc7f7596fea94688d36b9d72a274c1c9067180cd0747df4c2e44462be9f532f661219fdc6dccd45449eabefef0c58bec94237eed0f64 (by decide +kernel))
         (checked 5468 782 0x184158f407ec813aeb4e802f5dc826f56643618cccd05d59f774012adc25c988a6e8c882ee5aed48ca1c01ec560921037d619241fe6929be02233d26782faf9a1beb60185ee5744ece96529bafe224fff97f2aa6a4ffc7df6ac0dea6755bc18ffdfad9f7bd1699d31c8a7cfefd63b732991759417372884d69e92879e5a56e515620db6d84659f6354e4572fc19fe950dd45f190e47c98414832e643be86c1f025b034a4797a4fc8dfa9989ac1aaa0b049b36061547d5073ac3ea29f3cf73ec956c0879182ba10d5f16351d4193bd62fedc2d67c45ed77e0c15f340ba64d494037120c15b064fb3dc23274a1d991a01e6b2261f200dbe0b973b442385b5e51c3e767235a1471b0d92ba185c6073c542b2556c99eb78eda29d07e728712e755a1bd0a34ae9da5d1b6da6c9e6eaf907a631badf50bcea8b334063b2bbb69c4b23035a9dc7026f5bd9ab667794307ec80cc94b2b7ab7a8057be8699742b5e86e455b05eb8c9c77906e3b5c3c9dbdb99b970306a705763248154654212e535f359e4f6 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 6250 781 0x193d97bef92746227ba000bc5177571616610563cb21e1a45df0820889a9488dbda2aec5ddc28e92f987b696f4102eb8f680a667cd3723fc6ed2d4b8495ff690ed432cb401d1b3c4d1bc5f4814399e7e414d072006b71e934c6f9cb5158b6640599d4c04c9e0be5b4646b3b7b31ca874f5ae4143d28242c6504dd4c3718bb2c36c518bdbe76029152d48ccb5c02beceb5e927256fcfb4d9ba52dd58b5b299468cf37034f2b7eb0323c9af6549a7c3717891d84aa36ec77e1cc98e8448ad6456d80fb75d2d7b7496b9bbd296e7a9da35936b5c0c1c7eeef5e535530d269ef324f873e43545ac2666df223488c2733a14ceeeedeb315c9382e1a499e1e7fc8901146857085967bfe3f5d73c4f0e577aabdd535c96d84c94968f4020736dec508162435c065c9a394168dcb828112c3d584086edaa8a11cf23c37c7efe309995443e64ba79def44132da4164661b62c4322f1b02bfdbdd8e30888f8c8e81516fd66e227d0ebc3d7bd9dd0b4c801e72e62cd6d855dfcd67ab9889b18845256624c623f435b0de2231b0236b32cef3acdd0 (by decide +kernel))
         (checked 7031 781 0x27e78b0f0a6e022e899674fa20b7cd849dcbd950bc44110ea47c7a93f3b51e3b05c3e01e033cd07774f1f1c1876960221d25e2b4515d2d4a7d46a4a7dfa3b7acc0c97bc615787fd1feec12831d9ddc09b0e00ea354bd92705d9724cec105213cc733e6b85d2952ae51cd7f9c30a8eee6f1e98bf3dd908c96dc6f269a0716e554db0e668501d1cda4e1de5458995187782118426108f59b4edf676e997b44c9a6b48a43ffccafba432b97b41716fb968a5ffcb39f6031956a6cc91b113294eabc996c40b55bd380fe7a1e9a6bf0bdbb08b5509109e362f1230851ab672ea9da5a8d711167293f503560cbdbcd109f8d12802cb5e179a9d99e8598904ec3adb0d4bc66df6fc6d86a813df349731d18c19d20032b813e0172a6f5c78754e074243758b9a80ea8f10da155a2cace8ac502c80b12e41af14694c972435cfd377b880eaf386564830c75ff0d65fc54e5952c9e0dbf339f415ba16b02b45b68ea5c00ea407032da74302eacbf9ae368f9fddb72aeeeed60cc96ab6dfe4f7e3dea342943a21f688e46201f58a (by decide +kernel)))
        (merge
         (checked 7812 781 0x5299a9efbe8077e37d4de747313ed6ab49b9b2f015ab1b598bb9a85f08098477d9faa0585504b5d01901fff407bc6a97e02cb6d63a0128e9dc7ffc7b32a959f3c6bb5e8561c7f22caa1eeb7728889a6cfc5c6bfc0d4cd4c03c46277f1dc8dc53c339ca22cc356afcd1ba0699f7f1a854892fe4aa03cffee8ea325d9cee685708a99235d301817114a67652c011269e1789b02bbce75106d27bafd05bed122f29b82c066523e758ca596cca4967fb6dffd9f26bbff54e6632c8712705c4676e88a0bce19287f3feee411a06a2c3f325fbc33ab155e5c41e1a6ed5dbe612aeb902726b09e8a8c64799a4f56b82573d32cf3f3153ab319346b3b8eb1c2581b2f7601a9200d5234b1524fda809e4f5e31607c08b8e795baea44edaf056f463ab281f2dd093298f56f5eb07940dfe2a1f95b6135fca0220f752322caa784b693620ff464db93c4d14026fa4f869fd7b0256e50d2da1b2bab7110f59ff03cea520ff0371127cf1ef63dec608ae86c86b74c2e4556e94dfd53368be4ff20fbc04d8d2e73c541b580450d4b9b8ed9fd6314adccc4af15e26855760ea2d498475d39ab (by decide +kernel))
         (checked 8593 782 0xdf90705593bf3d6c43aa825e696b500e2bf8c23601832ddf6fcdde9b0437e5e4e50510336e14c75374bb82bc785c986f28d7d9699e63325d29ab23b753967625d6b2cdbf367b33208d6b32ec94cf7526c5068fedefccd3224a047ede7b9725fa577f0eedce7b05d6caeff4f7f32ee48ecaa08eb200270171b24a907614c84792b8e2d6c2659b5234d7b044a3aec00bb287dc030062500c5b3e0a9d5e7d556f1f598ef6f5ac9d70b6e031b950ee48347092c18acd61f43e108e7fa50f129b476d177c7a42bc651bc37c60058a20f38c5e58c024675526b331fbe22f70396b30918707a9d0a0c38939fba7d023c230e5106bcd76e516ef4e1fd029ec6e6b084910eb706d62df61ea2373a919073ba3279e165e427f797d757146f9e7bd3d6a528e92291f10fb7895946c1fcefdadc368a31b96dd55f96c7acd4784b4109bc10f89fef86cd31fe1e8195bb76339160938e8abf85d3e9739f9a9e49c3c88f5d035341a1a6f131675b815d5adba363c1efee21fe5243837f39034e35d5498105e3dadc4fbb3bb3e5348656899b2c7595bef889aaa5bf136df34cf27083534a6a9be (by decide +kernel))))
       (merge
        (merge
         (checked 9375 781 0x795b6ac75aa747a0991a6ff7b8c9e5f64b3e12ea5768cb1c4b531ea06c641622c0e4e001a5ca19703be6e43a55d2dc0b96e06b0b3e73b16184580b92f4ff9854b9701c6e5a3b5026bc4a409fd79ecae18211f4b33c48bbe242d17871e0c7e6361e8e5c3439b9fe01055f9fd1f355b66ceeb805c2fd5f9127c1bdcd9764040bb74267b337059c8e46853585daf2387878989ae3decd086e3340fbd2dd12e72579277fb82c5957279d4ad2fe30ac37a4ecf4e0528a2bab3360ff5156f04d4f0ee0755a581dee5bbed3e72fe6983807e320fcc4d99528a9e4a66c9e6fec825b23dfba1c8f30abe311f04d2b7eb74515f778c8fd211f9cbef8a08b8ded7eb2a2ba333ff026d942baf49c4a3e619e516c78be0067fae2b96fda1b965a0e71bd6bf95e8dc4871a63582a1d716cde56721e505a894a693769b6bbf1cc665c951e480ee9245bef451d94803d59a8277db0d0d2fb42a691b0fa5c23746550c20380eafef354d224f8caf71368d615e5439ff64b86dfb044aad4706088a0762bff19930e5abb47461eb0148cb9ce7e262bfdc2c2f037444514c25e007a0240045e (by decide +kernel))
         (checked 10156 781 0x2353234a1c74681dad7abed4483138eae9e6198516bd4a6cfed9d74b567cdc84908222eb7bb67cb6f8a87b7c8c4d84470fcdb903651987df091ff3301525ebadf4ce76248ac8d9a76dba72d556a0c2e3b18288cb6de2537daa25c85d1767c4face79c71dee9fe3be13538dfcea4d100de98fa65117244ff7fb69d8e01d40f7da25d4bc6f48eadc7967ce807ef44e61966f0e4c867077a3659731b8ecf9c97400a3a31ccebb694b41911e113c6ef2a49a50ded7143f159531ef8bbed619c307e06bdba920fc56e68944484d2c6066061073d10315f68e11ea2ab943d2841cfc3b2eb63a59b1c3ea9bda47c58ffb04b001a80a2da96bc79f5d68b34a22c360626a32b0e9bc9b8d37e38ecf83f589088aeb84ef26f32372e3d0aaede690a7c5dfaa92db68d5dd67cae783bc579b2935b251c3c551a71ae83e5477615119576cc6f6b1115bff8da299e2de640be2d7c88c7775f4acc33c220a3e6ae36d17914a90a7476ddd33a60a0d6aeb9982e39b3ad7692dbae3ae6ce2fe89d30a2997f9b9e3f3a202a9f27f3ec8c437c0f272f9df2ca55220a759bbc60236c1f1dc766e9760 (by decide +kernel)))
        (merge
         (checked 10937 781 0x13e60c11dbb7c86069025cd6bf76c6075375bf9e40a555c6ef6338e13c3a1a377cfea08d3fdd59b7556b653c4160f6feabe7b37d36f8d73c4f0ade893c6afb585258a47a2669498284fd698bad0f3980b2eed106b1526c81ec6a9f5c8ca37adb3efa18479d8ab97ef1242601b2c681b1dc69de22676a42e2d951e4fe040ce9cc7d6262e96887b0ba04c956e23689a06d9c18c22d29e2839db3a71c29e3c577e0b46ee8c2de7049d097d45a41d44e624b031d18983d8794bb8eb7cbd579bc8da3dbae73a9c488e41bc730f4d750690e03e0e36ccc46b47f8aeebf8ffe3053d00e18a7c94c747a43342da68e72e8537f3644e8266b204888455ced0ffa0bbb1656e0ec19edf7b4f2fd1ed6cc03ddd5d3f3e08c1e98796d88cfa2be894155ba02236cfa324556b8c08c06a2b7eaa2f071c8351f8fdbd412418c75a4c12e9e4c573a898b8bd9fa1aee753160b7f8c3c8aae1113c51479c84c0990df1998a50d3b1b50d7bbf9fd9754ba2813c1656722962a1ac76b07d8a173ffdb8c4baf0c13f042d814f2e25871c68ce09ad875952e3585a79c162fcd576ad720a0c0e267102105b32e16ea382a31fbdc (by decide +kernel))
         (checked 11718 782 0xf40882c34f2a1b5658780089ffdcb1bde0c86b47dca129150c607dda3f5fb7c4f1f92931c78dff7e8a1288ab66a6c6929e2f18b453d7197a5fda9d213edfe54df3150f3ff55cd9d4483be2dbd47c605020e354afac808eb2f6dd0e39fb4f3d89bb7b8602bc03bf6380afdc7d12b8daaf48dffac0796d54263056beb417ec2f01134023c881cdd930d73b56c8e2614f4b39006880e873f65f0ffea638310366e9450039cf85db955a442c835a6407471f96e864d925180f34ba38650954006efc9f5131a6e20bba779a851f00ef30afeb2fbc71bf394bd90330b97c763098b82c6a82a2cd982f6eb0e426faf3a72148684a0d7064751f33d03f9a36411198e4ed574eb0048a8465bd78253bc27010c10fe2e647ba30a0330cfa67782c41bc00a1f570235480a525c4ba550069f344b092eeaa03c319f9991cee4946f457349515af9b17961f89404f67ebb0e4f0c416578260a5f33f5ac57d7c3b205e3c16717ca1da0b9d29cff6d883f0a1f16ab4f4e2988eb208201f8c7e775e0cca3a3f612ed7efc379524e71ab6d0aa854e2edf444d7aac7305a153b9f1a7eefa56e62b2b2 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12500 781 0x290a2e7249e91b59c70e9343bf44906dee0e65734f7ec737223fff05ddd1c477b1ab7da78fc41d41e7ba4425c2370542595b008d40126ccb60930a5bcd3f0ab15dd1d99f4ef5a1ed4dc304b8819519f59921711b31893b6d7083b7f99bfd34aeb52c7e93af08849a5eabd65cf68f4bdf9fd4723d3a4291799b57347b12df0ffa9090ab706ed04135c509004785f4e6300dc7260fb09e897d7e24369bce81137d41f6650907742ce963d1e5cae5644b5d2803a7f5fd5ca1d0cc9185f970491ac0cc373b8b6025d60cea3848ab1a5e1ac418aeb93f65a10a1f92a238b47bb15d89695e76da6dc930686975d319c84300746fc097c1533dbf3e5bd8727a601cbd5b785fd89eb845e6fa4b63836b61b5266a9d779a732635524cd5a12366870104dcdf548cf24c62e7f33fce3b763f4f4858a20c17ccb72a0a175c4720dafb862bdded175ed39de00ba236e86ee1b16bfa0d8413a18fffced3f8455ecd0ac0285d09a2c4180fac234c9faaaa21c140728e08b24d124c104ec3f718dbb5401bb26acaccca93e8aec0eb8787b2ef5c8841fafec0ba545388e73de3d3537d5772 (by decide +kernel))
         (checked 13281 781 0xdaa96af50c32fd429d5ae41e702e6a16043f63280c6cc008195b126a43d2859931fc478738d4422c3384c0853448637da8d9c9f4f8ec6dd54b389c5c77fb8bf7e6cd6be5330a983dbf57a2913047969d653c70bda8a00863b6949301febd5f6908e3864d3e05fe5d252fd04bf17715941c88c1fa1363b820840d3a37c86c49cd031cdf44d73f934f1f17288522c42031ef16df4e5b92d04c9cbfa6fefe73a661a3018b1bea6bbc268b4c46a9e6411be9e84693372fdc3b3933030058c9e1e6969db45c3851f7e7c1c6686a539a2f37e2644898295cb8d66cfee45d313b5d4bcaccaa019802e3820580ca895cc8c67c048baf82abfb44baf2c62167b2f84e83459c5419f8ba8c2f2494276afe4740626f91a0361eda053e96fc7b677823acdf221aeaf6f6becb248b971ebcd504ece32a4e5cd5de286b9ad6338c2b008b999f9a4e1533af1a9b8c75286c5fe0630e53f15444b0f4cec7fdfe81929eb6f74a32f2955f96d29d4176f99831ae73a8d37d787c8e0e926007ac3a17c08b559de67e76cba22ca7d8ff98c687737d100ab7be8e8efa522745157b20243ebfb4e842b47ffc961cb5b6f1679f50c0fd43a30c96 (by decide +kernel)))
        (merge
         (checked 14062 781 0x1c41635960470f057cbe0189d8a512c55061cee5cb7c8b7fc04f2299d040f699dc447ea27f48c512ff4bfcdd00ad1cee312ff5175e2260a2285c9259f6a04746a8a09a65989c11a78b6a0b907d1bf78bfe1275b5acefe527e5053363d335e6d0f70d8101843fede47da98afbc4dc8a8716d06e96d050fe2ead619ef56356c8f1f8afcd448db09e0ebf091b36c16df6cb9643c9fc56983db8f3bf2a7cd5b001e2931e2955e40cf812515f151ebcf325dd1fd120f38edece7de0d9dc5a3be1f29aa072d4a45a133769b1dd46226b149bdf24d20bb4939582b820e0b1ad57301b379a5df6edb00834f499fef2d1a39cf090984177478ac2291ed7d6400ed445e2e9ca615430586a46b7576372c399a9f65eb5edff2602332c7efe2012af700ed399d4e3212f2acf44cd8e278537a18f83f1748e4f05cccbe2485da0a63a57c049bc0d96b63fdc214a9fa76b65b35fbb931f977d68a209a78bbb5f41d2fa5b80146c4d3b9d4761cffd009dccc8d79af3ac254911d8d3b3c08484bf4592d2466eea960bda73bd6475c0ffce251a898cfbacb669c27cc11d50a5947ccb9d8b88f92c25f5dc7774f639a41d17a99ce0b718ee426e4d136d9f (by decide +kernel))
         (checked 14843 782 0x17d8702f4d9c1b3eaa6a038df5705fa34b8d54be72a6d728d39d8504c68365bed447c43e541e7328cfdb8053fe39b5edae882cbb7b96245ce8e26b177bd0f04587dbf141a6cf219db7ec4a21d49baf2e636c7079cd5044a3a4cb29602a419902ee3ab881ff4586232c4a75dd75dec91223cd34c5c9037f0d354dba3816b255f5503a8840e08cf9bf97483f2cfc98503e5dce042ed0373ecfff80c7bd3f4818e5c6ad6b29ad48f1a053f2669f3c4ebd8bd3005c5d3ba32e39bad42b23c2655869ba3a69106aae6b4ad06f61f6fe84d0e051dd34423e5ab389695f4e4f0c18ccba5eff0c8a17ce594ff7580247165f6287e059502f248df40f362f2ea6015d115b1278fda20a577dea8112699c92f6729eacbe02673ab76567c25e3a5e2d16ca4b2f6f443c2470cec4a3ab0974ca1f9b768dfefac1ebca5b5c596a46bdf1216b580403a9e4dabb2c09d8535178e49dfa11998203edec5e11674dee84b150eb87eacdbafb0c140109b8fa0e2fe7671945ef1a073dc6a543e8cdf905b7f90478992ffd8235a8a5b8c1fbfa91c504ce038d877dbd896b748f074a651d9037ab92f33913c8e03e329fb71210ffff8ee8db54fe2c23d8e9c9b0d (by decide +kernel))))
       (merge
        (merge
         (checked 15625 781 0xd0ce2485de3882d5799e82f65e82e8a83b293bf499c2ac50d8e988da571ca6b79d2a2fa1c7e9c614cd83c83a121265c250e39b0d04d51d80171f51f217a777254c11368cc9a6da931ecd8f4870e57aab9edd353abe29a0b86802fce454d03506bde2c454cd2b413e21554cff778d2b467cfb82d70e2bc360c535ded7e52d6dee143687be1cbee76bf893dc6fe2c1b44292a7a2851704beb817171ba73d9af16f1d24ca3fddae77e535d2eb65edc65cc678c615402ccc7f25dfd474d5d1c8788954e68aebd845a3c5f72a688487710f2e3e8a42f84c4d8010ebfcfc6b584b19149d11f6bf8335754af74a2376d0bb0bf9978baf81693e8184aed360c636973c0fc5d2183a4c2845a41259e44b496dcb7c5a3e3928ad37c76fcf796c2b84aafe23b0b3f99714e8f5f8d870d2e9ebb809030db779bfb757e5be178ff3854d85fab82801b8b96ceab354f81f4fd4e3af35a31a7b082e50d2be3fa628d3d0da7896ad2bf540a7b71cef5857565d2cdc4ba736fb72b1110036eb2d65caf813dc207ddb6a4cf4198e3d5bd61c9543f9f85859575a00d1373b89818a43189170bca733e35259ca9dbc043e03b53db1887226bdecd7665b48043521829919f (by decide +kernel))
         (checked 16406 781 0xa6c97f861ea7bef236cc87d63240cd3899a1af58c1185bea2e0d53769076cdf4710d8a00e0af0c135e80af70926fb1fef18576e3a1de1f4a6934fa7f2d6776bbc374a32df5597bc22740ed9d50b96592e2cda002d0edad1e3ca2fbef039fbc422100d5ac627d2713d84709b3e348274e6de866404d905cdbf5d833dc794da226e54859403208db188ce0c30d912b2a1e76d14f925242b3497e3923ab7095bdc069c377d4540642ee9712c454b350d2ea412dc57f46da5e1d1a4632efa33efe25af0c62d544dcdfd702e994445f7ae6343d7b8e25919630489e0334dcef1d5657709ff030cc6b49be821e7e35188aa263c860fa8f8dc6e1135829f96afcdb8b7551dd56fa3250022a57f37a32703f173c9d689c05139f99273d359a9c250ba2c053a0d69a8565e51974ddd1d956f171c76e41c52f3e2a1968370d5d959f6ddefcb7d13a2b5952ea5eed0e2ee25e4cd3f99c9005d6a24d09e84e8f6163e91e1c2750e378d445b3e3bace6bf0ab38b6bd9a4b19acca3cc7b9f1d13724b8b1bd05dd19f33a84dfa94ac3db7318b2f4d6b25026caaa7d7997f9adc228773c4dd32223377104e81e267df094e5f74afcb7160ca561ef6dc42e06d788d1a81 (by decide +kernel)))
        (merge
         (checked 17187 781 0x223cad1c3c8d756d598bddc615a92baea9e83b6fe50183c452fd9847240b35078685efdc639d99f7904d481fa316fc69788ef5dab6b5bac4e0eb9018bc2dd4897d59f75b34789db5937c86049d49882cbb2aff0c418c2ed350a02c277bab025769e6bf5f0a02fd82858670558154e0f7470f3bea745e2413d1d66a8a05dddee37347fb781bf5b34628366d10c374a5f2ce995b19e7013565c67ef4205a7b3821017b257bee29923030ae6626fa641b93ed8f3ea73ff333afb0c89ed31e7f5fb4c90dd80eb39754087b309647987cc9f333e689b7ad335af197d2aa9f8811dd6638c20b37a8b610f8c289bc051ce1e501d7e8015304572cc2c08be519173dd5eb3e71b1d5113e6a713e27156cc081d097780f247aad61be15d355e20ee8bfdcc196deef9af8178fe492a77599fcbfbd95de163ec2bd214e48cc2161d53de9ea25053514c65eb798280e2537600c07341e2027a170a66d02b6c72c84b067a81230edc75ba5997078b6764c905e4bedf9ab114903e33767fb79278a152890b6a5dd4ab069ce0d5cb06b7289a35b37ff2d0dd1d94abbd86f142954228eb8e3de8fcaccad73661b28084a53395f5b226bafd098f19a3f382bb3f0d688ae5a8f (by decide +kernel))
         (checked 17968 782 0x1ebdca5aa069db99609410b8cea844fa88fbe0e26027d9121b911c247f04662b9e197cc0f5554ff28b4b3d5fdbf13a0df62ad9b554e1914563fff31f44b30da7d1a3adb928d77c5d32409322bf0a30f2abd7bd9fdf9e0dc5ea1c86f29a2c1de2eb9b4417a2db3646d7ab926681cf06ba14622f19012d933098780c7e8cc32195a0abff77b18d5459c0cfeb8dfdb6ff9324d206982616aaf271a6084ada7d6e445171e398bd2cd65979f2cb51fd12ef23fbee95dcc2754246757a2b148d106455509b304ad94278a6b819fa6c358358faaf7ea657f9619a9217a3a4b6575f8cbe581b6377029e915e7dcfdb79e223063fc0b4b3ef223c08e3bba94c3307058232f5767dd865fd151967fb5799dc4d46a1ac735b42b17ab5704c233f7d826653a29a9aa8b2504eb4c89627f73d3d9d2483668e3284b957cfc4ba905f9c0eb46dc2b744644656cf2476031932c3490e0d90a99a24b73cd9183ef6cbbb364e7a661fc3b6af851f837bdbccc3c23bd550865a26d182c43ab3b46e64808884d1acc302664a1771b95f16536a85f7b7f9b9243e99020a026c2c8c1057311e309155028d8a7a7c36b61f15723ae1f8ab0d8183c00b6683dbeca84a594b69977fb496d2d1ec180429987f5 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 18750 781 0x10ade18118027131e545edc0a40f9afa5ff5b610e92377f1f518cff1cb529a38d8d79cbd1e431f32dc839e6d30ccc459e33da40900d442f2ba9e97da97071c493c68639de63d5116ee3b774d798d4ea7cdbdffb6f83432af4d8882e1aeedc0f39876b3eb787325befdd54ba0ab3de09c9ed0e4326da3fce592d2c5543750f398bfb2612c468fb50d00ed1f062adf2d440477385f7472c07886d01f2fdae2ea72521041ee3e834eed58f9fece3c080c9ac2c1cbc2d117b1b9b5b2af9712615e41478d91dceca0da19d2d4ab31985017e0e00d3507d764171891c24994410aa096faeebb609bd52dc58bb60aa616a71f4dcd12997059d07a19d588895863ea239d58c46ab4f3d915edd5b68075e31afc6f2ec5475a5a3ceae83949fa165d88b2ea3847ac0f7b1545728cdbaca5a09a79fac0664c3e7004a2517e2a19bc625cd28c56aa6031698c9776ab74fc1b846e00c3a5e8edaab1239c20a799ce9531d70b4865d134fce438d26676c0b1ea373d5c023f07308f0e66a2d607a0ead1cfd94d8d7002ca7677cf939feaf671eeab9302a681da62e2000204b745129341b6224126ac7448894a49d5e5bbb1243d964ea504192bf953df14ec73e217f929 (by decide +kernel))
         (checked 19531 781 0x101fec7959b86452287d32d85f5826968e1fc2cb811dbc2f75ca53a93888ee430b54a48ee8bbc3ae997410cae53432c152a7c3be877cb1abc269bd102343dee87c3b1c53787e14a4860c0751b1018124ab093863024dcc6303991bf5c25248f5032cdf1ba64afc3566a86a150bfb199e3fb926f2a911a998b6b382f5fdca996cdd7c111b705bbf9d925fe12125d19847f23d986eadf3f632a9cd802a8e3b4f1b63683385e5fae71f1d4a459e4791daaf1277d9b863437a2d1184b806de31f00c8f99f19b7e249d85ade219c237bd1acb45c519ebdf23c63dac5557315129ae4e49d3a2f0e05c2ef49ee6b3866814a94d9997bea114b98e49b08707a0b944e2ea679689c671d9d88e24cd33a8c34dbe8111a75b80bf97396ddb418501b44e1bfa8d24e2182b1ee6fcd541ec93b420fc18ebe8d1a53275f3f8bdcf93b7f92f7dfb6f8e4f39daf6c8acf38302899be8c689cd62709262bbb79320b7db986637331e1e3137376679a11f220a15da553849e9fbd91a0f59e5a9738db9546395f1c11acf5cb07162b753f037a99a9cd607d6fe8a59a01ee92dc4733a40fef0b8c44f9727c20a39c5174ba721219f6d1d0ddf9265b61fa4408dda3d23a55f6b297240dec79d74c25134d09 (by decide +kernel)))
        (merge
         (checked 20312 781 0x607a548079cf3aef1d2f7413965c417acb0e8b5f645a3b27240e8af83c32a2dfb75aab7e7ba6762602f7e238b1e5aa51fc650d04112543aae26f71f7e401eb4ac6264a213aeae1c23e70b14addfc3b4b368389473d069fc85be7fa77792770e809df0a1033de0e2bdbb353e4f00414768c16521132100f27da6eb7e093f43bcbe3ce0075e294d55d9468a2bf5bb1cec2dbf13573e16ba7681bf71c18b5633b2f1813b0d080b230f7f30d3e13cbf5928896122f38572f54cc4f05a8a4e36d5f0d54bf14c8a525ce6235d1af025bf123a5e8cedc6aa2617bdca15b026dd6d86ca2d42917e3e9dbb038582f27285f68d8ce363672baffc8cceaae1b8cb19009a15c8b9b36356ead581543d8ee73aea072ee745356306eb52f07230ed342e0b1dd0226384373c7dacc94a61f1902edbda5854ba6db9118b336af2aeced5e5e4a95fbf74da12c46a1e8bb32e6585d7840dca35309fcad24b799dd59ffc496e81a1de57e5bb11aa776e3d63491d56c1e61047a06e4cdae7d8d8e8dcbdc801fa77318113365153e2397cdf40bf328b6e56c2cc0340b8ecb36346f41ebed65aba515091d795ec87ad3a97a21381661559ea64645f63acbbdcf3b84b2328afe039ef72de2ad2435b8 (by decide +kernel))
         (checked 21093 782 0x18cd79756ed201f4046392fd41d6839925a0db4edfadd73cffb66241342e020a6149d206264bea1143081f7e6b8b62a290de8370fe13ad8a723244a12b1513316beebc8ee63ecb09363e917cee73993bbbb30cd7f1c8483cfb8494e25af69f379993e338b509db0379f814b746f4da038247292e8e3b5a386ee0489cc8d3f740ae8b6de81b764f6347dcdd8abf87bdad2627685cce250a0bf80c448f1a6b2ebd8f65a5206f9ef0095ecba988d6df3ded02d711a293137763f985b889e5b4a3b595b9b002a7fa7344e096c9b0954360b1f885d10b4919a46cf49a9624fd0230f99056de8f9e83c331afcf65409ecda5b95aa39d04a8c73789a446b3b8addc8cbacadf17be9f4347e29718d004a7113170dc7a4ed1325fe6f802b946e813f4de798421656378b5c14f1a63816cc28bf1e339f96fb15773c468db0897e3c781990c37d2dae8121f98729388da1566db500f45ace3138e7d5d4594c630f773a673a86c770984108d1cb01e883c84971012ce0f3180e1e46cc507bb41bd6a061265fb43d643d72a50f7ecaf31c207dab71459228269c0425ba09ac319fd6c3c1ff10afebdde85bc853fbc718ee929a6640ec4bf917266e4574e16e2ff40bc2b132e3194f8c5c654e26c69c5769b2dc0a51b (by decide +kernel))))
       (merge
        (merge
         (checked 21875 781 0x1f265a3ea099da89ac570f6d99417c42580d425f2f9745e14ae2759624414c6598db6f994eda9015c8b2fd1e0cf0a7844616f56819e93053f7c5eee0276958c551c5201effc9d573b058603a23f68098a355b7e8b2e622b6f947a2dc594cd343e903e430585b8e9682d2ede035e60685d8ebeaa7bda48fe81bb80992fed116b121cd82414392b7b3948dab4936a2fcbe873762c1c4584daf0056bfffffcc9081c505f44564015c98abcef9558dc55652a2f95a08c5dbcb2aaacbc872fc31de67259eee21bc67fcfac702065f296355d49d39713f97afde447b1e3f8a2c8d407e6d3b796c4224038b03981d7135842d1342880bc787e9e3b6657de581181f24b254c2d159877ccc78188814102eb2c35cfa1fb6f935cb3d74e24a86457f2a317a2db12c5485dc88c03c0901a17783a2391cb98df90b60032cd50743abeffcb54e419269c7536a34361103b4f243ea381ccc02e654023e23f654f048605307a18bde1ef149104320c7907683e848c547176308f25966838facb6707c728b80bf90a3ae0bc4a7a363413119642262e789bf20e243e2d9c8cc2810251d351fc3d97b4d450c12eec7aa1d4535a83cfa418c3d3b83e18a6b9788f5f206a18 (by decide +kernel))
         (checked 22656 781 0xceb49808e4c43cd35a8f762671745d7102ffffdfe96c81508801e24f632b1cb47a0e7c0f559ed6d5d42812871d4e24ffa4c90e841f15ffc75da5b7fe5afcbfc640075ec141a43a031fc4e194fa6476c9db10e9d188041430c08befba6f6ecddcb06ae6b9304555a4e76c1560a4cf0da3dc68f39fa99393966945681e0c366ec26357cb171d4c27898357c1d3c175f227be695ce7546456b88c5dbf7b7fc7e91900aa51864095564b478abbd0cdd22045a457e5dfa5c9140586472dc6e6b097aa6736e6d50753cfcac849bbe8023c7013c54059decce32dc396ba2fb7c1d23afa9ae799b073acd38280fcb25ebb3d442082f22adc7f3e1511160d3a2fc6e314a0d1ba31a240f6a9df133864d9aa4c4082ade9e940f75b3bf831dabfdb194cdf12503e119992338a9dea641ef8a03c471e787dc85375fc3f48db02afc4f4b2af1fd025f87cbd6c198a9eade8683e6290414254e8f6176e24d24a5de0f7092191d3df7f0f3fd6af91229c2afc6e2974447a81c7e28d8288d210695eebfb4b633f16d843c9cdb304efe1ae5d7499946c7670541297c81ef54be041b717fd1d2a3471783466caa12f43724f0e7b49fe8024ca3df09d1046ac637dd0523cf8697d69b5671e95e1e13ef711f6586a (by decide +kernel)))
        (merge
         (checked 23437 781 0xbfb2a13c9f9aef13569cbd8c06d5846f46703095706d09b516910fc0bb48894655d00153b3a9205d2c40199da71082f4901143e8c9b3680b8d511d77d96a4324be3331226b3745e16ada4a449953d0fc196f36a4582d523dc2828b5463c5dbec1fc8516fc215d08cf22b716330cba660af48d4c5df94fc7a1afb4a8748944800ca3069f6aeab974d4358857585157a002d5c24158ad6d6d0aa4a642c458ddc375c7b2a013bb53ba64b3e057055d241d694c141f140998cff967bfbfa7c2078f72aa1cad0d3db7d0d7da0715fe25c67ddcdb73fe9606e4824d922641040ada8bfb4ef579b333dbf87d1b1eee0a1d49b461a1175ce821d6f79d07ec5b5f8568b8619e6fb1361e70b86468806bada668bd18f61f5f9a754a6f7fec232d845a13f3cd731b6b7dfcce49a18555eb39295d46cf53424499604037deb47a4fcc590d8ddfc0d3eeec9c8d6169a9e47e68ea95045a6c1f4e8f647039288635a55c797987dc8c091bbc7e124483625a89d7f432d970255cb71886afc1633aa07e9cc3d8862b1024b3fd9021b8ac3cec0afe12b75e43e2be4965cdc00e49d69c7c93b0a59ade6693b61d31ed72e938de7a1023ab1dad4865a6b481521a921af8d624e8410e5d927eea32517696927ecbbce (by decide +kernel))
         (checked 24218 782 0x2ec2a30b28c34741d960c187103335cd234891efd64c028a921378a9b42e97f4270f82d4e50b052fe08fd757ecb91f52eef2b99afe7cf5c5e2b200bd0e5ca852e0cb2416c66e3506f0eae2ed229f4239a8476d8f497c328c6e43d75c876d81452c09a2f4f7b0a716a75c6548c778cfc565e25730f6aa7b0778255aed713622935bb2db29437c01820fcc5653223ca9bbd1a916191cb5959cea4228f840f2715d729cdbaa6143a3fea12e1c0cfcaaa20b396325fd8b1577c8edc2675cfa70a17c676046bf4576ecf060fafbe7ccc3b7fabec8d69431cfbd1a9313f7ff53b08e8c1f752760b4787e091b3cece6cc670d518ee4250481d67367bee9fbeda5ffc75b2180e32936c055509eeaeb1edbe9d740abb9b1351ec242b48ab83243edc38f12f67c16c67a15409b747477eb74160699e0c04f903a467f4610481a6023e7594594589cc1621409a5e6222e155b2d7fa12996be424c3ca8972839d0bb2cad9bad81c8d5fe65888b3b8796cea86db2a846630a41bd05747c19b82e7ed25063dd2d773a863fe69fff5575f6655c21cb803129ffaf66780f8af691f2a6195f0a97d8ec890d0eae3be7aca919d65f94f96b0517497a4ebd89126eb184234af65189ad7a32fc27c6ebdcc6574b3 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 25000 781 0x87a3249e260fcfa78a230c5e40f81e25b0e66d859477fa2011c411f8f85ca9e3a33b45226adfad9a378ca129a00750dd8a40e742a7d8ee9047f0fc34a4e686911656da8bfc67d5253d48cff43cc762681763088b4cd7f346abbda2f7fdacec5bfc41de186786fd4401f9a69b934d34c8d54dc7b454c684dd944b6c3e2367a9afed43eecf37b0ae4504431f474ee1bce36129767dbf472942842f50cc14c32157833fb8cd4bd96b5fa91d69747b1ffaba0f608aeefab1d324d2dd391204ee49bedf95d9a94a6315feea14a6ba2ad62d364c33c4b84d09ec12aeb6c741b9237d64b42583febc9a2ef32df58f27fe8c284162debb965062d51014968cbbdbf9185221ec4b559335ac488074a934bbfcac2231e75cf9b62a2c25d0d992697688c0bd42beae2bfded94ddc8f7162dbda813a5117061ec47744cf8d37cd4e7744b005614a01fad36765873ef182f76bcb6bebf9866ce09d3f86b42dcc4aeff9bd1d63689cacdff89561dd2e18c61006cf829b927025750697ed469c8508bbc7ef60786ca5e1a01ceccd59f153137f4ba2ffa128ab0667d5d22bee0190a830df018a59aaa19cd6fa113ee7c1a8734c57c430bd8687b03b4641f633285a719c7f2738a5fe93544dd0cd451dbfd5875309f99dfc71f951d5d128df4 (by decide +kernel))
         (checked 25781 781 0x2e39887c7db9e4d14e64337321d1b9f5df19cc74bf7cd785331bdf8d45ba852f3c1e7a0884bbcf78239edb2d4323dc951af7107cceb50cb28dc6744c2220d829d3bb75e37dae7be4b3950c1856e462524e4317a76512ecc138e2f554e5cd9ad3ce7736a430dc7281063f2e7df215e4e836bc7dddd0891657a75af36b2f3d3a5e08909325ecaeaf162faad9446a432064e7c095f1f85b8f9cb6a971c715dba4abf411e7bf914565fe0d8a7b7736e439691b93da8bb5eab133bd979f045a0b059cb3e2d6af7df728dc7e8965b00b292f476d4341fb4fde7bef7b0f788e2c0d97976c31bb2929ffa1229abddb3fca10924114d3314d331131d8782ba9716830b6739a03e6a7759d163724a3f8ce469308f622a72b6533dccd9c5053367f809b91f9914d30a543d8ca0664c37ddd7784572ccaa3210c18d0bffa1994447d741ef529d237894be9e51c03c54f4a72a2ddfcbdd7e639ec714fda37cf9221d22ce08abb431d010786c7212691117da1cac36b1035283599b513338e89c17960cf54a1110b3848ae3898c0a3ff35f08a18daf2456aa66ad09c49ea15c8d674cb87cf5a97ee2d3fbaba981b0dc3c528987bb22f4b1ffdca16dfef15467e6ab160abaa77fd362605e (by decide +kernel)))
        (merge
         (checked 26562 781 0xd3f37d9f920a710540aa74e0056106a34ea58ba0cd1b79168560b99a5bf9daa0ea94236e431da1cb896e2a58474ae6ab344dd9201c068713dac5b1a634ca6401a408a2a6b4d0ddc1e5f7729810a34b3b9859c3882e110b00f20308fa8ad71900986b113829a88bcac83799cd7f5065bb12bdf912d9fe8887a09db200e15434ba1ace15644843b23d4f3a7007fe23df628c66dc6d579ad45f2c438531ead0f300fbf8592e497272241c15d91d26d211d083a3694b250b8080c591cb2faa4164865b90d55756bc62de84de33956940487908466d3888be57de0b454d3b6967a11102064ca59e818ce3539352de7172adf913f9a51ec6b4683db1660e19d23518e780bdb7a7a145929d5b529a695715749b4516361cbc3866d960a53fcc9dd02a801e2320072298b9be817cf320f672641b0e4749b73329363e663dc990b9e2d88485eb5cc5e9c6a6f38ae50542b59a91a24ae9cc158afd77b92bedafe5e33894d6994375f1012a15d117ce7ed471687656edf27fc3b84c5bfed2a4f71ddba9b5f6d31cde0b75f78400860095ff1185a92d01c0c16b0dfaaa5b86f4917c89667ac2589053ba58ed65cd8fd0eb61d82d2295af82d4acca8c827cdd5279ab875e594ff98defaebf03ac96e0b3e58ba9fc94339ee24da91cd0f (by decide +kernel))
         (checked 27343 782 0xecc76ba869509a744f7578d5d8aa0b88bf113701a49f375062095b482552b2a139bfa79efde33e2db69733b95ec08aab5d1a7b5da63400b937f393c8edbca504f4876951f1f52a15eaf7f43b93766569f09707bf395168f56bd0c0de97918f8c32326fd045f57b1b941262eaac08771e5f9915d5733bf4fc3bf1778a17ff224dc0932dead4826e59253fe8cab15914b5cbf90483c0b24b07f854ad83688d4f8b3f8bd3fded6f8f4f40e7bd400a779e7b6573a9d3d209d90ff8838ab33ae2059c7852bc3ed5213be7853181c230a2d86650c8c8fa7ae5f3646c5a78511a8cf24d7981ec4a8cd583d00fb6b0402424c07974f24dcd26ef7259f260bfaa34b1609f95990ade6b18d5a81544306632edc5e4797f6d7bd77d2ec6a9915af62eb5ff8fcdd46f3e8645ef748fc4da1447e30e910d35ab5ea58e116243ef18acfee277f4d8e77234b8f2441054b03fe59f8a262c6e48a3bf85315dccfabe0e6ebeb417929275a55378c6463d000a9bddabff2b37c0c69f9b071e40ac8e676a788fb512badce62d9c32d0e0edfb05097e4d3e05c37d9abec96156828b340c1ade713e1d2b22f563f04015bc9a0ca4c222821ef4d823cc8c0fcc9d2d8d9e299b7ee861ba5be928da2b7816c487ad5137e404065966eedc869261618de752228cceebe (by decide +kernel))))
       (merge
        (merge
         (checked 28125 781 0x138472a782e0c3b0cae6535801646ebfff225106c49b2cbe248853a9b7bfc5dcc4fdb69c35373ba01821953c54c05cc655836c9023e539c568a4d0a5dcabdd84d3559c205b81c1dff8a06084d2fc4c402a0978c9882d724c363df4045f8db6663ef5e87dab6ca28ff9d5e0f285e29de72278e8fbe889cc5bf253a8a4c64ed3d79653d331a78fa2728464dd4a0d7200efdf39faa2ab8e5c41940d042339c66f4e5ce63ec75ab7cc9c8a3728f4cce486aa2b9904ea373e58df2fe523fb56f5710891564ee6bd998ff3fd5a0214845a3342f131d651112a932fad5179aad06f4a8bff7c5db0d44c867a99b58cd94e87160fc7bf300aa4e527b25478330021a53318c375d1d361916a8625dbd1a2ff559b13911c0ac98d439024d78c02aaac95b75dfead01562e40b2b1be94713d3f4d5baf32d848deebcf07677e0c463d4ebd3f4b3e929b2233c89082ae7671a6ed19436672c61344c6884dc34a7e1f3b84c1d05469f656906e68455bf322b9dde104f0d7a6324c182937870e62c959e879a1ac7a02c470f3bb6dfabd5c526c6624d5259c3b6fafbfb55daa679b3b99bfef06a9d69fe0acbc558a436d5367bc2eea6495d7148f27a9953500c66405868853d109f82f0140bcbc34473f5c7b668eaa70d5b79d2096c4bda5957d8611c7e127717ec220 (by decide +kernel))
         (checked 28906 781 0x194b6a6323250951362cddc33236047fa9709a1f229dc94d5156e717685dc44a60b29fdd8c24cf7333dc2a105dce02ab60d136f32c0c4ad50b70602a59a2dd652bb35921d224790f17d4632e67128194b38d95ecc5ae5a6183e09f3c35186c89fcf4f09f8863e81f2e591660b9e7351cfc04528958211b6c30cfaf8cc556c5f6a294fbb61438c104cb5dae8b0273bbbddaa53fb8aa30a5e7ce25f4131ea6ebd014d4e0b6918d87aed2a57597c94d459ed533eec546054a2632d396bacd48364f44e1229043f279a15cefbb7a08b0e65aaf26d7e2c6bb88d5d01680db785552e4cf1aa42f7497b1054128370c9589b7226f6659a8a84b21bc44fea3e8fed7252501fe703baad389204b8f65ef0ad0ce37dd8baed83c2479f8e652929aa3078adb32c02060c30d4eccc9a4cd05e453a02c89bea39f9130e64f770f02c6aa0e9fa1873072a752b0281ba755cc2cb8d7ae4b1aef66857ffd9064aed9925e93b959c97ccc75c1c35a14376e92de3dea43c66ebcf4b7adab915e706c52ebef9aaa71af0f562b8413d4738fd6ce420edffc540b685ffe26fbe17d3db6d45b06597e0342521bc4c60c560903d6e76aa5115eb2b233f782a4b5d63e1a38e7bd56b1508a7685f65cb473e3bde86477aa9209c3 (by decide +kernel)))
        (merge
         (checked 29687 781 0x8ebc171140199d4ed279dea63a9fe59801733c0a08c13580f9219b930fcbab1f34763e86e12d55dd89287d913991f52cc907e8e56d8d3bc85340a265e05d786300852451018d850318ceb987e24b2b0d8fccbc5bd9a4dcdd2f6256278f4185d645304154fd3684385cecc47b7fc85cf163dc16603360a124383fc97dd419a9c92a8406400359cd59b22d793f098a40d7f7ce05ebd2e8aa585fbef99e85ed100dbb6b7d378c51c8972cc2f580b1e20d5550da4e922c1c59924fa7c0da1a47787ab31fbd203e591146d7c39e04a40a46ff103cf87f9421e7d033fe50087fac39106095eb5292f422395f61152be192684cae5c3865f93f99c1e1e27ec16fdc5e96b20526f23a1858a15337f706ba1de259cbfd69a8401af95eecb8b28b646b53004664df552baadf83fb43c970ab20a888324d5029fd4cacec1bfee8def03229aa76d865e26591c978626734939c29086c460a090c847f9e0271e4a7b3d88d0533755ae546e436169a92a3ccd888e3476bf8164ab89ccfbcd81279b9c5e4970b6dccc28bb1f7a59cb42bb9f251473ded936e75e9e469dffb9151003915370faa69c779ecae7f401f06057e8a55423da363e714c41fa5445c66deb188482639124624667b98c56a782ac5ab0abd627164925a9cca61767e005f19acbda7013a010766efba686a90 (by decide +kernel))
         (checked 30468 782 0x1a47e426ea9a36515dc8e624acb32f4c43005c814940c19f36e74e3e69ae630dd82415eb5e332dd9eaf75eb6043495b596780cdb651aadddadad25d885345c4082da2548df7c556a7e95ca862ce928a2276666aa3ae2c1200d18a81d297adbedab78380bc557d05b29554361e07030a4c30fd98288a751509390688b519da3ef118b782c2acc2d77e17634636bdeb38178560bac759c5cd7b0a0baabdee1e2008239a8d86e073c35c0668b1d29741ace92b52d78dda7e7c1aeacbe5ea904d56c37d13426537b02edbe4cac5502f12b82b33cd6cb2087040922565ca27b726a9a3126620f16a3596c61f4d68873688bbef0ce3c455c5c5df03f7eb40daeed83c469a39d57a1bf4c13e9527d64e951aaef3ec532d290b6cdf7b0f65a54ee61cb3a7ba19957a8a008df267e47726cc136c65c03b8960b6195ce70d63a18e0dffce509994cf081fcb6bd490ecef8ed3966ff943a2b982e6d969daf5f2d99992c703536204ca5bb9ddcea48e09112e8cbbf271bac9e27c28ac2a4dae26a1aff30f4a818cbe13310df83a5d54486b2f0f5b87c33fc4acae1b7a4eacd4c23688b27a5b15e4019b6553c844d1473a3d81bc282bd29defe162cbdfba783ae38ba29105a9999db60058037113cb10820465a6f6f1964bef046a62ef266b7357148433a66be1ff3a (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 31250 781 0x2d529e4f9c24cd3f7a9e41c22ad14e67bc1134a25d106e7e5f9cc0188f027f58cb12af501ec6a5e7569a3c61c4575cc6d9e65f55492802591e8c7bca261c99218c2c2885047541fbece767f0cc5cc2c73a289d1e13e383a168776eb3ca5f954313def1af93970ad1773630d649e70381f216c3c75f66f07098e938895f0bd6d67a5ee889fec47a8342d0cfbb7ce51897b1871a883055d2c3c4c86e530e49f9d89d6fd169a2a87e8517da0db1e58b7153332d924b58a0baeba7d8f45edf8acdc946d31ef81d99645dab94fe0a1d934bb9c93f3961b9895753b238b0333976bc753408fbf3e94f211180635f37dc671a00b50888471c0a23ff6bcf15cb19d80121f9f3f9aea89ae4b768887775de70e0eb87288b87bdc6023e8a712e0a3e8984b41a74ef7fd867c212f9bc4c5adb74a98afa267c9085d7c44cfb2fedb3dadbdd55828a60e3e44b4ae2a1fc68950869b6276ad51a6b3b9524fffe84b8a001fabae478d4420bba6f1354414efcdf2632defa14e95775efdc8750f03452fe6c2c729f0388a9c5c22259bc7ac1358e3f347fb73dc97e5268838e2a09a8978d9dc59db60f3c7a3b5febb2b7cecbd748105d6e60e9cca09ae8a09f4ec13cf447c2d5dedf156d9d828e7e36b94633e72e9fa52192cfb7307b2c133947b2ad93eaf277c9b78e4 (by decide +kernel))
         (checked 32031 781 0x233cc9b007a37a17266968f13f97b7198c2634aa39c89da2f8c393ce9b01392fd9f1147bdf7fd22193828208b401787315cec9daba096ef4de1d1535547e591f8b7940f0d5e32450db3797098265fdb36babe4e4c5ce4bad215e8eb86ec455631d164aa815e3b987704701acadab5c144efed1b1830fc8d8cbe3023c453b6f574b9efc36ff846140597176d0c8e5a7b4c6a0fa01c602ba01721ff208b7b36da2b7b6de51025d114e28e663f11943e1556edcb33bc0a98be4ff7a26099ed2dc09b9751b69952a94412b97e6a6efdbc8c2ec4ce84656b2dd790ffdc67c63b31089be950e773925ae85377959f32b9589be8a6ebbbe35f76e2656d5bf1273b83d816d05b9896b2149ed8e9b3dba84d776825d84c21601dc00524a5f8037aa153b091dd44e581eb916ad004dec3cc47cf9a734957a96bbd165b7d56cffcd3be14a6f24c3bbbeb7d7dd9e8f6868618d58123d13619bf422f260fd8891855e8276f3951a093e8f3a14d7b47da0885dd3dadb258a68d90e47783631b61aba7d53f2056ebb5b43890594b19b9bff91e191d709ae69a2635a09b598af974cb288f34f343b731ec348f8c8b341b62a611c623b3e74adae1c7b732a039b22882aee3ebdf96fa60edf4f49ae0ca7d72d837c00b00cab02ff1 (by decide +kernel)))
        (merge
         (checked 32812 781 0x1bb0a09b31a8e10891610b3001ca78b0f80fc7782d0e8fd6b9c8e0c9b6f1cd35f10c803b9960fcf13f11d7f8ecac62e148fe7ac2354c7fa52fa18010ec9f4faabc3b6530f63bf5a8bb64b38463dbedcc93aa34ed56466e42e6d2d7fc621b282e91b7fdae6458e1ffcfd3481bbe95c9fc8ebb6b9b790517a58de74d0fb106709ac7a6f558a4facb6b9f8c857a55cec8d7d02635af0616e02dee13f32a069b5dc7d819889b2d8448921c51a8f75c3b739f1c3b1a83afdfb5ef10643acb48ec4926cdc9065241d023954283055bc2caa89ea4dd7346ce9414b8bf9bd6951ef43cf89c7024c3a40611af3efc0c76ed1c914a9a1f1544199707ee469ec7fa8b0857e3a32d50825bc79905750966f0b2a18f373939e6f8617fd514b043445aacc2ec8f654d7a7a90665cae070b9fab92d5795b749e7c52ed14994c853f419d1799ae7b7d7056b04f56bd6266e2ee52edd2c8f6b00189eb9bb3d66fb421e86d96426165c8847937aebbd792f5e667ed2f55fd2fe50b7466e9b4a02e58402c7fa8b117272eca34e3262bef056a4b38fbad25198fa3ac854860c7211681d08478f9a15b09bb6315c5d53dbe75f9f9913a05ca96b1e3a35383a4ca83d600e21f583b5db766e8e89a8300ddca0c318939bc7362617e8a8633dcc9782db11e56e902866f31e51f625 (by decide +kernel))
         (checked 33593 782 0x4ce50bee646944eb572ef58555fcc75955d40759a8f5f01d29ed85b57bbb8e246a2f032f372a6628358e91d4cdcd1c93dedaf96f5ff3002820f420a5a5fc9f1a627ca96eacbe581e950284fa2b777823387ea5f23c68d1ce4afa4060642e2c4a64a6094d53305c74c95a8bfef0ea358867673fda939dddc66c624e2ec2e4c2ca7f31f7137407d48b9b3f21fb07b9db96a18d0a91076fb868557ed580e08b31ca9cdd1c9991d65a5ccc92822263c28c6f1790903e357442e7c8e6aea7c26a43671acf7d894f3cff5d093418de0f4b485fe646d4499ada4030f963027df4b5bca631c8067ac9845b21e641f9b4b1925794720a055fd2f107b18a1e010f519e71dba061bcbda34f868198476cc19d8172903c9c3c4d9eb877079f207172917da24df95886bfc1c929a9d1813756ad29aaa2869a0fb69b5c4084f50c0cb3da73da9d1dfa5a963452c1d91635232c7d4438ef44af72e633f3af83777c9979615e0ec38867ec8577237598eab53ac1a302aedbb4b88472a17f1acf74d77da53c6a7516f2977b417ec9c33522f06e4606233e213b988fe9d54b9795db21a31732807bb23fa94f10257dc46bb9920af9ca34c89cc27d8010e569bbe6bf10c3b31eb9b8e2551dad16b26452912ff0055cfac9f2e9a7dfa93ca244c0b3b48d63ddcad13a0 (by decide +kernel))))
       (merge
        (merge
         (checked 34375 781 0x7730aed847bcce4e7f226609ab0926d62c7a4aa2c18a7e3650d8732c4203092dc4bb521d78a6b3ab5448be3551df3cb1bfa04a661474d77cd18db3ee4c3bc34fb375c135dd4ebd3dfd6050633a1227f110080f2e3a5ad9310f637bba1ff28ef046c39d70d15d7b7ae258793d49690944835e99d52933adad7ec8feeac209f7424b847d23732106cc0efce04b808c2405edd0961c33e6c0103af09866a4a836a63827aadd0fb38278357dbdb93061b0a715b41b41ac970c99ddc92b1c4be8293d99d69eee1b6c7343b672f4e2e6f32ab1bb870a67d904b3cbe1bbc2b0f0fc072a8199067e0819f9f467002b4ce5cace1dd584f6619e8dc14f6b256e455e5f054e468d3f6e802e50ddcf883af64a43651cd57a59dd231b070c9ee029eb1777777b95da1e55fb2110c5652e0734fb386e468dbf58a7dcac7ee4f3ed226422b0811b9536b901b5f72a750c3704688faf43351537dab6b86948732c49915e813dcc156da230ab327173fd74d653a8267ab6bef4046e6ec4b644662fa9aef522c757182e92e89ad24b2b8e57ecf0ea103fc2369a9efa7667f5d4b81c023774ef4fd28ce82736c03ce2bdb2a34c420e472e94d9c766ca6582bb5ec4e5901b34bd93b5b18a4531ff93ae5ba459f8b1f0dfe35dac5eb9699049afeea5f999671a3a7088ce5f359267f (by decide +kernel))
         (checked 35156 781 0x4720926a50f37100c5a099bd58e9c225698ddde2b70c9fa1eb32cb01688e9d131fe844bef093fce0abc3eef3790971b5546ffd41f751c119850f26990be86d34b6a9c22b52b8a4d336d922114e736dc82f9bcc20a999334256c932249c47b8f7ed246aa8bbb21b2b906beb24e58f194100ccb6bb39ae2ea496bc9148c6ad0772b03c62a2c09d88a205a67bac0b5a97a7d020547e1c83176233383e62c6c6174702c1306ac8d91f41a6374245dc565958c26669c90aa67c5117746f22467971951e30302c0aa796c99fd6ba16cdc27b19a854f9bd0a76001db31c2d65bb9a7cbe2e127146c490b41358f1aa216b993dc6ff5674b5bbcf99d21ba8db45cac6da9c2c1f0052b99d2bd2dd26e6274cf79407194d10466fd0babe4443810d0b20962694e6b4b3341616dc812452d482789569d72374a0401fdfaa066451df6a351adc93d08cab3068722187fc7f985b57798bf5d539927ea6c207a520d20327d16a39951a2f74d16efc5e1fff2219f2cb87538319fb290fa91e025a191d5ba3d00dba4414d44c42d528690fd415e49504dd6f083c5943c457020f19005e438ab0cdb5501a4635ad37949d889bb1b0683735f7bc47e0dc88b20f90ee5bdcf8ae307fa6e81e46721a7decb522d369408c43df59ab34961759e05e20004fe096694f05477c86eb9d17ca0a1f5a86 (by decide +kernel)))
        (merge
         (checked 35937 781 0x87d98fb74784d37d14509359bd839f8f1fbe38876a4c8110e94d6a851a85e98cb84405f691e237ad9fc38573b78c3c5734b02bf041159fff633f9dabe8902ad883dfb333973ff9e5aef765f634399eebe14eeb7869868180c2e859becb878b99eaabfee6ad95123f18153ff197c9382e1c1dc53540fc8193a231cb577592a045d9aedd206f5985d1bf2f5ef4f42b495081d47677f93260eae925dfac9707d4f0b319c04578d908403adb394b390338d7d9438e279798f13d9ca36d67791e43cfa4662408c525585f2f717170095f53212815da0dce8a2cc43caf02d326516dd895f9be8159e9108eb68f63f15fa2ea7dd0f82f3167d60762e4188f1fced7d1d4aec7ecc6e11c911b0b8da5e1173f0c1213742cc655c671e661954863c8dde9d7671ccf2689b78914775dfe7db07b2224b004f040e2450f54fcdef767d044dea590a02b83509ba0743e3a6c1351d41719f2f105ab4737325a8b42c432c98927ceb2d17c9b47e42414132b7f288ee2130f1d9c55bce21892dd885cff60d98a1012f0eab44fa5433c9e661f233d7e1d8661a872bd8ba7f838d6256bfa2d4b53b97102325ad6efe2f201315eab333a25ce42613ca9b2ddf7813244f3bca2c0b6a5043dfbbcf870b8271b44cefa82319d21b9383c15a5e3c19e49ed057af0fb56 (by decide +kernel))
         (checked 36718 782 0x1df61c686280cd680a5140654ade4d8dbcc023730002fe869a003f9f3c861e8cf81c6bf7c5cc42ca005e36fbc14976bc262976afab8b0a88eadfa0eb6312121b5b0341450813bb1fe0c8e00addc4e6f34fef17cb53119cb9d242f664bef90e57528618b36ce89dacd112673979b4438661db504dd5605148ac1468315c6e6c51c8e90837dabc8ebb5f98e73068356ed71d7d881651ef1cdb48cd3d8195e2bafb82d9d9d52c454201c5c920ade8ac9e36bc224d99b75c6e36a5accc2a43b858c34b6f43f2dd2a0959d5c8902d9a7054b9381423e08f203ad807fc1f1d3eff985c53be000b49543aefce5331c8698ee69265537f475663c61f539f880ae2d69a1fec48c848cfed6a4201ddc99875912d016a5c435a032363ee70110a8a75008efc30e9b1bfb6d88ff77d293d9f8b5ac082bbe273da2c772e7cac206b99f7695f73cf059510f1a6abbe11d8e1a8e70846eb73c69e99ccb8419c64c8470e6fa98113b1adcf792ad3d2260bcd69bd8381a8277120fb58c98958955aff79d5c46bbf85a3c20ab4563c7f862ce7849f2f73884d8e950f4ca5d450a063bd847b62dcc1bf6f09f1c12477da6555dded4a04598615b904420bf099b4ddc0f958a5f083475a8f865a07dc1a60c9ca087bad3a24bdaa7b01ff79bec6e331379310217df2d4df8 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 37500 781 0x83205c00f3957b338065933eab862975c5750ccf955bf1550464742f20e2753164c21a10d9141a1a89f9f61d377db38a0b7b79e7d716e2f0617171df16ff8ddcaa271369734b0cd23cab36b6156e41a9915b9a864388bf6edbeba24bf40eac51459a103f668f92da7fb96f8873fe66090a46b8e4490e97cc13ff0654bac972fc707bf374a8d58ea6a7ac7cf800ff99c68cc241059e2fd90efebe24c52f0bbe9f1bc48cb98b389d393d99bfbc03db78ac5d7e5868e18e58ee4cee904bd1b15432bea422315fa6dc065f1a89750a0405883585e3f6d6e96b5f6286e38f1418fa3d8326e94d1763e8e62224b1091a2ffbfff49d7bdc7b5a3b4dbd92af366ea1e1ddde6358381b537aceecfb7cb04c55335ea09f43bd0c4e9bbe2fe1e011d8a2b56abf542e52d486a10997098f4de6aec80b0291b5fcec84d94e74bfc3eedfe087d0b279357c9ddd97d3d11ad20b26c2f2eb7a64d3d0244c4d9305394208f900b096a4db4b756d629fb910014de9963b47d60c30b3ccce4ecb277975af72e953db0c0bcfd04ff43495178dcc9d41767364a44b99ec0ce26ce5f1f9738db5c57f634d49e648824bfb52ad2f0ace7aacd0c1804a95ed36ffcb18110e2823203e408cbd9a3e07bb235aae2a94cfa3a1a3bd31dc8dc1057fbbe54ef991b73836b48b5b097223113 (by decide +kernel))
         (checked 38281 781 0x26cd86d76ffc96c2fb16227fc1fd6223e0b7332ab78f996124e47fe181b26c0c7e364e48b6d0a57612ef5389e08ff2fc79703ec0911afc329465334802141bfe66249910c4358636ddb2d23bd2a86922df1c05ab54be5cc270b235099ae97cb2c20925f175fa4b39d5e7f31ea60207de250773a9d9d6cf18cb7bc3ded5eac72024788ced4f020d3c70a6bef745a1fad440e3418b826ea9cadccc2339b09e15395ccff4913c5a2a343911dacd91142a5dff5fd07bfe9beddce5d89ea0f06f7ad5cae990e0d534489ac92c5245769fa6bf439cf2dd5c9890412ce42db2c4277e7a95e981ac220b10e1366ab1f2d96ec55ae1a9e914059dcfc97159cd0ad3e1e1709fc4ba199246fffef02a4e7644b54dd93c8d13fc98cc81d63ed6d8d23bab3bf8933d4bd5d103cd0bbdd94c02c8065860315a630851b22e3aa8ab12fd864567ddf3a67ba060bb6cd383a8179ce0708cea8f0abbf06508f6fa86175f4a376af6dc455b1bc68d4e3325a3d1c115d60d6962a75523848b5621f50e0dad606555caff4d6fd59178bfa5ffbdbc0256aeccee2a58256505c53b8018b3b976f9e982344db513d2abd0dfff530020e1e1e2b9285ecfd21c484f643972323f6a80a4de816b0d6d4c1bc638d1d76b9152f07e7a1f035fdc7d47fe1cbfc7598a1e7f750 (by decide +kernel)))
        (merge
         (checked 39062 781 0x2722baef2f79d5ee1865ae5bd59852bb4d872678d01b45eb01b7bc47dd7d18fcfaf1f7a5422ae999f21479b967bf7814e06678a55ef5a0922dab7b75a564ba022657f2d187629aaa0010b39cebc18b726092f94446cc3b07252b9ba5fe6186e2fd76f834c9133e75f3286b5d83cc4093607a5564df09228602ff0bfcb1396430fcdc708c1599b4fb0fdf5ec20c5f3fa66187393a5bf2505cef08ef5dd38fb7e5ebe37e3583ca178bb0e8669c2f39a4113a401026abbd00d8e686a9bed0f88abc21c7ceddf7d00337e3427c3f510927565d382bdf67143ecad6669a87b425ce4192f547bff86013ba06143db76c2ec99a90b318df97e21140e14c7e498fb3864fdd32c6540b5ef818d2629f91b90f41eb6af7050b9f475b564cd42d51e9081c01622f42a0fad303af6ed20531bb18f74e5e1c5e272245721a13e3da304412ba6b56abda1b039ae5be425318a73f297f4d2d4dc90b2543a7f7df3b6fd37de065becd4fb9b6376977092ac721f3dfe97bc93f61d6ce20b02d13834f59af914fa90919dfa61f02fcd73bd2317295243cf432fbfee8940af4c6850fb0e021fd41f84cbe3873ec7f20878b01e5d7ed45bb7ffff745b4aa2dde6df13c89fbd15d10cc4d4cc1b9044ed7b2632b630e1f1a6a163e8518f6617e4e58e27ad3cefd89edb050f8ff8184804df (by decide +kernel))
         (checked 39843 782 0x5bcc6a6329c989b2619b6df816228a6f50224848047cf5d7dd8a5657b6c4d1a687937e93efbdefd517605714de8170138f914434dc78f553e56e2eb8b5bef3908252c0d57c7132b0d1ad786c7879efa0573579002adffa079c0df5dcdf065ef307d73f71d6f665fc087284ba7ab29898053994735342c4b0179938a14f8134e0319a6e50f5f334ef277883eb6744ce0f76844d7e08431437ae5555aba6a93ff8c28e6fdb6d1b0cdaa2b96c404618eb97fb65da3e48c9799afe1afbee1894b1fa2a3402a3f47c0e523fe668fbfe0b14646f807bcf20ea6167700c01b8597cafdf17be00e91cdf87f130190189b8043bb3bb591329434f9bb92cf1b58d5a9cb43313f3531102e2ef20b6c7ab91af0a3555b61e542e9ea4c672fd1d648688f07d73e6637d5efb1eb4ce1079fa023f70cd5a92645fbd5c0df32f9d5281b4fe0c30bb7ff997e47adce9f1f81b0953d2078de9705053c8402117edc2e8d8f31ecf2fa83156a50ab5d65eb99b7fa1463de25ef103acc51597c009d57c68bc05a89cc064cc3267d2807ad99c3a7e718d976fd5b50bde9b0f3c5c812fe0ee9dc525282160a577110805aec8c889efd88d4bd26ad31ed0efbbcb4e3034de7ce8274ccb01f9e8b400b488908b7ead5b9959cfb75017cfa0930bac4bf3e80ee8f4c6244c8f500b61a5f6ba7c66de28624d1ca3c8a5 (by decide +kernel))))
       (merge
        (merge
         (checked 40625 781 0x4cb4656f01241f1cedc11ec4148d60cb41855bf345cce0b185372e30398ccd636dd06386e0bcf406fe5b7c82800c852b637e3942fd943af6674581b45174e47118813bebd80c5d4b9a4d5b28db13edac871aab2eebc5f4b242b65e47d23d08029de7d5b2b7156f47b3d491181b377e5c381c92dff70fd5e021e5e76af6b265d55c4ca553154eed6fd40ba05b19096ab137de6d7741a95016a337a684a8a9f14669935ab9f754f177b8b23289e42c103552368f8ba7004f10d4e659c8123637e3e76df627dfc24937dddce6c349f0f6270ca322a1b46e7c308573d17590e63d26627ebdc832c54637681020affcfedccc228299b669912750fc91e0159ed3994b3b6dfa23937d29b1bf3bd80850742e8686cf0edff555b9c5d52d94dc54b7b832c2b9f7bb5503f187ebf5a2704ff21ff75bc44a7f2716bf260d7dad444c1c84867dd3c1c0b67b0993026062f98a1afadac2c9ed62028bfa233c2494bb6f804555aeafe44f8cfbb8399e0f87cc9588713cc46a421e4af83131c21baacd23d53754e274f8ef7c00207f3d29e56b3fe85afc3a019c97c62fae345ebc891e5cbce0358b24fa357dbe08e5f88ea4ccb47cdef727ca3502621f37e48504cb26645c61dbc94378fd73cdbd38b05b3814f833ef69d231ce676e8c2a7d9ec56f9a5f6cf123449 (by decide +kernel))
         (checked 41406 781 0x457541dda8b34f9a2fe4dd8deab92430c5f16ddcb1b4a8b4630e018a1a1fdc21eaab6e186274cda176d08cc571229f5bd54ade7212acc14ae346e496e17757bc2ecbad4c6c1f0fe221f1e34b09f48c6e784db7be457d33622bbf0bd7ee6dac8822735de554598883d79864f3906c184f87ac1c311109068973a8f6ad8840596e90fdd6aacb5473c559cbce6e49427e0fa613d009fd013846d5e94ce156ad61944fe6720f8ddbb21182d7e0c05b404ef17508c3e8edfddbb98a03d795a60b82b09b6f74125bd19ce1f9169ae548c562049998d923f482fc7540a9f5cb69d91ae0b5f302872d61bee75711937b0ae8e6dca2bbae25ad7706c4f34e93070713569c0bad12263967d19a5d2914054451e6123c454daf6e7f037f68007033bfeca4e89349d3ab16cbae9737d48e7c159c2caf8e50a2acfd97854e8e6d426ce139904f42ac366764668bf680068a899292272cbab6beccb15abf07e7763558cbacb7a8dfa71507a304e1a78e0d392b9bfd2578a56c75238c69f7cbd7155949d01a9b7d35259f414b7ab6e4544c1eae36994d6637a52b64f5cfa61caeb1cfe5a3205135e4dbb7e42e45e4d772329685d39cf59f5eb9a8d3915839865c0d6e0afeb8e2f052c372bd5ab6867674da3f4bd9e827951a2c6701ed9c15df219efee14f4bbfa44cffab520a601cdccd643de (by decide +kernel)))
        (merge
         (checked 42187 781 0x3b8dea5bbc83c061c28d73833321f0845919872e077165e542f2ae804804cf5f19011f289a784c0789750d3d3ed897de9cda7d0ad0a922a8c4ae76ec7cd4a9fdfd8f1ea77a4fb7f3ec7b4e6b5b0968f854723ae9cf8cb63df219c80ae7e70748829d16930724680cf3cd56736f00f0948ea9aa4504e604f46b05d099d1ea317786ebe4b6d239946fc1fdfced2f08585d8abef9c2831edfaaf79ed54d03ddca4b920c1d9b5bfa109d744a6bddf67f25b968b1c4787a713320010d081da165487fc1b06db306ce1bfc93e64b144884f3757d04b598bbbff40772dd979f5eb1ee0aef57196df6c3d24731e0a298eecb5c07bcba2aaac9da14496d9d48cf5d7f7a35b05d24687872928db992479febb83b1dd566349df1f4f4b30935a26ab2c973f5d6864df5f772308bf1db5961debc6c0752e08e5420bbada6b0a95d5d2e009575824cf86722b78be52986dd38fa3bc76ba36c1c6586055b5a9e6e6690b07acc95853510e7f2398d7da6c12d393adb2d250ac6ade5032fbaf42ffda78902dd31f0de7fd431623e2051a1482b1f00833a2eb74d14dde8f0f8b38ea714a10b38153e74f40753fad8d6d59a1d826beb7586a173c15e25e7ef9d3de086a588732452ccaf773257ef5e001b30d9aab1166ec3ded220163746b78cf13eb09a5e928916819c3d27f3932273494765f755e641b520 (by decide +kernel))
         (checked 42968 782 0x2abeec0f46ffa3cbe89f03e5f33442421bbd52dea57d13998f44c0018e22b478ca4e49736e5a224b24bb8b82232694b3c891453c630a7702c0c5b5fb47077371686c36bf15d494babef40bc20bd4d1f3c81a3140f32da00712b045a05b5c93b0d98e58286dae31f115ad79c2cf20ef253c8777bce95f185960f8d573719e326f030ce56f5363f78ef5c64036ccd039e09ef468b330189678496429281b25f968f274258e077d508f8d1d3fdba1275b9bc78df0e2784b0bb644c2928aae9098fa5777b433bd9526220965e6ff2144d685eddf0303e8a3fd4650cdb981ddc6c1b556201338bc745ef7e7b9918ce37644488055d46f84c4bc7a1af23bd0316e834009703aeb33dca41936e1bec8118bc2c513a035db10a3061e8bf144d9e2f44ff7e094770fabd1835ab238f0062dab4c49ffa065173dc330d10c334b4bafcf4df620f972ccb45ad4b326296223817bf0a86f68949a126d2c6953624099c142b132fc6c9c5064bd595f6c78d05637427242c4167b2ebad8a4cd229643a7bb7a58150c5197faf8925b207d167a1966b676ecb8e53eb29987d77e0db39c20e9066a14640a62fc622011d8a8f958724a501e5e4a2c5271aef7c5c4daf6b358418ddc87efc3e670ee5a790a4b487ece647a519706d27d58f14fe8d65fb882f93988bb2d856ed2c0347ad2aac3bbd06352b9f49d0c4208b5fbbe (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 43750 781 0x73d3e2173e1f92f20b0aff2a72a489092ecf06f5a7e53a899aeea64a9a14e89c6f3de6bee48f95d71c33badb14b80e8d9ea44491fef5f31d3a039da992b813c9e80691a74de5a96b896e51439a7b9121e0cea554f43ab2147754743023fd0539e6161d549be151dc3a9c019c12e668cab26d08784b36fe97a1d8318544cda4150e72eb8119ed94957ede43f6bd35368c6d815e237bb0ae56f133a360ac31f2c700b84b0f2703cc83d05bb87b219e846eccef2f98c29089e1d093e38aebb3e211efa8b3249b37e8898c9ce05a55e85fd8388e0511c20f9585fe22854ac2c712bef4716f183e6ac8897cc3d714139cdc999e59f28ab465c743675a0d112be31614a39886b93433edb084d1128964530f7ef1b0ef7ac5a00dbbba2121664d6dc8c27e4711246dc462288f173f16ba4df65906774e152941f56ad971820627727968343c68c650ac1a01e05e52a35221ab3cf01dea93f08e8892392c794803c2b77adc5192b388f35d44de9c7fdabf9d89d42047695cdf2e81a84464ac8604fd475d44cdda782080786ff3528d1d55c93f990601a72f26d7a3eed321444aa58588a89d9043fc9225b88980ee6063a71162a9076d7e8536ac060deacdc7485aca80eb8744c888f38304e636275efca7544889d76fe184076c3b259043748e8fed6ff2bb4c4015f5c3da53a6c31be95340ebce9cf6841d6 (by decide +kernel))
         (checked 44531 781 0x5457ac60b71ab6f0b56c326a6cb18265e796771b8efb4c4d92e24d4954ea7c0ca60a1f706f5d0b38db440d176792d47c7b85a12469cb3b22af18b7c2cf0313c1bedff4f2aa7013ccda7baba818ebb330aae16f8889cb2d0e1c5175738a06c958f4a3cf947d3195cd8c07acd378e83e085dc7714dd47e5c132c00fcfa852c2256f699a38af583858d886da283e45618f4b0881696a197968bffcf6d5c3166104d18c358fa6482c7502e1b0f74ef8064578d86aed797eb4d2cfaa274cdd6b6bcbf168841968f40b0f81927f7f4085585b04fbf5cfa4fd7e2aa7df9c969d005fbbf1815320b2c5c7a8189dcf3fff77670e8b692a252b3b51825abd51f1866d7af848a0937eb6f6829f5731f7557e2c3f8f05ca6830fe9bd9819735592a046f68e3a87ff7f25249a7812fa48d9664f2be50b52591a3fa6667beaabe9b0ea8bc2cbc3b607aade0a4c29f3ba8ed171c70daaa4f7c5c8dcd5270ace521a62417a8cd0dcc5b050980e464991075306cae781b930a731bb5aa44f90f997b3e56c945852e9a13c38a000fee27e60d98e3895cf16670dbf67013e8ee136c6752cfe58bb762d56172fd4c810b279e443a277d192ea9710b0c218b0ec237fd28b00e8c5beed27ecdfd485df7faedb589306cc54ca10a7f54b4d6bfc8add200ffad3fcfbd51f2cdd16ee2fbed (by decide +kernel)))
        (merge
         (checked 45312 781 0xe88b29c830db75dbb4bf80e41cd66fbcb720dd2643803bdadb135126dbd6483ead026249550614169e62d09a5df2149561375bc730fee4bb681643e25be0ebdd1249f75d517eea7aada905110fb64c145752b07eadcbf151f48c8b1a0310bf212628c2b3c605827d736296a4dc3e04212e37c8ab209a52f5bfb0092d44cb8a312dca2987812799e48c388b17eccc41f6a380cea2c46adb6b2480d3f8bb0fd0483a45ffa9511285d1423ae732502153800857e4a220b0458955cb42ec6228fa2eb791afa5ce8e05e26834db0d565a4099bb364d48e0340fd6036fe9fed47e5fc6d6b35b31bbba48a44b8d45173bf5eda83a31d30e49dfbc11c83bcdb0f91e79778545685fcaf59bdd1dfaa83c3ff41d20c397a36e99203196d7358053bc8926516c4e8ef569182e1fcc086a520aff1a69cb8f90584cc2bddaff493d271bd0fd9af830f9731d983e3b2a7fe9d5ae688da987c5718dc4cfa64e043844da11c54655743bf1ef03ab7716e1136eb24076a14d9a378f33f7d6ec6befedd3b1820ef14ee7b28b65e6e59d7ed78b9c3968078748f74d1ec3d0ccf3c5df0c03f764fe0b8cadbdb11853f6b847cdcf0cde3206dad5f6c4e83941e088bab7e8ab7e7734d925af3c6b49b7a3f2d8e44b0bcff7eee7be3066144f982b0cb329c72e46c5b1 (by decide +kernel))
         (checked 46093 782 0x685c5fa84654d4bc48a2fffb93882bbb180a4788ecd20dbdf6cb29e85a1a177920b527fa2f3940f9fe74d60b45c4e8f6f229e24602aecae071391037584348b7d135f1b539715911b1bd4f9d5069a5948bdbe027afbee6332bb87c22073bc905b85ca68a18a73ea0f2fd9a2c3935d6e5eee3c0c6ec02de42bc5ac18c092b931190d39fc31c17f6041eaefe79db8559fca6b22ad46da5a692e4594db44b2320a8b0d16787fbcdf9fdd31d1bdc018a0b280a09d2fa509a549ebb2b990f6b3366e233c45730e2e6b4afc2f7ada0cb05b2216b40ebfd80f960c0f995a353dd19dd286110ed00159face39a15716aed8e4501c82a9ceacd25b7ce81babcd4afcf588681532fc91200270aabcdc2a45b5cc80265a0ceb1f4a0c365e99006971838263d58a6c26719e2ca295d3c0a52e65c26ec0468f5138a7ca62c397758213d313a5fae00fc9a218b81b241d12d851023106c7517212c82c0911cb2d8f15d9d9c4581760fd1a9335b42a0d2a52f138b953c7f0b38a1bed3bca17309d9bf972c7c831a268e238eb5aeb07f446a6f1fc9dbc23aee755ce24cfa4d459398bd8b6bad478701d6d2f8c6a93385c745b758e81a384f263ac50290ff073896206459071b838081872b43cdf8387df0d5e689d139590bf14bc923dc4cd6bbeffc3650465d6539a965a9b3adf2bb2ead4579ffbdba776c4125c1ccc1ac129be80b0c9d20213c (by decide +kernel))))
       (merge
        (merge
         (checked 46875 781 0x22f96fdebbb02d0b0d1a86a29d1dbf803dc87a38bc2d7c6a984b756d12c9df0d25aa863c11332e3c1aa80806b7be7afbf8ec3249ca6ada52bec93b5befe5f816e581cb097e0a41da476dc313f5e953df4d821aac90e1399899b1843038db345e87b4962321c84dda296bf68b199c15269fc65ed4c0be9cd494712af9681ce91735e5ba9610263dd63b13cfaf42d14a703fdff252cb20470dc40eb9a5022eabdce83a0885470b8b9fb550fe983ba6da55fa7d84bcd51768e50b522d4f20d0d95de618f03c91efa5f8d1bbf3c248938f70166f34319727ec62cf194070e0182d1f2608b1d816f7cab77c1eb331da16ab45ac1d85181bbdd4fca13f9dd893b06115fce86a73512711f7a1e771aa88cb0303b1cde8e7f5c74fc0086bb91d3655376849ae90ce3e119ebb3f67b06be453ed03f7aa2abb2f576aace02f039fa42d1fa91764580a9919c3570bc3337c2ce232d041ad07b3437b8ae83927e2792feea4699be7a3f51ebe6ad2a44ae95c80d44124075f634e92fcbf58583803490a25a9df87e7a92e158def1e217092b2853b6ef3ecc620d5ed08c55cbd5f7eec001689117e581e5afedc2a361953ae12c7251f2fde8a5bef7d85bb246d5b979f9491f43f080f53a2f935945aa2ee02ccc2768a3b9666bd6d2aca9713adb5f28bd9ffba6796e929affe3014fa04b292280180c1c90fb79001d8963 (by decide +kernel))
         (checked 47656 781 0x3ffc76c6f80e4679e9f367e8f9477f4c149cd5677235a4cb183df8abfa183bf1549081db688576cb909fadbe01b59c207fc5e8eeafcdfbe2a65177d12e93418bef5b604ce29fa139e878f25a409ebf38df77e352a3e6d14edbf697f4277ff743b5796afd932b0141de73cfd38410d250e15f07d9c482a94b703e3ba28c611bedfd4f5310b134d6d9a435e81d290e7a78fa5fa19dacee669e2107d96ebda76b82d2f077b63d3662fd168f14206cf8feaa6d1ce3e9a5de097505792a91fbc31fef5c5d734c081e6160495afa35fd4199192dcd483c6126f3fe5b205cd92d8e7ed374f7b810ea2b7c2278aac5000b7000fa2629d4acbf4fdfdbe76139f12a560222de055714a63efb2ebd823fc91deb80a9798674460b0532622e7012df31ced51d6bf47ae4a8aa9892770603431a98ae095f091cd20aab49154a71361e855abde419634f6c474ea77fbebb7848243f8cece05bbc624f4e4aebc1ae325de64618836c6e708338330760784dbb10586e8f45346181e1660595416839e81c97bda9857e52ab62d3470da26944b1345a96f7ab6a5835edac331fc73e9237bfa8a4429b43412a628c042a9dc3629568e8cc60ad8c4b20cd0f2b51c79cf1e7b732ea9dbc5dbe7b615caf5e8aab0a2f28a9fd89750019b27404237a9a82857b07f66cb7c90ac612e466b73578e1f6da8fed3c7d18f0c31ea34947ace6bd7db6119 (by decide +kernel)))
        (merge
         (checked 48437 781 0x584aac25018a9cf3861636eab2b2c0be28def82c09af5ab04d08bc1de0de3ca7debab72a21b2c46eb0b57a51e9d582ddabedd2f0baabf78b9dfd9655c80b1a3c29d60938f0f45ec5b8df43709855a5172f3a1fb7fdcd661dbc9dce82a7394c55fd4f941514598abd62969cf56c89ef065299a4d498a1d66fe390e5e59cf80e7e71d91fa5906d8d5fdb74c6e9630d2fc80e0d6188bfc422cbb9c23eeecd07985c22df3f085428dbc5bfb496675c1b57b27ba4aace461d7290da406a98af2bb920903ae0bb04a5230ba03ab6c73e36d97a37c428b579d6c15a9ff1ed114161baf08e131fb7b83dc270f11a6ecfc20c4bcd6b42b00d79e91ab1fbcfa42d2d77a00863b3b2f8e7f1b8e264400a4784645e8de7025cd12cf70c78908339d0c3a092dc986d722e8b83c0e4ca6d7a7b89a4a7e3300e55acb2fe9e800e4fb832799a970559ffceb764e84b9d2925aa272bed05297298793a6e31337f27b8f08ac05c07ba7b9aef186310babd6ef5fcf67a09ddfaffd2df401a866383430a40af240d3939e9aabfa547d7d2eeb82a6ffba3526a27e0a071a5c2325111dfaf75c51a70076dea6ca18b16544bb8fa6ee0bb20138c00201978397f0744168a56ac244979e9518f2948b667ce9e768439cf6054da591fe590b0005ba8c2284161fef3e14ac1170c584087ee27a672ffffc7f9fc8f6933d72e6e677 (by decide +kernel))
         (checked 49218 782 0x2a29bdeb40e0473857f9cb7ba15e8dab405b62dc011764a5424645faf5e5f5f6bb535f6bbdae418da2ff92e12d62edd559a1e318b3a1ce2c36a9678a39f498114259eee16d9fb9706e4a38cd75aa2922fbfe9f6362266cc3f9165f8ed420bb3d565d173faea89b34c0c99579c149200a0017a3c77a00fdc2d64c3e88e8c1b226edd09cef9f800aef6f7d68264a494a58294f6240dd81068783d8fe4cda5acaaee9c973ab6c6c881b0aea2d570db1f05a860ac40a303df2674a4d8a48ba017a0efd5082075d25943663d6fcc50ee91707cd9146a1a3e7cd81562c37aaefaecc95749b47a9eb2e7a484c219b0ba56b6d269ceb09ff37dfe508bf1c4c875a482733793ba5346d46da4897daea2f1c1fe2f38f13bf403c4d9e9c78d9421dff6a5ae826a519f58f0f3145b260172ff3a3ec5fd01ef91f53b0ae172e312a4a5a1d9e6c950bc430f297fa7b387b9313c32a6bb1850530ee899ed05d123d99bb4e8100f4a684aa0fe0535fd423b0c5af019f933a0de68168ba8b245aa852f086dae44d8d80eef831423f2ed2898250c771e4f30306740670cb5b8596e5e7cf0d63b2659b54d9124e2dd7955f42450b2193277ef335371dddd36113c925428adbf94a399dc5fd5cfa7aed3c06a18f06ddf9cb54b2cddd080cc84109a1c0530fc0af2dd8570a9d91c2797f1b (by decide +kernel))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 50000 781 0x16a32092fc876cbdf0b4377b3089fd23a551a46257f4f37d38acc6cc4f091d5d376dea1e5365909d6026a409cdc70d73fb188d78b797f78b68bd3e0cc1e2ea057a0f29f0edd344d53341cbc81bc1c09be52d1787853cf3867f36eb0d04172142a8798ae3ef9855fef36a589d9cc18a5108fc31d32b58b6592c57e16fcc503fdf48ef2a0df2e02d9bbc29265897a2c60a93b6a9de2a8364294e0b47b811bac23241c5857cb9cce1e1016c477a97ce24d32222433a5d5e2916fdfd1adf1ee2435b1f296edec7ce520e0cadb741ea10f809c4ec5d827222704756f6cc8bbff62e241efd8aadf0744deb3bb52067944c684f206b8d990f0a86eb1a966ad50e050871e136a1a909275f7c0145b3d07019d6fa1640213dbed8ff140dc06b1af7cc7332893fcba5f810086b7a4c54bea6ff2e1be5be98d9a09a766f683532082035219f40aa98850d0c4d45d2fb0db62548c2bd79928fab130292628b0b9e76aa51766edc6c6f5acc67854d9949b23e685a55b0ea1d2a3d7927cc93b92c4747464dfcba6f9f1b5d5a553c53dca3b719a981ea9e803c56f5acf6a8717aea89ba21e9c6d9832d3187af6767efe5e59ca9fa22799c38f8315ad460b37b3c8a8b4f9dc9d6f62e6bf653b2924b471ae546fcc294c066ea49455a5e3cf07b6b19f5d01af384bfbefea9ea5f45d3bbd7990705887b4fc56db0c9f82e4cf70c038d1f (by decide +kernel))
         (checked 50781 781 0x3b005262dbeee18b4d6925a377abb490f6fff891f7beb4940b5685b016233e0fac47815479e5852fb33ec2a62f250575b338f7abe11d6c8e5c1d530062572bdd160fedc88e6b779eedd4e28d16c3e9082fba67977431a11d74e35545ab533d395eba2613b3f2f3974f42e077c014a809032f0aad3436d5c45f7c5ec4bf4c8dc5a454e379da2935e3af52d20d1a8ae1ebd9a1a4fc8b1583cddb4e5ed845823879bbf2f5fbc6990d4a8031520aec3332e69be3b501f5639014a72af7bfebaabbeb34b610fbd7eff7e37d61c4d0113871ee8a0bdb47d655ae451adc2c6d6bb12eda9a49f5ef4bb60ae3c573bbe344bd73f85a1fc5107f9feec24fd2f81250c63685deda9187342974823908173ee9d6c89753bb3d6c5e24de4c41b932b34cbf14c6004f1395ad6bc51597736b0e37746ecf2ced2847e856d0c1c80aab1a1e5af9a8e95d20f400eff8ba1df77caabf73881d43906803f092fceaa76476288cf2e2a459babb83c271a99b71f64fd0701a1c89c71d44dac9a82259b8f280ed32f29e924ac95d5758719be87b1e6f2ed33ac98fba39efe48c4d3137f9bc262a85ea011c44ac38f76d568dffa44bea0b59525a66728032a7ecb8e1c676a57515d780256162f66e7dbabcfac275e63ff9c26423cba6e4ca2d3487e8ce902470ca68aa575918134951b354a016c326f6379eb8fb1d54f8cb9db4604938d4a8dbdf7ea7465af33cf5a7b3949 (by decide +kernel)))
        (merge
         (checked 51562 781 0x48be0accec37df123f16bbaf25afc4f2d744a9c4cb36bc545437c80550a7e24bb8478847b3dd58bd09345fe188cc5ab0f9d60f4206de93757552016d3df9d07c8a1c6ca3f58cfe6548481ee7874fb77a39d6d76c68ff735622e607f7ff2706eb507e7c0f7cf15ba87357770d0ddaf61c6824d37a9342e1926d59b07bacdddb9790a79e77d3322fa4473e09a1f958686934de22c553b48e7ccaf9f3542914580fbb7abde7eaad528950f7f2082d7b34fd5e3e74f12b073a1364b71b8d41b6c4c8e71a2fd99852171d71dab801cc7b4e656689cfffd23070a88b9951c823cd5ab48eeb8a76c26762332e91f2a01c28afd8c97cf9ea6e00192dac27f3f57f34a5b454249de01618038ba0215ce770ab0907577ca40ac441394adbc71af692ec70084868e554f7c51c9d75647010898005a4c6fcf228a84f7a0c0e7c170d62aa83ad0fe45e5b34743074586020dca5642d5c89e2e3ba6655c51e03b863542c18dbdb8d02bbbfe9c5799a107c5d685554e395e31c3d07cdc9e287ad3a063db1a2714b601154cadd1b2189e93b6f7c0312ffc59a00a70e2ac5ee03f86235f39f1d6ae0ead0e9be2483744195e50a8604f7f6c4853674b328c8fa51ed76c4ca20a12baf5f0d1fc8f1a90d67c8516f61bee2bc57131eb7949a753d3e669a9a1a7aecf50d8658ad3b64721e7d1325ee135b05fdafa5e3ae3 (by decide +kernel))
         (checked 52343 782 0x15a732278d61ae54c4dfc81d65636d4bc2c5415f6df08a5f3de25501dcf8d8b244a45588e1b940b9c710337338a2a75b6d1a73766726caff6df4d75ca33ec3ce045167be5668255878f2b2c7ac27a5b3da0fa6783a40a0b3a2cd15e4630440cda3c3b732f0e83b39db0a9bcf3dacce4f5ea60cbd7096a72dff3e5effc0e2e8f51029bf1c6fe56fdee466449958a20ef1483478030f6e8275cd0ee38bf9416d6b3f3a720ae553193e3ba141515ca478d5ccd3723c692f0ae2bf28436499ec25da93c7bdcfe6c242f65a9e4a02bfdcef53ea6a819c4128e1744f18bbc206bb1ad5518279352016a4598b24a6079e48a1580f39f739d65a6e5d1833189559d5dd9b5706204fb68484087de4990bb29066d21fc34c50351cec49f82942d20758e243d46699d5bd65e02cd988c445e5ca5e8f5c4bbd8d41b658d3aefac784a95206bcc107958e3d40b4c4cf0c1c043932513fab62434a66ccf482f44b57b8f940ea8dc794dd191c4a0a2b926e7931d8920260c2df9ca808c779779cbf0d7242285545dbd7719443be4e4b2f69372c406484c19b11c73557121c3ed7dfa03c458d7c418fcf02ead5b91d7506b57909053608ec99f6dec173baa92b3f6cf1bb8bfa07020ea198e9840ef08bde385066067f3fca90ce7c682f925edef89439cf4f6f8b8c77a203fdef8a8ce1b805123044a92c828e3c44416225033d58d31 (by decide +kernel))))
       (merge
        (merge
         (checked 53125 781 0x2361fccbe75a7870d03b414a41610b334b23611b9774f049afc1a35bdd050cc9c13ba1f15de965b33a943d191f31d8f2f5335eff54cce637c883bebea27f453e8c72402d0bc3ab8a21a228e7a4056bfff1e38377882dc835fcc725b996468707979a7956845f5eeeaa427235ff857b8e83f3ff49409afb8f60a62978fa6bb123bbd7095d63fa56aff93756fb1b4d3033ad16549abe0610a9f2d6be24a10c09c6de49b6a732e9d9d6aa7703160ea142d503d39b41d9483a5c7a53e4a22dcfeb113ff8efed4b7ac2e50c0c3ff1a06fb8d68e1590133e337246ab74d3166ee7a286fcb8e0da143fea3bfd7673c770d06d9b3d1e40c08f0610e4a167bbfff90978025c9e7c34b58aa413d5109e183b08f1c6dee3263a8a5cb30f04e58dc967ab2772d6bedd7e63f22c190eeffc3825e60503f99521cf4072c7ed5f56920e4e8984c86500d27738dfa12630b3f2ea865199fb308f464e65144eed8fb797360fc0a7e3d991f90c83637df4101423541f681ef41d03d570dad9b835407d3b6906f9ca2d8f7c98fa92f661078114125f51c96e31c7e23e325a28f798768883678cbc9c9ec19c96d0990a371df91ef27d8a6f1b7084782e90034ac0b52b2e5e9533be27f553e36d44abf34eb7d899bfd41d8d991a47873a2cba6876e3d5a2b695e762c1dedaa48e879cb51c66028aa79449fa4d76b81d84d359997ff57788521d0e6e33462932 (by decide +kernel))
         (checked 53906 781 0x10ec2a9a77b1624b6fbe3ebc47cbd41d657c6a5d71b72dd63ecd1a7de46bc7c15fca17834260a570a182f1e61914a276e40176190e11c0dce2a268f6a28ff71e3f9bf2f2bc6ea2484878aacbbbe017147f86918e7da7d420a1e280d3fdcf7dabbdf4f5c157b25ef97f7a12506648f25ec58c56d650f83b2d1eece3fe59f09b5829817fb53877851c6028b3f4e2533b6e4be85f517aa7a79413b91c3c41ff2a2d77df9e7685b2aba1fbe5fabd8fcd60df14d88a49a3e8f597dc02154e7785dd9ee0f09831bba3bd8bf9c6c1b1a0e10228d9437e0a6afbeb154af860b85379e60714021e4b3efad5d34100ac3726183de1ee7151d71506a3ef20561d9939d6fea9a7057e6eab7c5809328a8f24f936d5e8178bced2bc87e447d7bcfcb207031926b460789eb1209e7b3b866f9d90a3c3305b0ef1e99848b8b0997572b150460230bcfbb1edfd35cff74761625f562be81425341b5ef66bfe4f083cfea546bc2d1a1791f6d75ca487b26a9071c997eb07982b3dcb85f61d14585c09eadad3bb5704bf969a972d1d427768d3f08d541b152da84876076fd6c66fcb0c4e5b09e0fa5daac224acbeeb9872bf3f9b5be4603ff3a5caa98426e978126891c5bf0718c1aa29c29d2586de22e0437e5fa8648897821fd1e827fe2b5f8ffc354b5a307c9de17be7e15ea97a2f054c45380dfd40a40f32641173b2ce322f695 (by decide +kernel)))
        (merge
         (checked 54687 781 0x22ce7979be6ba02eec146e23acbbc524eaeba71c0e5af11f3e3e6139cd5ca70399f87d796a27892c2c6ad4ad0affe57a93d19dd69dd3096cf8d291e23e7381e7030306e7733666c79126cc44605ebadaa253fc91ecd52d709885172b48dbe92d2b8bbb29aee0b0489fe43639e18585844cf7233416ae25e0c0e6e85d2af91fb5c51ea4dc83ab03a0c6f284d9d53d6fb917cb53ca71d3d16fb30d401f0821b7ebf0ae8aa746507cbf82c1e97165f163d408a5f4911119a35a2b779544ecb69c6974d2fb803393a084e0e6b0b036874580b23bfa96ef4fde17e5e62851e2c7fc88441730d973e7a26e402ea2a4150dc354bfbf6ca86f6f7adbdd58b29ead608137cb97e34d53e138036b2023c046bfc5931656a9f72eee16fb0281453c7b61efca28ef59dbc24966eac3586af506b633876669dab0fc28a2ddd8688662cfb0c62f1bdef1a4fd687bba15eaff6cae9467f9296d34d186dfcf785e988b727391834c43cb7f25f190c2636935038799e7fb634db9b55c6c4de6f90fb6744fcb57767a2f0d680ad16994f190ce378f6b7e98f96aa09fd899f8a40fa06f8faa5832465f5889515ecd36a52651d419231ab7a847c1a894efe9390a9dfd61cca0859c21f5466a10f0b9ec7a4550f3f1d2a9cc29f2cbcb6a86ea1b0e5130a548c6ca10684b72345f0cf4208eff4a42dd9d96d8cd34fa13edf2717b21b0a32ca0f90c8d2371d505a (by decide +kernel))
         (checked 55468 782 0x6d2f3a4448ab57a7fb705319adfec6ee73f5d69206c1a6fa31addcdf96b8f6d1a187d313358fe0d1a7bcc5a6eceabb3c6f30102d7311ea1ebb0f745fa85bedc28380e628a0904b56ee5fc78fed761b0f712db3b9bf627568b44c2e0c24ad20dee5885acfc16cb76d0263ae1789ef5b32380f491ffdc14a7d6514983c84af57fe5bf4e065c6c53ba86af3e0eae87aa4b680b6cd5ad14b1f958fc999901fb13841792e559bf26f03e03cf6262d2d4cbb99118901dbd9627cdac4a6fa56e40bab67f32021de6868ab2fb9d6c23a2892917ded4608c07f7f860e0f8f87b53f1ec54991ea8dfba2a45824544ff6978660ffecf07a6bd770761a1fa7830883f743a497c1d056b24e8d27a09a4f431619d9b2f45008b44fb9f9e169fbc25f3e4250a4a26a356971923ccaed61cdf9a9189a915506aeb65d239a590f0d6a6912c3cb3d2e0e09c0776274068d53f8947d95f800f000a942292419ebe7ee124c8dfa524b6b23ba44ef688ff85a86d3ceec0caba04163a23732e20676f00602f65c70f5d7d87b4783b4b04dc19204adbf79a8153ab9c9cc72bf8870bcfca9e6ff9f491fc733c05dadfe80cf6620e0c05ffeba9e326f0b464b0af4dd8086ea97f485e86839bb5fa125fe610addd3344610af5f6b1ad3dbe9625b78895843685dc15b5b464d530f1f30f10b83f159738b0668283701a686e0b6b5c1d23f433a1823 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 56250 781 0x4be2562df32db446d40c3fff432dce7f198ab0cc484fd376cff3cc692d257e9020e5ac4277c2a46d9d1f38862fe431af85576f11f2688571b670675778acde9a74ede8554983ce246727b8bdc0d36a170cbab99d72b5963adb0a7fbf018ee7d7187611a939848634f5f831bfe73989d6637d32f2cd82596ee0e68900ee872d3cd6b9bb4b8aed88c94a420a9dd5bbf5998656632443457607c2250616e8918c92828526a2b2fef6a4647df05e951f8a290f2316a722a8c41a169f2410df5048469ce7f53dd410285dfd65fd7cde778a08c9664751f7222a8db585989bdc9d220bfa7d25f3ec864602557c8686bb4d3d60650c20d64e43f6164be35387e69805fe0d8919cf4574f2833c35194561c518b66093ce3c71be6edc7da16b64e3d37560df1e156d9c0eb441b54fc3a4529717a4a9f87e46aa07e5ee1f1ae1adeaf5934c8006937d8c0f57121e9606a9ce4c290a55b1647973b23cc848012e6b79b1be5cc7688d8b8a4134bdf1c5a08fe7fc51538ada9f3b80b1ad226bf3d38bd4895be68f1d833ed1de5610d1298978a80f7fa16dfc3903f938e7e9397cb61e8360e4b180950b6b55c50a47efc6f45506b3a17bf71acc3316481fc47007426fdae879ce6f2e4245270e2aecaeb098e2fb4f9d53fddd1d36f77084d7e146dea327bdf3b2d94a1b4205d06186acc92622e236eae21665583293eb68f8abfd9e815f84be4be2bdc4cbada2240e4e3462d99c7d (by decide +kernel))
         (checked 57031 781 0x212b45c29a45347ef7cd2fe3eb27cf81bca5ff641747e014276905174d344eca9f1e6d393173dd7d70f05ca2e91cd494aa5bfc824b5f71b19c00548c99edb697b420be42aae071b25499eb18b3b85f485d418ec7d149936b79b2f055a690e6105fed3d4cab2757b837bcbf2e66e48efa29a7cde993984a167a0f7cf813805de92fd000823fef9ef8c8b8b81a8f17f9a118f7cca32ec2ac5175ecd69a5844fbeb47782eb4aa2aeb2541d8aa5ea061e1d1ac371a99d3c9b22967a090c6235fd45e2ad8d81cb1034c032e5f073cdcf14ce3e5ca9f2c3daa826724db0590629e727cdc185f398ebc8bfe1c1ca43ddbd6264d2102f8ebeb7d51ec5ee7f495c73d601607a236c88631fe9829cb703bc44ea51d87c338c5e840dd4cccda27c319395110dbde454ee91ea585ca56bf56c468ee6b133a81343541491f98eb57a354d8dc857792d4a2c0be975b52ea1d29b7c7f81c1089194e1e9be106eb08fe3775a87310cb61d86b8bea00222f2b9e5597bd58f43acbf12f989ee8b4e0299555837cd881f26f24228b221d161b07df586e0caaf91f42aa4f327716b0bca873e8eaf6d1d1e328b693b01ba557d15dac8155648b4fdd98149f4bfce05b85811ac901172556be2f53c9f1f9e11556d2b58a073bd917f79b9f32b398540b41aea6e8b4e0f48b5d95e163701c9bf95db0814ef64c6cc3bf6325010d6d3a93feba (by decide +kernel)))
        (merge
         (checked 57812 781 0x2e52b478948e4687df5f667b54e6f8830858cb69f608a1afec88d2d8f4ee12573dc3018af0d158c0d80c887b72e1aef62fa8839e90a3b39b459994d49b61b00579d56c31ca5aba1b89034b17e4a2f48f1c6d1710aa891312a873db07198550f4d87e9a3a9f5d678ea1988c4a1cfca5717ad8f03db9baf44fbb549f49084d37e7ca7d8971cedbc543fbbd63f342057d9f2d2d2c66290ac4e0d2336a5a7db02ca81cdb211aa5dfc2d818135eade4a512a497438e1b1c0c89c6988800586ad335ac36af88564eacaabe18d2226a6f9ea085e40965be1c875a9cd7ca621b160f9add530c8db7fd888e3dbffc8778f6326d1c620eb53106ec5b7fa555dfd4ffb9df88e25ae67d02c65e2525c72a389b224fd0b6fc9ff57403ba0dfa595e3634af18e703d7783679134eb24180db6ee9df91ce74a55dea067b81d1dc278bbe15a6e50c11e46a03ead97954e4c505f592b86308b1019aedd26a3d70b7063b616f8e2545f45fd1e1f70e4735b33aa2c810c85e1003c5d11d0c3c961f03691c7b80bb72769842518a36d20a182ff7a5aa2463f1624666d18133d6cb35faba3234e73fde3152e8bdec4f19290ef240484e93e890b86f9976ed8d066bc12c55b105b8a28fb3dd5d159c96312b315f3650709cd2c7302fd01a22193624a6951b5884c27682a73200887b46d577a89b032049b05a147f6f4deda9ce8133c62a17a378d (by decide +kernel))
         (checked 58593 782 0x18cb95a064012e273dbe6b41a50e9c9bbaf245f332384b831e6464aff3ec8822192e20565434823530eba7f4d69288bba878e9ab918c9a5b24866f9606d33c5723caa02cc54add2c63443147b06700a9cb08996cf9ffeb7fa6312e56a048edfd8c1904633ea424d77f11471d82565d11b902386de8294c9b8a3ef0b5b7f6247b16c1f600c0dbb7596bfe4e65a1c567c5b13797dda5c15da492016c962e42cad2a3d8dd21716ea5f581360364028da80970bab2eefd4ac87f206a131a3a878c0597c74c9597f2ddb7a5c1d311910146b250bbd10261982dab57d98bc78de0d5b46a3cc840ad14ba8cf8883cb800f9484c3ffcec06e84efbde1a5fd0fc5449ee4365831e63526cce5d1c0040540ded0c1b62b7f1dd703659921d5a6690f5126f850074878978ce1c6e69741fd2989cfcf3bde5a292d78f57b801e2567e6c16740470b72b8e5b3cee8ddbbfd5bc9038764e52891a6144b126293ea7cdd13c2e7e3cbc161aea1dd1a3ecd32b6b2e4b14bcaa56f58f18ae15f3cee69eead770e8d6bb924e5a37f950829621f844f4313384367b03c58350ce8c6daed349553884af1e091d00ef9cc56c3cc780dcd67785772c84b34db95669e7b3bb2ec80ed25c2a3a6ab678104cdb7cc6fd123d896784b3c5626853f66669b91de9e0443f1fdc7d6b58802068e62627fceacc437bcc5247e05ed75f78f50b173bda9ccf31bf5a1d902a70951616 (by decide +kernel))))
       (merge
        (merge
         (checked 59375 781 0xeffb9da4f12faabe71d90fbf9858a9e1cec8738521776fd54c66260de9aa38996257fdab16a077807f07040335fc9a6f4bacd79a8db5c8ae8148b3fd90ab7e260b5d86e716844286bf8967a9709fc500bcaef03e75c0a93f93d1d6b1f2196daaaf9363214dbb70778472cfd24eea560b628f511d9ff0de5c0395ce57575bb581ebb70a80ad39bfed7b22f6687523ab947136253472fd6fbae7e3cdb7191714d8cb425db325ec78af4256cbf5a5b30a13ef993f46123dda3417730bf371c0aac4ddb3768e7a15ff6d9aaee103c9dbca2a8a17bf5308fd4a738e7b4e148b07e9f8ec38a65faf39fe77fa6d2063c8d1c64921f3319db8d149b7412be74b635076aaec3c84521d50db4fc906cae9ceff75b3e4b6d228e9280e33d18a363eb98f37921bcadaa251395158d27dbf88068776fb727a368047d00c269373cb13cdafff28bb370fe64aa850ada82ba08048655e03781a007888bc52e106493cd2fceeeeca2beefb6d468f467dea00c53abfde0690b043a34a0a87631b95b152eda7084decc281c436c3c65075cf0281e3e8b156fa64f032840d61fa4ea0d701099bdcca2c49cd4493d5badfe369c5b431fd4f0ea05ea252c9f0103d05d0099ba36e4a91e419877591891828df9558f478b373616aabf9821c98e8760f42525528c7c780de2285b2420ca36c5a031b6f4e35e25236e84b8e577dedaacaa3e369074599ed9904b9cb60d8505bb22b612dcec0f877a (by decide +kernel))
         (checked 60156 781 0x19c5048b25fb1f1617e13352407ae2c1cf03aac83d806eb4ab60691ddb92e49cf0be4210ac77f928ed1460b3c9eacd628ed5b8fcc0908d9f17a678be1c714cac303545637f2495f371a41615ebbc6da7eadd5bd03d8883ffc3aa3d88c61c5679181378c1e82cf7baf08daac67f30902993ddfddf5317a1296da04cedd694bf6023598c144c51d7bcadb27186dd6304289751e0a89e1c9597167922fb337cfecb10694369f031286fa807cb95da6eae39634e331ae0c59fd510f6011e145d2820a82dbf8c6bd8fc950abcba443493a29384244d8840f674b1200ea14f557e8017481ab31e3c1c17ecb190faf34420e310f988125426c2c83879ab6ff67ef34805af4e222431c17e42464af8b8e1339dc205ae053b9dabdddd2fa9c030789a411941d0b76cc4790de9d93ea1c692d091fc437dac679f62e3338c820d430e38da2778fd708094b00e06d0cc8d9dce1227066b6ab81c49ba1b361d9079da823f856247bbcaf9113275a071ed81e3703bce459c7b92a919fea65b1514160c7215f57a26d169544aeea62110d13d54c494ab428d0b3bfd39216dd16f6b1329efa974efba802295996b44b2dad93fa0eb8e78350323c3c4d3cf15bdd10952c7e81d5c6ff25830047aec56913b3d1bbfda50458a362ee12da5511ce1ccfa1cb9e16bb6cde853b25a5031da49875bfa3731662d37a76f85841af18f3864b483aefadf82f1b00f76e7ce03ffc6a9f27f (by decide +kernel)))
        (merge
         (checked 60937 781 0x6ba93c6733ca7bba09b4a24b36de66ae9b8519164c5222dfd97c425c4fe159bbaa822f36cab5549be1d61349161edb6ab6599c2afa9d726862e0586289c4101b0a1b12b1d171fccb490545e1137fdc6b606c48608d14df3c4ae5c09b742576f5e54410881bb045175b8516b12ee41862145be645119fe4f8c9916b371739041bc65cf52a8481648eca398f970b92b0024614446cb5594c45bcb3be6f922a52bd35dd23861dce2af775b7010dabdafe9cdbcab57d7daf9ebf127135925819c0106b9f50bb3202b5b9e70d9a97df97e9cb417eaf5df163f27007875798391cf6ef10bd5e204ec49b1503c036894c59d360f7ed4c8b681878340cf330e4f293cc731e391f6c389dd028a1cfa3d15fb76961f665f9278e8adb41f8127494d61daf7889ccff57e8ef5802da68c66218c850a15abf42e9f88fed87e0f1042202eedd75c7c273e6064d6ca7b530b6f8ea57dcc83258c65573b771b533546ed0476400b0031befddb89f4ee8fabac617bb37d83daf9efedfd6552a21ea07f74edc415a6c47557f4652803c9615d9a5b0212099d43824bd999794691a0d7523ea75f688441617187562875612188f89608d11154d18cd81b10bbe7ed211798cc109227e8f65b904941fdc777fb8c23f1a859dc58ed3a0c5a6dff8b0a5854db42234a1415bb54d678876b689c27c59e4b7524bc6015f80398748d5df9ccae155f2f7886e83f1c6c6471690 (by decide +kernel))
         (checked 61718 782 0x325c78d6068c7f13b980dcfb7eb222ab12689ca753d5eff68d59d5b14b98ae160ccef147bf8431deaf5c961535f3b1125293f57cc3c673274901aed682e13214e120c68059c984ba0d119838f910d53b25a4bbdff70440d91abbadcf1de22480a2dacb943f0f8ac6d8e3995e78933241bc8ac9f1ed81b05bbdabf94fd856747937bc2595557c06cac185128c571e51e1eb3309b9b4743dd359ebead84b96529203dff18db3b02c56f4a95ac06ea8574262eec110d4c090887d721cb346677a3a0480772c8308ce257ecf1a60079f55e2690b42b35d46fa51114696f569cc99252b8d5dfee5f995a956bb29dd1d19e9f578a1f769f9e1ac19ff4a589c8f77757aab45c1246541e3667012f4dea5df1ace4d073f2a77c526504df0451bcbe56e1085c8127bccc8127465b4828705f923449ddc22c004287850099d4d150f5220a3281db74f3f3de697c0291eed0286d20fa07ff756846a9214ebb0c9be3ed16e6d7399ebf2fe7d91d80941a9127971453652f9e57c3c1a4d9987ab4c8f7f31e225da1f16c838a7c7153b1a4d29933165191ba25653fe1efc03bed41d4aa48be41966d01c3552a7f8b7f7e00c580bf6e3710c7a7aef0dfe5ad4405b9277ba6c222afe974c2d43d2debb135750c77d0006fab39fc454d1f1a3c499aab83aa59376886a44b48a6381d7387aea4152f6f59619b86a4934840bb8f21b7175fcd95560c765ad8bb7b532ed14d9c (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 62500 781 0x3258dfbefa4824cb43400f0bfc63c09056bbd22487a691f4b045cfb2e4b2f1374cacd28e7c7e67643900f8b7b7dab54ce40372bf13e980b271d950899d8e34695febbd5f4b1d4c90fe6f97f77eb572fb26f8c79fcaf32f693787ae9b7ee19c15c0eaf719c8b2eaaf3d337738945d37acfce6a6ee0fca399dbe103e11b3853970c05e1582c712d4ee8c9013d1c0ce600408e207623e42b561446a6d356499d317187e4af311ee88ebc94b9c44a3929e1c5296918b31aee77b5a555dbbc58f968e5beccb157ff4bf54e06587bc7bc22b8041e48db3f2033c6e8f7755ac518452ed5dbeee05bc8a61e971a0f0d185396eb01ef6ba3b02d6e27c54e1cfc6e20f5baab87028174dcfb07f998570189eb631c94a4388ce69cdf8d0783facb3ce980b1a4afe1db9b8163d2cf75998882c42a845e5c3a8f0983ba25cfad35b904814458d8340341b71bfe48738ae4e6b0ccdc84aaa15a6f6c81d72bba2e50e10a0ef71796be7458793335161e53fa5c0951601db3810636e33edaa433c55c3c77f66a0b47da60d0c5f316a544fe65f5fdc943a90127d40b42f83a1181359851471e7505ed6848ea80f1cc4723fb9c1efa56e67fdd1b2c694910787330b3d83fe76916d5df835b0dbd41c9d1db63774ecb438fcc4e1345b50ffd20f7e395a8baf696e1a0d10deb2c041ee36858f56a2cf84d8a0c8d9d545a5426 (by decide +kernel))
         (checked 63281 781 0x2dbeca060febf9ee7e4318390b0bb7e825597edcceca3c34119a759ef6b7a656908ab5584774bbbf287ea855397ef0ad0ac0cb191c98c6124a16540c54807cee334498b152be74095e74a810b0b7d4ec6211aba3bbe4fe5bfd9639394660c03926f476c26f9981d4c08378367b011999e92a3efc287b1a92f3099c77ee2403399fa1d454275bbd54e2fb3e21a61b1a1c1d52770ebdd42f00f1972403ae44b78505cc6af71e4376a6cb4f6f7899188e6c9872358dfbc98190a610a22ec2212e614ff2914e9d75542a512aef91971af6efe793df336fe65d57701cdebcd964c474cbd6e7248b52b36f5ea60cb7cfca8edd64ca3c595bf1e07660dc1935df6681cb2ffd9dd6088f3cd922e593053b3f48ebf0a1fefc4edd1e50bc1cf91276268d2c6cd595e944b16d1dfcb866304603f1dfca41d747f9f1d40323ff284a5211c9a476e94f861aea26a793a478998860a80ec6f317c4aea273f99443444d73384133fbde394c1cab86655483d2dc4bcd089f5a4fea995c4d9f50df2105d8cdeaefd2543d341fce65ce3c9006fc4bc89dd4eb819f4268ddb8ad8baa2668bdd61bdd94264288f67a4099e18d58632771b88e936e9fa9db66d0436a822727c63f62e0353d5ec982c8f14983d283df0e529bf2a45bf42c084f30f4ca7256fb13d9dcce5f240a77d17b2af28d36d066994ee79f2a3e9e7434bef086211d5244844d8936ba5d0f78bfc (by decide +kernel)))
        (merge
         (checked 64062 781 0x1a2fc7d3e89ad031ac6f9a3fd3cf410eb79072f1cc2655f06e94aff51edd04edd7c89b12ed97654aa1ca8c3cfcaff09d37bedc4e16d4784670d18e13a9d51c76561fb094a1a1fb46a53b5c46565cf95d4ac3e219fe18cf80b736b9ce09af0b7273d6ed0f9effca4fb521bc09090b4c719022e55c42165fc6d6473a278fd12f6ab62f347b5e806864922e82750721fc2c4c1e69aa0830bcdad1b31f5a86c3d79886c32f63721ef240ded2097c44e9e18e773296484f3c52c36a1ffce09c7a4b12070dabc0e6e0ef8db1d08551069ebbee2f50359725fa15c893c74f4c08c4f2fd6d5b4a48c879a47faa9c49a7c8710634ae64f488adec23fc1efce22ecb301011e0f048a4d2aa74da6b64f7c5993627db7381df656f9b5a99b43c0ebab11cf205c8c39cf46e37293112b43a6cd4d89a4dd060c696fdd3297269cb1e3c00bd07ea1a3894d456ed8732a9476221fded381e95d6a0be92ee4b76023813ced65185465178eb9d5a57b5cbc2a5acfab1d8d0fef83e74f197f618e0537dcf2587bc0e8b48f253581be433231f5aea12eecae147b7144597b661caba77ae413a8ef00eb28a0585d17bf028c3249cf770f3bcbe3d8a0e59e00a065ca569dab236e4e79c98318dbeae5a5b3b3af2891f956817184509ef46c9b4e81acbf3cba3c390cf139ef688d15de85c5b45d05927a5ba342ad958fb5cf3a (by decide +kernel))
         (checked 64843 782 0x5891200f0e3f08c2f17f15261e95b4b4675f149d3c29f84774b9e25d41f542520d8e4f20cecc245236e9626e496aaa9d1e894cfa97e422f9809a1613f4e5e8a238e87c8c8d0b999edf3621b0ca3e5a7b592c188ce245503c1aa26fbb115cbfcc973b7d57beaa914ac36a4996bb50e6eb61c03e169a9f867afec50d671f2aaa8dc25dc4635cf27c826f3aceabc9027da5ac445a4d207b5e89f58041bcd38b95e39615cfea2ab664e4a2d707fbeca25792658d072e5a11fbb933ac68e1b86c50c931eb3b03d520751e4fc0c579f64cdef92ae6287b1c6e612a47cabf25ff8678420c4818969f380349930ad92301a9566cb8ee6403b01869ff93bf835f468fb3e9fc8a4363bd50b0d3d97bebb411bbd9e76c731656b8d2b8e961d5e5497f0c84802fca4b85d082135765e977fe6d589e4a03be8ca401b545c77c0a5a649cb33a03cef9fffa0703f385196a16ab02ac0ff1316de0b4b0f0db4d0b7a7def53a6995c6aa514cce7d98ef82354f47c60c6e2024c3193ed001731cd7a9315f6e1d3589b4055a5375a24d280eb0a5b869a0c2da4938301fa44679ea45dc163e5881755081022bbe846d90aa25e495415075c1200e859f75f440b54ad0ef2449b626a3d0115ddca4ce1995d558034411485ce66dd8b9b30d8db86dc5e0551ad54a1e484f62faaa1b379c51d8c4b4304693e38090e961732605ffcbf834af9a72f5823fdc02 (by decide +kernel))))
       (merge
        (merge
         (checked 65625 781 0x803db3baa8947065c9c21fbf932fca3dc5deca05fa8e09e04ba752f0210891cfea09cd0d0ae20e8f348bf8b952d5036e2ad45f54ba86f6443abc63a862d1f4b92a54732275f4ac74d20eedb6864941e4b82586111fffed9c308e8967410ea8ed280ad52c2e8bd74d783d0c7092f4d8546c50df8c885eacaf1c254a9f2dd609a061ef4f31236e7c41bebc8a3c5f93876cfe8928e3c848b073fb14ebf78fbca3400579ca5e69c0645231c2fdfefb7c4403ea441019596fc433a571b392c4cd405152162f7c55327c74507986ca2a6c472fb4f10c23ca7bf5f475e9c5fb2e215e269ad1769037c8b9d597b083850ee2326c83340c86545413c38eb209cc01996e7a5257de2f4df9dc094c364a3f98244e8f4211404780e157bc15a8253c393b63c23c09624921e5204957d57532b9432d903e6519da1f02981f76e39663ac390a04afcaeedba9507aa9cdb86979fd24af22d872a332b5c3294d24c764cd5a175181341a8d6dcbc08ad0432b20f05dc284f33139fb9d1404c2400efe37f7f626b5d943ff2b1f4f551a639fb5d90520af8a8d532f7792bc032e764e335ce70561c0475e2b5612941f32a2dd8823454383979f314c3fad370b518422a6afccef69af4dc36dc9c9e9b14cf0801848d295b3a2bfb7162bef8a201964c54a7d843ed33b4e1bd9498dfa1dab6aa0c4339fad6dabe1c432a80e9c0e52d5ac890bb40fa6732887085d62a8472e08cc37a65d67df8418745e4722 (by decide +kernel))
         (checked 66406 781 0x298f18d719e23a20e3239d4d0355cd17f9e769c55417c2d72f82fa39d979e643570d32c82bd34ae765b536fdcac8c9996ac38a2f6ffa1cf443ac133f826d2efb23e38a3ee8ff44cb1313430c403cfc5cc6f305108b2a9de72431adc072e4fc407c6ceea38c900570b2c3f821c322c6f56415cf0b0c344cc0dcfa0e724af52137327929e6500d7517b296759c1a7b7a09619761d83a749e944572b2ed4fc1508583e5c94cf88c7217c776503b52010ae9f70da1bbba0286f5f136682c205ed15e63d4ed5d8b522c70c63c0e5bcc25a3bf6c7b07f80e9a9be1f5a654f28f2337e1493e432c8630c6e28fec1eb902604a316edd0988950fd2b1c694aa756c5062fd092d44dcb97b20d9305560effc38d073f56a20f72b775ecaeb3344f061e5f79d7c2a2477bbf343a6fbf3628efee20012866db4a5eeabd807cdc1138fae549499991ad507755c093aacdffc2d17803e2673c3779ec6659ac27d3082cf04dbeb189761fe272780ebe26e1e77ed02f21f6aec6e29e06c3471f25c50e75173e01dcee65dd67a9b74bc00bf92f0ad7eeddf143ea8b40a7d2aaa64e3769643376dd397a8bc38819d1004a4fb859f0a13f6151246acd4caabf828868f7c3b1798cb45dbc3f7189a13a342bd049c5c67b7daabaf55cd2c760e97fe16cfc6169aed39cffc454e6f54edc8a58e14f927b404e0d505d63d82ed5854cb367ffa297d1074101012e (by decide +kernel)))
        (merge
         (checked 67187 781 0x9134a1802cadf973812b3c9ba1e28bafb05006504d73d46faf1f0fbd77b6124ac741a766b3dcaa20f166cc4d4bc6b302598380ead085a37dd422248aa0188e33368600ee7c339fbc4c6d50740b0e5db65f0ccbdaba19e7c1dbd944d26b72c7a8ee864887f7705e33cacb36492297cf92490e5fbcb81900dcfde37f37f3fa7dcecb42dfb16d082e4ec5d2bb136de226275ff545a1d51507cf1cc975aa8e9902a84467df72978bfd68ca7e676a9e262c872dad2f25c79c37064082c2fa31c1d0d825f523682263a7e87cde6c4d494de96a7360bb4ba7aa089cba105b4e5f082e6b2d81e1c0f2575482ce7593d097cef36dcdba022c22d491a1aac792b93ea41fce7748895cfd1de9884921893480c57bc2ae49cd6e20795e64992f9cb71934445a887d1cee16bcfc0a9a335a618b4e6759db89838b56b218cb902172d05af44deaaa29378ac12adafa4e15685e8f9a4ce2b26395706b5ef5d3772dedf4486450222683a48adc5ed72ba3d1747b35a504fa48485126e4c13a2bb094251e9059bd496f2e315711651a752a58f1b9a7acddc32d1bd6b78dca746020336fc239b20e376790e42e800b8298bb8bfe3bfcfb2ce308e62cb5aebec51256c78cc96a75b37a48bd9f59b3ccca89366a03fc28bca5e7bbe260f4b4f290617c490963762953647664170a29e8cc9ef2d86de6ec64dd985a4e93b53e086c5895ddd748055601e12d6368987d0a49595a0309e16 (by decide +kernel))
         (checked 67968 782 0x910b69d645a65c3c4fdcb86cbb1f916820b2b54962b7216af1ba0d8ab4e264db56074ee2f64f314656e2cb342571f8ee95c3b7f7076dd1bf85acc5d501308b10f16b4fe7153ba85b9ea43821c5625d4aa88f5d4b85bbbe553eb40d61f799227fa8739b755f80492ac28c20fdbb5051bf0b6062dc19b41dbf3a46007812c4e3ea0240fbcef4ddc0892f9f41ea1a6fb94bb9a5f5a69d60e29b44eee601c5f5012a9fbf6f84161ca20febab0b3be209b25fff0af65d7d2c9dd3baed2e9da3eee92843515ec3db5a1428fa6a383fa5f5d56e3470983dad6f07c02c68682ef109e51f1316266dc3256cf9a173620dd84f2d082d74e263f4b47416d78cc3c0bf06019182cd88fa44077b62f19e80a47fc7559031c031faaea3b546e1a31a038eb0d563a177a732a21f803374ddf4e079ff3b9f1158bcba8e5e3862b50019a3633434d7efd518607a1c62c982a8830b8ac6d45286df4ffc878186c3785771e9a07d10c5198d8e7eb0c0723868ad52a55d9b8ae797288819023284d335b1fb1ecc43410800737389d6b7c354445fc62140dc856e3bbb25e717d9a3b3e76e84c07d2eb864da2f8c55932d7e75359ca5cca0943ae2ab2633dd777f46a35e1d7c54ee4a2c8b35783ca35aad448a491d58926bdf865b951fea8deaaa072e2016bc97be888935fc689fcb5dee2d815e71fc615fff4a5db20389ae468d9ec40953540a2be31ab1f23a5b09d0599eb3ff7c (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 68750 781 0x4b496892ba2c150aaf0afb818c1aa906d2f03708c115f9d89d257b0ac1341c1d28189b2a461c20a0cbc1821a5165293638e0e2363f9590482fbc57325e8f2cf7e5e3ff9e31c72cba868d49265ebe5e330983bc2a805e5fe5743180a812a3ba794ba5cb72b2ad0c45f6b3ccc0b47e9023506747252dc11a48072f6752b4167deeb50cba2a3b241749345e87d8b1f2c58af3d2317afb548cc28bdeb251a039bac900fbbb744a08475d9ea49098c4d0fb973e52e3e8f9b5900c9d29fc5751f36e6a1942acee2e8db1e2d5e84ddf516ed931c5df4b49067fffadbf92191cff3c00f77cdce998aff8dd421d3691ae9976fdc7f038a1d168cc946c26bff8255f44cfefbc277329cef5b8144640be42792785df5b23fe13a8e55a6dccb595e04b7e9dfeb1c9e7e61e55027a67bcdb13c2cb59f2c71f2498c479cf0800adac3f860567de7fe2e86a3fed4277993965f2ac9014eb8ef4abc87464bad3552f577144c049861ed1c6e7ffc328d0345baa6064c555605ed3431aeb26762677856e1811069b47c543f47406b02628bd009fab3036e31f05807c628607d5f3e2366e8ccf67ed8dd366ef560c6153f746af26d51f4aaba1e0b40917d125c292361e928fe2739886e1999068064c9b78ba5a86277a3cdb5bc5796d780133936c18f32f5b850ce4bf94936fd72c142393f19aeff7f4838ad07fe7d571a4d1fde02261f5f06ad600fa887ab48877aa8c6e9500f8025ba53f526e5e71 (by decide +kernel))
         (checked 69531 781 0x92d1b72add6270051ccc4cdda81baaec1cc3d1638996c1d76f5be5f2c425e45051b57e7e2f76a72f5a6e4df5d8594b353732ca3a899d771e0a3fd6da7043429a32f5f30e518fcd1ffa9dbe0879c9961bf22af35bad307df74750e16bbae5ee8807b977ef33f7814d17b93aca6806a77c2153e9e42fca036b78494d52d7b1bdd80681877b09f697344afcfe23cdf90aee782e6720fea927d581c6ae0316a26e102e38a99299bc69c7bb1f81c05a3b745b53d2b1b5723a3f6ae30fb62ad607a6fe32e6973d2ad02dc32028f7d35950f046c7de930d3ae6d1ff0ba31d025d3c422cfe9bbdaed5057974954296dd27470c84f353e5d4ee30e6598b08957f3ce841a8ab71660c529361277f82ecdaf8d25b1526ecfedfa001b7da11f511c5dee3c5f692465872d92ba2d5424b25009d0393f31a9203fd11f4c8ec79f90e94cda1a1e34a9bf20aad0b161deb0cc2c0d4dd1d298e6fe5d2f6dafd94897fc6cdebab4882bc1df51c37771f407f30750717d234f1fdbc11d22e32b52009f7fed89334133f20867bbb99e97b778aab68bbeac171ebb732a38cfadb7b06d19924262dea69167a9140751fefec691ec84839d4fbd27da9bbcb553d70bfb1145430a90459b00327382fc2d2dc3073db45f5823040d81ed5026407167cd5ac82b732757a8419c424a86079d98a720cded2210f27dc52b5964924b084e5456dbcd3629f580dc338f57a39c781fbf0b3389bf5839cd59b87598f (by decide +kernel)))
        (merge
         (checked 70312 781 0x112f5ec94c3cbf6e93c112adb5013f008c0a655723eb6e62623863121c15d1f7c61012487d24bc9b6276d3902653568c8c6845d33ea04a158119cc4a4857ae4645e012efef8ffc708f7b8c91584d04bdf40614ce6c036fe20e41631796c77952e471a82da562df5aaed387d51c8909077d54c310333cf04ee4b66fa8077a133948b4071db68d94eab1776842c7dd1a1579ae607362e99422223f745935bf18bf7ae7c630bd46ccefff77c735822fb5110159416cb21a745d8dc1557f4113c9873120d5f3d7713fef2426da55ec5b74a4ece089cc88990205e82035dd24b1d17def7a543c73bf7e26147165393f874f32bce760ea1d56e14f662f73482211b48c45b4e02d61abf4e75d82581a19706ea8ae94652f317849a9916056be814b9e85bfaeb327b5e1a47bc2bf2e2abce01ba816e281ec8bfcb9cc0e5b4f0b3fe0c0a37da48da0a8c4466e8df47671e0d178abffe1d7d170c089e8a7c0bb382496b9f68385d613949f319dd64712f1036333d7165b58c2a49cae0df25a4587c5e4c4ae76d40eec8a97f930c1a7033c5286e651266b94a4132dcfd15cfebac789e36abedb69a728ae08a8524b1975bb84e4baa2c554aa5e4a400b9c71f7bab21ede52d12dfb8656a09f94dbb44db62255debc2628dcc52163a9b178a9a3798ec62291432736e901532067aa944fcc1f882c2a5d5b5c5c942061659eaa645daa29f1082c0 (by decide +kernel))
         (checked 71093 782 0x7e9431c243d60875eb7bc3cb0b2c665327e760a58f363e3109506d7cbf7f98139f25e94f66d790eb91556d237c6a52186eaecbd98121b28197bc9e05df4f7f3b7bd41d87ae3a3c7f41b1cb7d9b5301fe38f0070dabb936100d38a4d8e180c9ea75344379194d2565db47f971a347c91c293be04da1d9148945b2136573f464e85fc4fc13131c5346f8476d4db43edbe6724201a22491eb768cd518dd5ddc3ef18a06c2e4bc16963a2eb233b9d537d63e5a8c9548c9028fc684dfae848098b3fe651777eec1fc0939fd2b61140a16f4ca2fd9f1319e435904c05d3c7d19976a1e7ab5c77590c5afe7a3388835b17eb13ff4fc0b093b6b99c0b98ce96031ac86a5eb86c2b2adb90e305dab4c9325a970004c926c6f85190b28149bb081954750ab395adbb7b96de6496ac88af97410b14bb8f243f82106df7c6a1e2a131ad5dbd9b433bc4ff9f52326f8fa205d4c764837743a22f9909b0c5481478491c86ff3d04d66afe271e5d29f92c6438756dba68ec1494da220dbf6e1b30cf44ae95fe32a7bfe397cde6c45f6262a2d9b68004f04eaf678992b20bdc6d7bb32eef85b0c134716cab76d4a15278a2e1404e83073c501e5cf7af5ad6b39837ed545ec3732cf4b4601705a815ba1cd96dd5081d237cad53fbc835ed9d74864b21c972e889f7232e0b78a7f6447cbfa67a62bdd3d0d37e1ff8d5daafdb6183872bc7047b0f4123596a153f26556e1089a4bf946b503c1c034b5571b0f11b5ea7c5070a3663 (by decide +kernel))))
       (merge
        (merge
         (checked 71875 781 0x164f65b17fc969acb43ad8d9ac7c76b29eabebd58c6f791d648a473725731e3396b83589c80d0c9de5d5e064f6790dd19aa5195c1c36a2462e527ece660187cc4edd9a51ebfe8f570f907504a5ad8f04c652214a2752b1626465cb169c5da90586ee5f1d0609f92def89f4ff4d3e7e334b0029039512309c883efee4b3a31b24a02e11d05e29582b3541b627fefbb3d498e62f4d1d70a39ba7ced9d9e862236eaee26e916d4a498c851a2a91cbd45e61cceb4bb47e001e83a93e8e62ebba10773a3e05c1b987a2119fed859e955ee2a27ce1b9060ccff40a9405e3683aba587e7c61cc5c7323a044f635442507991fea64b38d195c477c86364d2e51e5c82bd04188a7c4bbe4a3279a7fb78463f12429f580a79345ae8e02895dc7380d86298b2523e5f888e0ecc5cdb0fd73c5525203961863341b37818eed42710d9b51c32d171a4bd6bc54ae6831da40658a0a74e56a481b10c24f082fa8ec3eb9fea137c9d1b308141cbf4273460c15c00489d9adc855bb323ab6fed285c502bfc5f7f21d5e7351771385c0d3b8f2a40f2dd76c26cef96d769d010a75660f17519add6ee7d23e49b9487f7715a13445ee8648dc577d647f54090a19e19c982a33a3b81c694ac37a7ce2ab35207cab2916bdb8ce06bb5a5a6ba98da9c75ca40ea9ad22ac942aede0c053263574d9ac2676c04d94b867f740f7a2a9491a8f39ef7624ab2e35ddf5ae72ce (by decide +kernel))
         (checked 72656 781 0x521de986f34a1d29e3aa5820cb412f460f266c62c84dfa24c4d14c7c9b8c4a08d26a714ac411cc9346e6a03d323b62fc540318ce013285fa911f5c3a913d7cdde86afb9135972d8510ae540d21c9dfdb40cd922713048099de3a0f258f8ee61d9fd3092bccb88ec57a94ebd4c620d8619a7b7b8f9b352c175a2ec53ff4281390629073bfbcf199f3c226f8e424d99f8b4b66655f509e0f4412925fd653fd5504b4da8500296ba1398f1e7ce97ab1ea8ea0ecbc782eb0405e141da70502d560677eecf6c8f7ca8a8537d57a0103ca81b06fe632e84c31d6b5705a2892dad419911c7cd43365c0cff11709f10de788e6db795ef0edfbb5a895a92a474343e601a1d9af56c938d247127e4d0bc98eb6442854c57bc85beec82cbfc0d18c99112dab9d5357ece2105baa58b412deeb9e3d01a7d766678887a307fd16dec3d484d74d0e65e7d00fac7451d411899bd6414d6a3f0e867f3d2a1bb86f08b52f403f51c816f20c7d704cd1296e50cde2953bdefea960c1583ee3bf72b226925a8681f8659486e749fe161fa32c53bdb4d83430767bff5378f20977105c262d5699a5bb81af485125f592bb573b1c3e820d4b5e929932b0cf3a937373d032440f013083bcca7e15fbad66ec8a6a2a619f7694f26b419311771a5b74269d5d9285e77d3762c0d315ffae331b88ebb035e2988e7d40f1da60d9ade18331735c3d50682a3384b90c8f80ef46f61458 (by decide +kernel)))
        (merge
         (checked 73437 781 0x54b4b29f3384f0874a11f06586b166a27435c79cea0133a91506ef71e8ed65284d6d135be5cc15c3584804fe3e0f20cc913fa5e693451a93b94aecd26a46d3b6c4645e7c81fca9182321f2e13b09e0ab2debd8d62f57c86ce7470e7305d93f9cd8b9fbae60e717577dd6bc1c86478a4c1b615731acf73fc812f17eaad1fdfb85011f3d35352ea36b4ee3b154819f5e472c8e60a94ed2bd7d9ee1294bb9ee65f41c638f652728ff70c7a6f2cfbe0fc36bd1025fca1f43b6ff9911a4040c7cd204cc3f545030a4472d3472da65d60aa4107f993a0f8349784aa48019fbd0b145925292490387bf1622e68b91abcccc1f0e7bba2b0a26b42c07790c165fc3314e0cb7cc7a90422de67bc0ee10496395de0d2f92051b0a141e69390fde6d38901096e2cdbd2419142585f77458e8fc510f4f72b14ec64db87fa893893cdad07162b58717c7b38a6a3afc117d283c1154b03cf51d28c45b82c393222e1325790f9addfedf7882c245d3cb686608d22c928d863df0270372457aeb9e03d685be53e631bbce63d00563d437f06a307de94d192d4db7f56d0fb48ce4dd4be22e1a0a1717c32d23e5a8bd44691bd9ce31e5250fe11f300a181d20db9a37daa3168ff538603cc19125af33120df10bb283082715e8e324411b147435dfa0c0658c04b4115107f454cf4e815583fede018c3cc3fb99f7e8148b7f372fde44427eee221fa20bab73 (by decide +kernel))
         (checked 74218 782 0xe4ae61fcbaad79f84715895de1f13994d4c548b22b59d7421cf57c248dee9d69446030ac832bded3fb4c39f7d94b547b988776c36bf82feb2ca3c68d6b2b26437d8bba1bb3a84cfae0aa6ff31cc028d22bcc99dec7f313982e7f743689cf319dd8d722bdbab3728cf74450687a857062640f7926b96e2a3677ea43eac82596e3c532aabac1f50a1305ed3b360ae146b9faa694b941c4571535d1c65d9df191f98a047ce9d1cee23e79c9c77bc36d127bc83fd2e85ebb1491f6e8a6551c7f546d5a04e32b969fd5ce64185dc65df2881fe85257981311a197580fcde4eb58f4e81721b964272e4d7ed66e3a09baaaca4cfca0c272b9a561de0ad11749d7af60b764fb689fd2149f4fc1fc87cdf705e8d33aeaed44251a182975f3da6c44c8a812a5a1f2a2b604b958d75d90348b3243a0011110b14075e9690002613675fc025380f1d6c02b0a8ff491bd628daa0a5699c83835ccb99a08e45ca46c0a49ced8e59ef510842377f32dbeb4961628325f217aa0d7270b7b4a2d32f07ca5e6b92e2eb2d910130024ecfb85737b5e82075e258ac9923e15c83755b8f31322a8c06a8249d022601882299bac6ad820ed5acc21c1a8fbf45dce3e521b71bf35ffff13be6da041036f3455882056088dfea614a1301692615724da137a417a1857e6ddb0096ed3d42bcc95cb280a56a3c6cff0cc833abcc5c134a175bb2e92d435e1da48567784ca70ff5f5338abe7 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 75000 781 0x93e3bc1e12d449bf92076f545d8843dc2d76a5f0cc70d61c27d2e72ab2802c593253d5ee307fe969ccebbe29414778e0715476f51b5bd8a273f92e638112d9bb4f5fdcc2e26ccdf829d3058b16b9a4e4b34ac23fd223cb98821971e45bc3e4d4990eb31899f2ee5156b3e53e592e6c8f7d5e2ac8ed400392c50ee1c8cfaf6b4c44498f14fa6916346d91e68de1a01e1ad0abe207c1f0639f84d05c356756579d57c0b6e3a38991f4338842c047966e8adf5a083f0fe5a0e9754806e3b447a6d6828d93c2d01eed6eba991bf204d7a743fe347f4241ee1561b27b1361ac0d0015686752c0b6481dea999735aad47646c99a9b6acc59e3a293ceeb602c932cea850dd5a67eb8174e89878117e0b1ffde7c1d40bb7cb6ad8a8ca6b27c87444039f7601bb6cde3eb1b7620d20c6965f8a643d0acacd2c35a5ec62cf3e8301dd785eb8dce1d39ac8e339d0501d5791a9e13ded4ce90a2107651fe12f80f2d3ded61a465d6b263a1e4808cf3857bb4e3303e0a645ddf38851d816f0189565daa923719305ff1867d2b296f67399ad73b56f691d8d94ec20783270a5c816e7e6a767af023927a26cd8ffe2f7c1453b6c4c24f1393bc174b72aa30398d79f805295118e1dba832a4b9d4bae3bd71821693c145538dba997495a43b106ab58090d72a028d75c2ec673d0ae508fe178dad876982ddbedf4e798ddc4243392647d5b (by decide +kernel))
         (checked 75781 781 0x435ec0d5034531b15d0b1b932e043be1e1744c97325c6eab4bfbf6db0499aaf64a3eb2ab39749ec3de7277542152b2969e08117fb16b23d8ab27d32e651fcdefc3fa2e77fb197b804e07a0037b6b1713c56a143cc6f10970b530ee4af413615714d0f8a235f8e51ce1c22deccc15ec3ece73e153fa68df209dab5e4f76453433188aa4751445f78c9525e31d06b6a4c7b998290c48d4f741eaa5e663cc794cfa6fe23a40ca145d0b79bfff660a8b824e416068811a1b1180bb96c61c748e6fd092f160b10c841ff54cbb7baaa43e3d45ff33804b8dc439f648d2fb94152c8d7bccb640aec5b3a095d398f400031cbd635a8f53dfcdf85d4876a7b821d4267d509b44bb599ef322cd4046c721a7a19d39aa35d190e33dd245d7887886e9661d2de406651c63ad14dabfc99ad519b9a7d454f10f09792e1196e170ec09384475f6ff5d152970118f82ed21b744c34f1555cb62d77f1b889fe1cae9e5659986a87d6f67ac210920a33a45fcdec310cace412edd459f54c48f89ab8c59c027297a67ef2afaf9c4af4e3164f5d1004f4d0653d808da50d4a6ea9a740f9ddfab899b1f80bd3b5fc194b392a0c81a7cb02da1a0cbfdfc71e6d8bb9b98326986e9d2c9b4e8bc82ca896280f262a72818d0f2f881fa471a73736b08a5c6d9dd04a7b9efb45b7aac0c7a97805fc7c529e30abf7a79cd732976e7d8138c872e15761ad8602d46299e6abd7c2b3a306dfbf362b28bcf191c7625f54a23 (by decide +kernel)))
        (merge
         (checked 76562 781 0x7331b15cc52bc57a2c8874bc263ad314ca40586e3e141e427634f52b6df43fd3d8bee30f0866b637a7ed3f7df0b9abf119d85369b430dc4fff110232012340e4d99e066ec2cc86400a20fe9f5f4aea5e672196da93523a0d8e426b0268b67edfbc4033366029cfe29dbdd440b9013e44699e29dc648175fcf79e1e48fea90182c98c10dd1e7ecf7401c33024c39c14c1dbdf66403c46ed29dd0d90d54575e97fb44f7b5f1ebf7d0564f85d69dd79d286c3418517a7373e08f7c719571162a73b1f53cb1562840feb1b1654790a09a631271158ff06d55cf9903e84281744ed833bc0959a2245ff748eac382d9b2031463569d65615433c9517df97839d16cac83132f6b6e2ff9cb9710d9dcf3986b8d268a14c09476671cdc1f88cb404720cdd8c9b85f7dde9781db13180fa0079342da7ffc63fdfc870e511d2e2590ce61b5bd5cf9ed8aa5ed8c3e5134f899669428a2c252f8475880d06d35718cccc72bdde230943f5ab66352fc6f1b4b2048e31677ec25919c741bcdb6113544b41e935a8dd1475bab197b087f5c065e44b2f52c1ebad6dfb9a1b9abb4aeee6fa91d3fee74ff2cd17de7f23f7a79848258c32dd805e6a5ab30347aa770e42c7c95422d6ea68196e6c1bf689fb9151ad0a28bb08369aa24519de9eded09eed3c7d81a275dc798b2650d64c7fc575465a45fb5756978007d1df22d2f14795e904ae37ec94563231869399a558ac3f01a9631c4a753eeb890d2509 (by decide +kernel))
         (checked 77343 782 0x123ef9b6667d176b6eeeed06dd964e25c6c5f6281f213c7e8741873283d542093e8d0f26f06e5588c18864aaff4bbd95297586c80f531e1923f2887fe1a8c68fd4bb8c4a2d35d97698847572e8a42d7654c1812e04129b93cca1a9698753cf3e2c354e7644b64cbbd2b505086f4db6fe5fea06fad662797b8d1013e1f18b11aa33e791bcc5a758d6f1fece3f1df873152d003f8888f482c65edda389813fcb099caa3441ed5feaa084a0b29fbb486c53138b4a32bbb168c5053354bc4ce71d374b04d732138e0db4767be287eddc01da7d6f7e7e2370d64688b207a8086867384eb3d79a83df3736e9d9a69887d21ef75248dec20e997240a6b5294aed761d79a1921cd5990180faf08413776a5f4dc2c4c4c799b5491eee77907837ba0bccf6dafb5458e9da7f1febc17bead1be5d839f82430bb1c73596e0058ba6e6ea6f9f7048c5deaf488c77943983f41e976936513a102344ca92bbedbd297447712de3684d983ddc8417491ec78baedf2144a777b40e7ab53435b40a7bfc1141b96065b09182a90a39e2b4f05bf471c4e6a127b3726c87efa4473d63102a42656f161cbf34ac4fa50fae82049f3443b3056ddd6710e35b6c11aedccad63076d0c7e136b6ed9515f13ee071c65d2c239818cdccf3c9d9a0f1180bf1ee97b8a99ba117d020c6f96cfbe6d75c9c20caaa366b611ecf1b608b9c1b055c8786bbf577712b694401a6a7f11d01d5679d9e8b7b070409c09c1 (by decide +kernel))))
       (merge
        (merge
         (checked 78125 781 0x4069b9352f338b3190015e7cad85bae154514bc34e241eac1dcc107e4c062068153f5bf5b43dfc56abaf0c30c13df7e80e7181c45ef62548fb42ce4a4e8a3720e1e41176d86cc5da11638d75c85839b2d6bc7223c352dac4e490ff6d473d4f39fb6a94c81e2244cd4723a5d4a85397cc954d61ad8448291e34f6378f0b133b8379170d2cd116ea79535f8c2fa99daf709ac6dc2e750a9aba05e844e013790671883ce087d20e408ba71a5378dfdd5e6ea315412367dfbf497433d3b39287fb21cbd9c7a7f8087c65f2019d068720cbbe6116e052df04b9cff4cbd17f25aa76a209fd10c518f59ebb13060a13aeb08ae0a64cdd1791d35966006635b938915d416bb28364cebe9b2d4a90222ce5a74ccaa2a8289c3ac7b9449878a96a10d0866cea22a7d38b5691944a35aceb54d7cd33c42b6bc1c31acd65a56b882c526cc4e4591297d3868cf2da437aeb1cd19e0ead84b1c47a487fc3a2b49af14deef683b496e3910b0e30fac5805c520ffe1c91e2677a8feb73435fb94f09493d899f43f2ba3e6490ffa0f18d2b4d154f4bfe7a358330088a725b263d63591240ca285fe293871b9cf8a135c3df9b0364c9ee60e40171b1b939921d1f963658ed892ce1dcf5acf0859fc8b7d378e37d0cd2e284273ed07bd77887454039ae57f26604fc8c8fbbd61c57ba84ac5f31b0d82d58639e7f9056830a33a8b6742c539bedcee4fed259a82e46a9f1a98a706b96a4f997bd326ef (by decide +kernel))
         (checked 78906 781 0x5422fd9f22237f6fa085a9286c5550b46103384a78bc7c6cfc611c3af7a91af8fcd0dc08f3702d9e398c657842afb62a46af6ee4ad8e2a090e083648fd07efe35c3c5e52e78f46c23d033efc86524dd08557713853ba664f4080239e99372063d5ebc5794f59e954486a218edfd8c3778f8f2cf7b5e6f0d304576f4406371151ece0a2b2dfe08253c0ca80afbbac5ee460f1d1d60dc3398ef16fdf0e7c9344165d79f7f0c0df35950bae1b63498044e24ad603e3551b579d583a809e6b34671e0d4699820aa185804447851e14dea193adb43bc420d10b3f894fcc0af510e476a435788ee5af45ce9975424cf15e0973f4e1cabe6619bb15116830ab7bf71369d9a46d0a59d6bfd12b45f7e56149f9485dbdac6888de9425259c996755c05cdc11bdc9fa5160da81e738b680175586c8a0db9ed375ac9606ae56734f86bea635dd3a5d311a7305361d4523a331d53538496f87aeacf0a214aa547dad28f096e1dbcbd3bc758fdc160a33757d5d629c280bfed47f8c6496af853cfbae47cd592cad58a53d33bd8524e0a072118558d8890d5157d54abb06a3b80bb0c31f4a13afe373d7ff238efb1a6ab9a1466c501095b5ca471a57af1ba4fbf929047918709b4aa90934ece000bd8e126fcdd951903b64f7c5543d2bd0c738f85fac7e33cf0bb9bb68fac7eea374cb9da774ad22fea8bd46baa733140b68c84f0648267daca9a6e77ccc499 (by decide +kernel)))
        (merge
         (checked 79687 781 0x24d309c37e742e91ecfa1ccdcf4bbfcb1c3cf1eea1055aa08e68fa6d50df376fa313eb1fb696a5311f8573f7b1e6c70b6573d29967e907502099fa3a163229fc0cacca1ab896733d87cdc405a3372756fa82d1f7bd617a8e7376a8038102d75cfbd9e6806f8412d5f9c53db5b8eaa8f00b84cc1d48b75a2d288b29c99073ccbb0ac3c78e759841c04a3f943e6fb4a6b9fbe6b20a0dfbbe8d43689721c6f149f54c7eea014d9c9caf4dbc9fd8964ddfa32696164bb27606f62c65d4c7cab258ee1495ab3f52718a59005a2824848a9457db9773b7e9539d40d5d312057ad4cae172b5c7528e9192c6d101c54141917339c01d9fd37d5e7f65bbb45a84e70cdd15d926f053be9d10a2ad04095663c44a473b01662faf3f2ba69f745c9bcd2b6582fa04b07863f785d13bdbfc3c9601c9c85565f58554bf3ab4434f7d3b72132ae0d84dee75197ec99d6ff3014863ce8da761c9a6585dcde58357413c220c875e0dc93635cc1cb2dfce59e52ff981c9c0b4c93b916e3f447d422d31d7fdbf290f26f4cec4de8ffabfc52bff7ba4d2877a23f2f97720bfacbc3a846656463cab3a10747e39ee6a46f2dff7b7a01ea595826629177ee3d4dae7505c8cee7b2e1aab062f7cf610e30b2ecd192082cc0ba68f06c4ca14bb8c67fb509eb01898172805b2fb6a363254468cd0778c08814ce7f85f81e6af3c88a1681dfa8b929655364288d801efbfaf88a49d5420228af52c1f841479ba2f691460 (by decide +kernel))
         (checked 80468 782 0x7cd8e599937136a3abbaa1ccbc99548c1943518525d33dd0b7a462e7b329d3665b2dc6a3e2f263547e5d0065847272b53ac08e5277329358356813c27093a1242da75f2e1b2b309743d137f5a248b896d51ac787489780ca019e04a67e8dd9e793878ca1fe527628403c516c73d81e0de3f37344ec25c618cb3d48e0eb74bd8c7db019caf63b95baf88d3e18de3ca8927a32db0117eb5156406499399cb919e4bbc8341b3e22156fc3da052a74b726dbc7138ba80600db5ee9a1c87a6eb7d0e1329fe66f6f78fad9a5a8fa171920034f354570762b2c13c428339b47efcc7336d52179204f808ffefd2a36a81acadd5e4b11baa5c011a481ca6def0dc9ddd9a9d8fc81d7dd58ef204805c3b9c38ff8575295449743e9887fa62c850812d1c7ff09e0154c7af0a3cb1d758fa74578df449326e2d95feeab997952fa7680d091b47a0c8914495095ea713f9b477ce9ff5a21d708860d6d90a9930f18842fab3fd8e4e8eca5dce9676a3844114c1ee45b0c5dd0d7dfc56f04749d1c26bd100de0781e57df6cb75a98bfb118df146e86ce4f7fbffbf42af91d3254af0e12441f9a3d825db93aaffdf45a67ec0af811187137a0e5e42d66e962c5174914cc06f2bf2867993638e654bf0570447f4a172770c437c7343fc5c002df05d7bd8abcffa0fc1beb4687eb3da99818c9a451129afdc19bddf76231ddfd443f897f043eed53e8c8a9cc89dd68e5982d (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 81250 781 0xde4da6eff645b8e87d63511590baecef7e2d3bd6640c2bbf400a7f2b0faa69da602ad33ec01ed3b982e5b86c54e90e55a7accac43c116500dc791460d4a160eee9df92557722916cab1b4adbde54cb0bf78de72f981e8d1c1577cc596016e2f90c89cb758946afb16186833750adc8605cdfda9437141a9daa23510648316af7075a1f0b07a1e5a05c4ab2646b375796abf9ea2322329acad76be52ee9afd4e815b3b2e519216e5ffa7f8e2c7329ab99d5de04562246ac96d434d90b8a311f57c26cd36912f72875bb79c2f3e3425d7d0754c080f60dad9f819b8b1a2f0ca7d32f80f5d674c8696186a02a7c4b3cc13016c4b55c7ecdeab92b92f1d63dbc724bf214ebb4221a2c46e33483eb10a649d02366ded68a309022d30fd5e1132a0f0a6d0ba206ca39462fa6ead79c9ac01eac4db7e90b9b89e4336a2705b138e5b14fb4af209f697ca3b9f112c76bb9ee51e609fb7a8fece310039924d221de1945500324dd11f75c3e16da4645c88dcdfe96b9fe38fd321b5aa4bd9f10aa8e2baaab5c369839b440529b11fbe5227b057ad9b7d723869dbadf336ae5fb3f510b4391d56868bd8d18775682f9ad3223569b807020124354b3f26970ae2f533be86c0c6457070fbb2ce432f2f12a55c92be942d9c8a790beea94432a732a0c73dbd35f8357279bfdf550ac402018bf2403cf982f926e62f50d401e850f93a8c8aa0fe78658eef951ab81a0d1e7dc8308f52a8ce282346b69aed8da440444fac (by decide +kernel))
         (checked 82031 781 0x6774686f074245e34f5241752228c810198e99ba47cf79c21fcca4494db813e7d64c71ed772002241429c825dda908859d233ddcc80f021b8a10cef2b387c1be03301f9f680aeba2850f34dd2ebb14c4815ede604034a74e755b2d7c1d364ceccaa1e9e5ba0e9a239c69e17eed9573bca03c6fd26ff055035cb6365b945d375cad5e16f12759e1731a9cfd178b9223b9c31bcef560a3b5b024fe027f7f86268a3232a5db82d9c76d15648463a995f5d16db9cf80ce733e199b6c30ad758452c4c2eff532126e2c3f29b4d4088d8520e952f79bd8277ec8150edde30fd2382535358513daee02235ca22ab581030032e2992a5aec6c59a428a216fac88b761cc663f16947fbb226f15f3aff5761c7f190d5eb064493d178333bf09b3417c4b110aec819f0992984adf92aec5e742d9cfda706f82d5ec88a201cdc7a335d25ac10a825528f41efeb9c11acfdf0c05deeea9cb600e31b51d06ce29f2d071f05e81f04172c2c80e08ed0daf4f26c7c26b12707c2b1adc39b24b0b52364a9b8efc79d880c1ddd2d0ff785384f04f331ceb0db3c59bd5390058de6f38c7d9c41f8d1433b5a7b0c9c4fbb8e532e9f4d11253e2590c494629f3e6ea371f58775293f172b952576128ddb2d54996beec9486e29eeee0143d057c1897ce90ec8db39fd73c98c1dbdbf07804436a770b441029ba3408d7518a3647579833fe51ef08cb8fd0c8aa030622f07f62bd133f2a6e06e50726bec4ebf (by decide +kernel)))
        (merge
         (checked 82812 781 0xcf80510439bf877cd2adb92e99e6ccec77d3f2111323fc9162def4ff08872366a649f24b72d26b0f8721fa7bab1f1dc019f899a2a79c1783e13004da1c8a03ad783c03210f4a1a472e0ed3ac36082ff4ebb81be7b3611eafd9f7074f670498b9f20429faae4c1fc412dd9d686d143e1ca2c5d5eac7b645a9fddb93965b99e2b76b24c1e08072c1f50671853778f4b19ccb46d9470580cc8a18a6c0c9525396faab3e89352c583308473aff14e6cbdae26b77c2ff8703ef54c8339829a9684c66a82e39cadc6e06138270636277ee978528245a65dc244e468f9b5f56ff83e282dbdcd7eeb5dcc2549582ea3257246ec6c78276651a532518674ffacf894b0d5ed36202f1e68937e55a7ab6575479516afe51386b9c66dedc1e96dc9bb515c4f06a6171d898181c3e2dc71ae90da6c9360c1e628ebc836bee087c5c042590c0c0ea8d2e674c6aabe4589c95950fc70e547faf164baf1da7a01c1fc3daf69f9580424f15b4823881547ed8a8358f4f69a697a7d2a0deb6be3c859a371694e102c55786066e713612c6d0d9ddd72e2c3aaebe6143efdf2de0664de2f7ca906f6152e4dca4a800a26ff6f7822618c01dd92d4af96fc9a71510148f996a141eb1ade8b64b6005cb8c669e941f3f51c0b95927ee5d34b56dc3a06d81f4abbed4a7e35461bef420d678bd23325c6016624b5fc30480574eafdc6ad1e75dfad47b567a13cdd6c88edd7415c61bf78cb427c1eecf19f (by decide +kernel))
         (checked 83593 782 0xcd3fbebbcaa2a427637486142ce7fef9cd9cbe07e7497bb3ecba1a744ab82306a3669f7afff9a8e10c877de4800ffaabaa50b8c1351e0233196803126627a77e5757e615bd36142300f6f537ed6de42ce5aa26612174b59e537d458a65319d4b4cd8d1d3803e918bde178dc08cd06d7ce5980b01fafc5d1ae9443eb1c70261f4d77c3bd42ed009334f7d49ca3c481f241a93879b60c9a94008f694651e9f58ad576deb42f86d93e8a13fa2a3802ac5f17bc3d4cb7fd925d71eeb8002286c57f73c56f0c0adede6679105602eb45112740b74c9ed428670c53da627ea5acab4bb1add1d937cd0d67ada4e4932e2a4e91aba931346c681f57b944be5f906513a4990b6a0dc0eff3ee0d019ec066daf0a68534b9884c46327f61be9719f248b03f16fbd726b7ba40fe9e97701be9b68dc0d0d74a7765fbbdfc5e200d1ebf0a0a8533d46adcb8addc84a3bcaf989ee3716ff6885dd12b7c53646eefc94f1b7b234709244697f072efc25eb716c56018fe6b4aec8a97d49dcf9fabab4a9d7091360896ef0e772b710890a61b392536777f206895bf71058b848804bf1e0af1220f23066c3a83f34bd04b39456f5bb1754824e68cc18cb979eef1a2363676bbbbc5b9d5a59a9de28c42d1e84f89eeea928fe3585a76a739e9773859125a786ec34636cdd098ec8621e041fbbe0f5be3bfdf4921d5f60d477b4466897ebdaa85b6764493eb643324c05fb30630fb939894ffa2f7e9f0ba75fbb148ce562db85ffc4e0a036c (by decide +kernel))))
       (merge
        (merge
         (checked 84375 781 0x7871612f803038478a93b4846296258a3a1596ea9a375347c95f542626a288a10366193ac09ee951c1043280076ae64a54023191eb8daa23e7c16e8f48e0d0a8f5cb3864ddc339967ced8edc35a9f998a7e8163477da1c2583a5db939a998a1f08f7ba7ab34d6d6be7a56ca4135c042556fc2e3281d4902641f49232f03a0fa2e8c5d7043b22b3a810fc08de15d5362e569bdf5e10252ed08f930bb4426970cb54920e0ccc0c8978cf55f4d34e0e2e4abac76f490a93cf3a189634a7c04e29be91a96fa5d5283b39da0849d7c70cb39650c381c34e2e0153d31c77de46034dec1f934e42db9a08cd799c8bd14fd7bd12a291928c6d19e2185fb34e97f3036379d730a5efe9f2a58be258e7d7f15985f48d30bdf5af65124680324d0d186615d25db177a95aa36aa0990051296c709dbf6a44ab54313ac8add2f7f45d66ae9cec54236fadc428aab5e4c0b8c701910f31fe1f9f5395e5f64a30d53a32f46f7ff2a2d4b251e8941b7b495dce1fdd3b7970f12ab2b549ca065882a748d0125c25f0e93b7f5cd96083e3a028e58ee9330b215f1dab56fb67041e22d83fbd5f82a7e49f243ea7bae0a1918a6113aa6ed494774d9bfb4f992aae6ce9b709920a7ab0d5563ce79f471ec856c6167209625fdca9dcee2fb308f7c6695cc436a10fd1acd0d0279f3309d57371853964d8564f200fe72baebda5b9b2fb9609c8095bb1ea0a6634a1a81a9371f00b81d6e454fb83856cfe29357b92fc1d7a7a010ad5c (by decide +kernel))
         (checked 85156 781 0xdd5968bf3c19ecbc798f47926b9edc07797e2c9469bbb8c44746ec9078fc23ae2fd7525365f536c8f745ed6d5e0935fc21534c361a71961cb415b9b7fa5b24f8e31ee7483658ea901ebdfae703c18e8916b404b5eb052675bb0e68088e9cc3cd9b2cbcf86567bab508086253221f0fef499db63d9f42e33900d26fdac3a711c9635b7d34f57c98b8c7feae56edfa621a0339f183d628817d341e05566ed1a9505b5d8b80110a67b84e51cadcdaf4a779ee97c531404a02d0afc34b975da4a66bea976b11665557d3bedc396bdc69f5468eee926ee6c41494166dc4559ead9880ce9582e2b078cc148f0c49d5bd71d582778575744202014fd99bea8412561b5734e1da73cd2352b1723962cd0a6715d3ac8901425a582de7a9fae777010481d5ab12685e6b183c0f947ed52077c6335635bb987f6a0b7f71867d67cfd88306d409a99a6adcccd36b80a1f36e31ae60b1472293a77831cfcc6e2c3679fc0923358f12f9e008000517df62fb1e4a1b60464c7f04df5023c08ee25407f2472e44ad008d3a67847b2c53b1f61f4affe907226c653cd58de7986f48aac68691c0e1f420633d6ba245ff8cadacb92b8223be17bf8dd21a9aa9ab99ae1e3e5a022555461530218c40c5c162aa8e66db00bf4e98ce9ef25986237436178aa9df1f71d4425165d346b4cb6debba128cdf7b7ddf889b925fda96763d994ddd431799531f831ea8ed08db6c99a59a0c9ff2e946d822d9732a11f8af48af (by decide +kernel)))
        (merge
         (checked 85937 781 0x6751731a2e63fea3fd38ecdd86c42f39da4a0d5472d7ddfd257b3524190d40f30a0242957883ee7b96a438bde97063f896a6ece9e3798a9c11d4fb8cb79c0a90577b04b9a9d8b5b7d720ecdf6d1467995cbea7b0644f3f21a49b702c448d8505aa73b515bd648440e9bbc5600248dbc0cc203af23aa4dfdf708a8f4cd389651b96252e80a72094411d2ab9081b45a1f4a762f1b2b25bb150aa6b29fd1c23f38acda8e8adfdf6cff3abb4e9235ce549508442c8b8b1f2efb67083d951ff759bf50b32b66ac01ef340f73307596966448d5b646578dfcf433e17d4b44f84bddeaa2b9cdaee1c95c1f62a2b4b4fafde6defc4c3129f2a294fce33afa1037407e3487220a246562bb39b410bdbb5580b77f26ff0f154ad3067eddf6ab3ed6a8e8e04dc59f97d28c90873a60e4f995154ba1b5789a33c49d1405f4a4f404579b84cba49b7ae9d914a7fcf1547e4804ef24a91260e96948e7ed4259e5be3e393ca0ff3d054383d2339bc0d893661767baadb0b81af61ea7736db0a32f621f3a384bc9cdad2991a0bfcb3b4d1e5780fc95e9a502ca0e8c5c83220e72dbf9f13ca5b564f21c17ef98fdbd53f40dd156f4873fdd2b5b7a15110d3aff3790f14bfcdbb0221a7c04939da688ba6fa1987c48ef8c4d07bfe469a1b7012299a0740f139826a95941fcaf985923a6cddc70f529383c4180e0cc52c274ba110a335a1db7bdc91a81a7ab82d853f742757b883032faf8972bacee99 (by decide +kernel))
         (checked 86718 782 0x70bec5b904465db40ee212805cc0d2cb77df77fbe907c6417814b2c2133ace6218de27c2f498f2e02d1c5e071ebca55a06f77cc20be23df9a4c7e3f9db5efb8e555ccc8a91904be0a8671da233cb21ebc49c5f7e831bf1a37a7bf0699255c7534b3e2cc00899772ad52135bd00e99a81eb4683c67fe331726e157a43671a65fb28b9d62f20145153fb606f21d76a0a8b329762173e2d00f1b4243687d10903133c8ead90c07e2ec86a1eb29dec00dded7690d94514ccf45454f4cb7b956bc3848f0d66448c9b1a73f809bd3ce4a3dccacb63d4438bee89d3f4bb00c2c3d506337be9545cdad2e66b775adaaadb451989bc65b143f14290d4c1d48b02119da81b2e6bddcc2a35d380bec6865996e99ee82a27eab900d1a2a105725102457e930a464a37c49a0d15b6dc034ac91bc9673f6da0c9c5d81075d5cb241a0ecd5c318f09430b95d2c9da8268631225b9328030bc487d10c0d4adf0e50f125eadd56468b4dd226857aa0fdcbe26a918445e4fd76b81589a3da15b61e7159f157ed2e2164eeeaebce174b0cf6db33d498a789eae7de9c5a1ddf02e6f55c28777016daa2f8471a0b8ae93901db33d8f239406f5914b89e02641f409a2a03794f9fac2a189132e41c3cbf1fdda9ccc0a8b3ce926a78844b48ff9c815dc34af6d072052d4f39cf209f7dda02ee1c8ed4bfaba7bcb01d137cc5451c6794322d9aa930f849c051797777e16d7efbfda9434a93dc8bce5a4e4ea8a816acb473 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 87500 781 0x29398dc76704f439eda9d2b9a155dab2e2c8185b0ef85f2db6991842a976c4cd97ab4972ac7fc749cb1ad3754d9319e4f5a601828f406d608a1992aace53058e80e041e7e8a2ae45050c2e0f2cb752405d2a5f5feb3685ab7ad07db0f702e8f85ce0e571b73bfcc03fdfeb654165cab90c68f74aeb262e57749a0d33de4484c6431cd97cc3e99b7913080055b65ae5779ce3b4c01c9eebbf99d0b5ffd6a29c6fa94e40da628dceab1cc6dd85b4ea2eb7bca2169698314df411e099e60d1e1960bf44484515443518d901bf6fa34f4839161149bd59d72d90b3084fecef942c3dc1fa4a8bff663503ec1cdafd9247130c80578de8026fc12d8d67201864e379cee7524dcb75fb5c2d84fe78b571cc1b961b8e17221aa129ccee55f9c09e61dba2cc3342fa7a87f9a1e0823300116153a9de6bad6654c031db0af9c63eb0d42f2f239806c915c6fe21da94617b03fbc24b83fda8afa0cc7d3f17dab8612029c2e3b8576d070f350b31771640db64bd078e5de6cbec4db30d2ecc7c09beaab57451f17c85abee0a5af309f43af90c1f3e023b5aa59d7e1b144b9b5470022c6498c18c16737c32a52e4e7a2cc66108440cfcbf5e168d2c88a77a764c6120bad6841078d644ba7950fc955780945929c6d453563a23d3cb8b1c02c3098b3a3824392723b2edc4aeea1fda354be3ff96b1a2bde316f8d949805bc03131d75bde4850d6f1b0aa64c84804f0a9cb7e1ce755e51908e5bb3182fca567cb5c716a269e2a3bb99eac9a09 (by decide +kernel))
         (checked 88281 781 0xb07edbe0a64b883d88abeb51286870c90ceea9eb6c57e895136cd7eb559983921f5ec4cf972b8052e3db4cf43a0de12a730f90fb325a14111ffe646cc252c2f1312d335cbddd455046df47bf86d4b1c98c840e79120a96287704db6df31bc3d75dbfc1e61b23cb92bd89dd8b016dcc4679f5ccefaff1e702c0899d030391a81091e23e8d8a03503fa4221e7b8176d3c28b768bc53123ee930ea8e2d29cca9612cac3542b3c621126d70a6e74d8de12d8aeec327cec70929520764c3f982b6616b8b78bcde18914692d6de0dabcf69eaaa47cb450bb0af37d51ab58dba01a8db367ada81c0e3ad56e79e7a1d76c2af171a47469f3c9ca0945346a34b88e1531f1b02ee008b0edd6c7f690420ca39db6510cfde802c5898de625319f6488d462213b94781ded4dcbbba963dd4e863bfd395d49d831512cce0e4f687aade525aa70ece3a3aa39dfa0a7adf9b33e22a40fa953a5462fff2df681d0cc4d2e0740a6dcc5f9c75f96196815d0a40345a10fee6e9dea931b54570b03b1e34bca63301170e10e76e3892e9bd15130e80712468d8ad17c85a9aa2ab1975d7dd73de9b61b60abfd3556cce62f49ab3f46a26e40c966bda25ac1b7e78b8d327c31ecea59040839f7eb0d6ac83f2480250435d461f09244693724f0074d3edb2489f8737a12e94d541d155d342535808e8d074ba2f817bacb68dcf0f057b2c3223f0e04d857453022e105ad5420f6af29308f98179523704857207633a2703757683d2 (by decide +kernel)))
        (merge
         (checked 89062 781 0x107e09cfea12018d7a47f1b828add4d275c6dd993baa764675a3fe119a99df220af4dca2f1d3f7fe36a795f8c4d1bd1f0187388c40fccfadc0d8950c28fcfb8ce1299b28e303f72696615685260879e26239bd4343d82938945dd964ad96166954f3667bbbc614646bd7422b97b05bd26bb429306af0d0cb04cad510ba1af433a1bab9e7aa6bd088448d3a1b9a0df9b9cb04ada4daa19a275d54bfea50bf72711971ac0975736108e1fd7bcc09547f7cc958c27845ae54ddcb4e2b85256a62af0e85bfab39a0794631ee5f0e74a04182bbdf36873ab8111a4aa9feb94d53de6fa5de58002ed59c53506da8f947cf4c4a311954b8e21adaeff0768bf72a3224388849a5d98c21ff15de418155e053e3c1e671b7968ab5b80fc71a3e401ad936ff63a30bc09f3c82ad97680111218822dde2c547ac1c5d7b66fb426a1ab5a20da8817d816c4ea551bb4d072bdee5f283dcee58e59dede0e9b5b5398f883cee73f29f4a020f164af5428c3c1101e7030f4b1dc78d12fc8755da97153d822afbe3315dd45c7bbcde964a47f1bccf80f082951e5627fc8106031d17e57ccd5c270e6b809fdb09fc93d35c096b1bbbf09f34d5148cce7cb97fc8206c03142b32a3238f6647fc1303bd8d0738e3f3fe2d0d58162aae36e8c4cb0cc1bc8503864d2a97df02e3b753773db416e83073f690b9a5bc222469d6a3a4a4ba3418c6a3c9ae7edb254bf1c (by decide +kernel))
         (checked 89843 782 0x82ef4dcce136751c4bd22a0ddbe126797228c3ab7051789675b5ddbceab42e5ca461bdd25b44e4ce044e2dc604b1dced25aca4aa7bd1c9da2c8e64d6091fcd56893d496188c4f7cef2942a9bf8e2fa763a1a6240db2e348b19cbf1655558a2b4bc8aebb6e3b777191afb4f47bf7b565018e08b213bc707b165363694ab757a4f907211720a8981be7b200b88e76166dc2186eadc60e4ae47182a212cbc5c0c4c164a24e1219853fffa55ecc1f7910d4c5951cfcbbb87c2b0ee2c9e75299b58cdcd51527bbb7ca50e178d2dd26beb95e41e7f029931a78509d00f93db55ed9224a5a80b75034f358a2868568992f94f7b807bfe5ea6f10cb8592d054fbfa8c7c12cd266e75ef36aaa6079f1685c96fbef70292de4a2d14bda002f415af6febb6b026a9cea37afeda2df7f8c75b2a27a15c8d83c192eeb3942761af4e67e96339f61f9ffa0d57e19ffd9d350a02a5bbe13a3a5e9fd546251ab3bcc2c3ad8aeaae6a5bfb4d1bb9f33fedbd9de7357903ba4df51bf88fc8e3bdc87f88c2a34db7c0c41a3638181ef4a1c3c6974bcda632fa168c36eddf07651f1732cc410136149864d1c876d915c85e0e8b9086454ac4bfa11809e8ac2652513051130c28c1035523f75f1a989e73b722984fa3d8e215e097affc5d9957a6be2eb49f44d912f676c125f64d439da4a011ca17aad2ddc840d20d8a4fcefa9edf1b4ba43e069e8574ed4dee4ddac440858012399831806d027d1e6654103c73f3726ddd76447d5007a0 (by decide +kernel))))
       (merge
        (merge
         (checked 90625 781 0x1da781666eec6eb0c4c5059c35f177b391a1c8147b9955bfe789e5c0719dbd171f1c0bb0f7e64575ade489500ad2fda5f9d822fd3b7943c28b159e79c4ed0aa7c956fc35f802809dfe4eb277dac994e84e1e6844a90d7251d8a2a7e8f1ffa7264ec05f53a4b1f48be7b45a6d6161936a5c95140d170ef4fb5b41258f76e5607be2bd6d7fc6709400963372e1f1e9cafc93aaf20471c016bf56f67109055e9717c9da7e0b25927a747d11f22df735830deb009f3c7c6e94b584c198e77a68319526ab501cf448a38006fbf138832d56def8acb9ae7535191bbdfc412673ee9aed01c2108fb7c1b9dd2ad871cd8dde815e59fb828d05c253fd24bd139f08bf87e09638325ab6fb0e0a1d9fc5e6936fe57c4b17eafdcc20c361efefb29d2624c68353101f15f7cac98a0f9df1d1919efcaa72aa1044f5552c0e305c1c0e2559fd557fd918ec91331569c076eff890ed1a9d1457fcd3304d32268d7085583b5aff4307de43ac7cfb7244e8d3580d9f584782cfc7ac2e97d442dea2496efb30db5a1aab6e49697c499ad99b896c52394bf4687c3876f3602d81a05e6814c7e464c215ddd8f8b1d253faaf630d2db3cdbc4ac3c912cc50b04b6914d28f8a0881d334e5d18d2222b678b08d8b06a606494ecdc5a68840e2c821555f7bf326360a91f609d3b517b4a4ed75ec067ba3a60be46b90f468da5c8bcee0aba0b16630ba65989e3d3b10593624002e838a43f32ea8f22565ed9c93e59022411c90 (by decide +kernel))
         (checked 91406 781 0xdf441dfe4835d342c1349a9c7cc4ed0d98adceee454b4a191414e1e82e27001c79d940aecc0e5a38c6edbf91d2f1f18f48f286ff2a695d76a6d2b0c78ffa0690caae0f6d86d16264c97060722af1b00abb97735df924b0d650001729b9bd57c08d7a09e5471a777d3422469fd4f54da7e1c08381c6359621491857b60e56b58826b7d2cae7dbd47790712d84a4b7054028405956f13add0da2a40139aa6052abdecb042b4778f684938cfe85c7eb2a66b8da5f9f46a38d78ef557c5de44301fcc0f70a1881ae0e0dd65c78ef9f13f7911f458266ef831cee5c1c839e041f46f307cef3639e55d28a3d1e20aaa66181edcb6cae17c3c6a47170e96cffef5a3bb2fd058d196c07885fd29cadba9f606346c9cb8520d25111ad5582ac4a81d92831d642bfa93472457b2de78d9a36bd0ec31c03a4ca74e54157c7d1e2f3355e242df02352a618296ddb30cbaa43deef893a3c2d80e1deaaff8a0a135dba057f7cf2f0d65a58bab25cc3c01b54fa95ae518a2c1159d50ec72d77ad8c1bfa7fddbda63fb6950bfd897b838267c2c8e1176f296da1e58083ba6fc3e637fb2c63a5f9c8830361be228a2ddd87ccf7bcadadd4575e323a8c551b2e47accda38a7ef507b6fcdada2b8390246e39de90a179ddedc51a6b44cc7fa9ab01897a3f9fffa8746ae263ed5ee9df2e1a1c8533d48eec10310e14d06e7f83a9a834d72b116b67db39578091fef309d8715140f19090db6dfa1dbf02f (by decide +kernel)))
        (merge
         (checked 92187 781 0x3bc3c14f92b2a1953298b81d6e462ebf11a2a811c47b94d6675f03d6892dd72a6832e0edfe01242d4289265f47d19150fccf13303d6843f39723a28dd64707ebecfefd1e93d0c270f976a208c3bce5c4c55ea9c634095c9b5144608ae0d920cf534dd53ea0b247f1186cddf9fdc3aaa253ef6551692b3b0cf233dbca2b8eeae70920c0031c66f65643822f52f41e2efa7fb7b860b874c0a0af6989b2afc94188672683db2335073b3abefb3e59ad15c98ce48835a18cf331851e90f9caa45015361fc27b73055e1a244e23d19e54f2f3215760b4d0c4c1a20063e7d209cc265747f044422597894dbb3c933ec5a1b2cce8e0ed0e8049cb9d7d140e73d337b65650460830d58286e91991eb80bf26ec683f011873ff382baffd3c90a3054afe8252a4264e3476903c70cfd40ad326a17b00e95754149bc4d96626e405c5f0d95fc65dee53761db394d23a10bfe3e5e9c9cb1c1a84d92f63f28e223a0750bbcd7ee75f845c4729e7bceaf760f3dc9863419daf4cbade1448e7b39a058143165907e0afb924bb6013fca272c6ef1945487c8d2616b30d8d27bb8476470f90b5f6f7e9e45063a2b3a1acb684b74c3bf048d4422e2ea0c7a37b66781ee81982363eed6a8ffa1c3066de00d160970109132f2c2752e47488fe04e5044986cb8c981fa2205b1b236296335c9fed9917c028190987dbb6b71dbde0edac536d4221a7e43f62daaaec83568ffe021071591a78dddf1 (by decide +kernel))
         (checked 92968 782 0x483e159f2277a674b10bcd425fed973d857be9204bb021a80d89d472aab6ec23864a358331215c0fb1d8be38eb3ab8e6ef8643fd4d2988f33c9159353f7c5f9236afd6c23f02d43b37ae7f337e54d4269abf4bbdfff376ce1f0d2412d1b8391106ae97fb6532690494357b2a4ed79dd9e52f783802eaf8ea9d41803170e3d7747be816e6ad6e9ade72c84586dd80202fc1ec53a314058313d5f5d998ca1b52d4f005d2c29f1bfa511da598836ce880236eb1d0e7bcbd84c649fdce701a120dd636b9ead07d78de19e4e53a56d46f11449993e85fa818354de11f73e8f7ec0a06bff78a3f5c2947e11de9a633e0fd55b7943509c54bd23f46902d581b97c0c48c8c891008b383fdff35419c00b17596272dccb1a098c28eceedabc79a5073d0fb64ce7f06bd4c79c13dd78f60f6ba944d14298121e976d413ed52445e08ee322348b9971e513c352845a7cf609c780b1ffefae6df6eaecbfe4bca9fc33fcdf381404c4661e9f9e20313bda48d5868660d52dabb27f6afd180e5b25f7407b3d23aaf6569048a638cf5bfb5829001e70a74f1608a86a3dcc94ec478dfac9bed273dea506daee73cc79435caab8bbc203ec923115d851a0e4e5f47ffe42ad0946ab7e3fbbb666cff8539deef5f6b12a4083b20925078d5743fd45f0185a89a6c19c47660ce6a5b3fd01a67cef56135d8a50c892732e0500947327081e4337dc2fe4bc18b13cd0ac2712d03b08d82636022b4c02b33329cd228482f658 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 93750 781 0xdb99bd2000764902ce055f946c274d0c416a144c003ea8ac130106a2e78d5f29d3ba8e788ef797d6859e47e50ca4e5869f9b99fcedca6c54ab66a9aaecd1b24fedc9788053fc1e03d5091c0cf50fcc5f37643a723f479bfa1a2e2aca8084ee5e61d5967059af02e046dda6d85ad2dde2a7c19999debb3e3dfa7377a7b49746dc4886b320e3ffc100057149235756a0b13db36c19783fb02c7cdc50301e32160d606bd252d4159db6c7e84cb91c295fc33c1ba8fbd3198af0d97d395801d1c715c3af6cb71befce419c7c44e7554733cf3177cfe3a972f0d4ae1b2bb3bd4e4cc733657d9d96e57975725e0a9408fd91ce00defe4933e1107966e82a87489112da91c996a2d1abaac7bd3a2f55f3465c979e86d5d995f9d34327e6d0cde24c6d91349d1852b60276911c120fa6428c4dfec2c5029e7d6aba1361e9c39fe451c9ac090a6bfa7c3c8b0bd8bcb5a4c804ffa0d93fbb7a92b3fb5f982cc83c5cb690e784cc8683b950d3ecfefb90434b2a2510d4c8b94e2a3fb3767b8101c6ec20c25fe53e565b37586e1932168a5185d67fd609ce1870a883d05090dab0dea849fe0de90955ab538fc786e8dda4d8b8b1c9ce480f571a3a98f63712e8fdd1579e7e701d671d92644b0cace228379694022f5ff536c39111ba07b5ec4381c68b4447e2a80b9265d8c9ca8aabfeb2e28ffe0df5fe38006d49a599676325d8e71b93fb2238dd455bac7f1427ab8d7b7088b6d04739ac712d189ec6500a3de81f755d126730d2b61ac574459870c961c2f108217d82e2 (by decide +kernel))
         (checked 94531 781 0x46905e1f3e7b65b6c30b6d75cd0fb1c1c8840c67bedb9c652d4cf7f2ce88be9c31a93529cf7eea98dc7df3b664558b61b162e2df92b63c2200e7a05155c808cfc2ebbc2e294e75934b5516a6c6018cfdac510fdbf6abd4391fa20d3dce7240d42f8c291d638d1202db5d47f0f4dd6bf8bae3a1c497285fe3b73f3c18334d3bccf9c5f8e793c72d389024a5cea740f92ff43258720767e77466795ce7ff2b3446fa34abe95d9a2d53342c422a337b836e30d82875e41f73dcbbdfaac181949b5c3e639eeb6abe47d99e3d968a2760458aadb6437e9735a243c726ecc5e0972cbbf6c99bf5b4f697a0b9e8eeac68c2f645b06b0b78faed317fbdb376a3c62236102f05b3f9282131e2e2c455e9cdcb428b7f3d5504976dace3fa11823591e8c570627b1b38a90c095f102c0f507b72595aca321d1e2b93f3f67fb57549e7cd1e02d0990de38568f064692d7c3e100ddb7dc2f6d3b4dc5d24e84f7f848edc7c8b1adfc39a37c35faa1fe1d965d5a8ad56d8593dd4bdde1c6979527b8976a3a03427a6272501fadaf1dc3924847a2c0990ded62ad5759a6f8fca6b432f2b171d3e372292d0c56f9ce29cee0424e8c3b08938975612acde21f1d4fc81ae29ba0edeee6ad91af0517c66c0d63f9ec20ed91cf8e0c3cd387d94e7b36c40b34c1c19092023d37a82883bdacc69714f70a3b30b85d08101c6dbd0ba8142458f3b31acd5f36a172a9f935dc357603d5561ab03f6267d824f9344133 (by decide +kernel)))
        (merge
         (checked 95312 781 0x2d4127dbdc728a6dcd27e2fba4b35392a19d2e58ae82c1481aeaf67b6241efae6be46eebe8378eedf8f0d626e8258be2cfc8593e215259746f935831430c382d36901f7b471b9a459f7729170601b3a5df5c633a9e397da03e9d607057997aacfcd9726fbc6d5d6d4604760a5db91c834126cdfa5a2e289d4e940254075adaa1d47f11f063ff2bd41910b711d428f45b8bc0695e0da8fc5c1c1b9f58746d5f903af0a5a19bc93be34f88c64f06f195433063d97ec4e8644d4f4e7b710ab191e0166b9b6b451d1bc7e8d58b62a682c219eb992055493a37f5714160e9f43fa9cc45e61e9978ebaef7f1ca759f19f539ec5bcdb1f44b831d10b26e665a00b75650951f4506e31bf27eaa8b85a6d8ab936696312c4e9980f9fc468c3fa7918376f7526954a8004c46fd1fe972c4f27508c6059e37925dc0076eb7bdf7c81227bbee98cecb462104886651089186129845f88ad3569f20b5f916c1c2b4275325a71040f14a21eddfbfcc87b66ed921810aff4b78a210a1257dfa0c063ebce3f4186c9b88d5d3713c85e346045a92279119e324a3de3c8c1df297cbec2894baec83ac1744d39a8bfb50bfe7a28b0d784abd4cb31126421398b5d88be13ac661cdee046b3a4e1ebc466ec0e9052d1168a82c75045d083357a06d940838faa92e6d884ef6d76f66b82f9d75486a22fe8e4ac3ed2a00b9299a46e49e5183981710a49a77a75c71d54de19f55a1d343cfa1480f7c9 (by decide +kernel))
         (checked 96093 782 0x15ffdcd04d4685d04f15dea579fec99943b8bd908f48cb3278c543c62a20cdba8421afc780465f88da7043fe6e711ef0604971a6147818a0570df87dffdec6193023593525dc0be9d6eded404623f0f569063d3c5e4ac5f0a36bef8ce29a2d85ed872b7db05f6ef14478b5dd3c6dffcda5b8f074097bd878d78e4d232391903af45c215268e62dca7586e587dff7f162fa4efcc3036b1ba6ad378d42da7b80ef97ba4cfdd80b171b6d842bee48bf45bcde26b4ddda5eca2087c7a95c45ae2d3ef7d5035e2534f22b1d70d807665647f6298197e7303e46e711928e5eceda2ddd132f83d2d2dcecae58787e115ea44661b458b1c0c01bc768387500de460a347f615e4427650972d2bec1667d724bd826e0de3374330f720926722f76d527cee4dbe99f6efbbd45996b76f0f7882945facf860c5316beea991c8a27c98ae797fff13a7713fb8bf753b1f8ca016a84891d570dc54d1a41120dab5bad3c5abfdd1525dc5c742bc8cbed596a6e63467dc14a8f89e21114c1202023f5ee7bb257d62cfe378f7e18c8535f0a0bc4f830e1d96dba94886c783021a5491784094d87c8e5b3fe12245218976ac2ed029f4b265d1a6abaab1c52fa2bd3e3408d1ac359dc6b18064251e2ea260ae25b6fa1b88668006de796443b1a79719c72bdd31d580e055d642e751b0324a7ccee7cdaf06f1411f79cf1eb14eeb19ce6baef691dc2559345bfa0ff2bd414af66813c9493a5664d0e4d62205118d14f3a4b30bfd60f7ab (by decide +kernel))))
       (merge
        (merge
         (checked 96875 781 0x42937798c121459f71fd591603568afb3c3cb906ccfc51317da68bd9db7f0ff708c7447d85c1f2c956e62c32a089b0963d4de0738c3b116add24cec0139fe4dc2ac6df34cc43975b67eecdbde5e7e7bd3b0b2f763bf772d340776917e1989e3e35a760b74db715d5e3ee7c207c3cbad28897270aa83aed3cfda7debacb113a5ce9987de33bf344fa22e2e866aba49a5d1ffa8f26501e4c109a664fe0bf1eee6bbbda0e8e5b90c9fe842e598eae6a0b6236248d6e00d9d4839d20716bb32dfe6c526a904e2a6cac6f4a91cee45e8aa3ea8f289f0e5c092d62c7a394c0e0897506a3dd051729364f68c2571be0b426d2664576686039ff8a1be09f814606a15c6dad199e10e56ab2490075160e34d156132b0919dbf10dcb4a17219c3f05c378396a8f540a52edb0ebeb39753f4aef1427d6c4ee864462082fbb322f15d2f8a6fb51adbc1b120126abbe7a2a2cbe19c7ff9a8e2e38e3aaf9f3abd1249ec29891abfbdcc3823cfd7cc5c0759636ffce527b5a69008ec17f80fa1364413da58c893b18145ace8a7cc92aee57864d818303c0539497b1c3fe8776cb3fc94ac3e6aee96d5d61f10d823f35779c82724fe53c58bfbbf3380990550553d212d3cb342ddff0ec2c596240a9af1b3b6b8bf714110f8ccba8cf6302965cba03ab7becbd52073b330a5dc5f2774a3ec8d834769a79767d244291bf5ffb63b970dfe5173b8e7776394db5508815f3e2f5773deabafbd116e4ff8acfb774963a29419ddbb441454 (by decide +kernel))
         (checked 97656 781 0x11dbd62467cd2d722bf32fcf24010e2f167f5f7c3b2aba1694a558f7ffe16fd756fea9481714803e46cc17a925a9a666f30a572f81ffb0bc603f58b795d0172a30ffa03f772a0d5454cef2eeb6fe7c83519b487aab131e39d989b767a94291cf3dce7df748de582f6a0851a4eb96777557d425a76766f73d4573dd6394d07bb110c8ffb1c54ab13b095cdf62be3fc2ea3f28828c3048e2b9a139e1abfe273e70667e61551b28dbb8a725f7c701f6e6800ee6526649f3dfcce569bff077f11bd9a9c337c89f0c584b5497cc6904b041949725879e89a6b6a62ab0a595aafcb34d3292d7cc8913f9bf7cf470131770b5ba2eaded2781893f9d61bb0b1cfdf046662ea867e4da6a7331450c13d0949f794c5081f0fd84b6ca26532379987cf506964cc6e91cc325ac1d9da81973d99d490378afe0589fb3720aa9ea311890d1c4692dedb9967bfa1dca4b49888e8f9857e66d6538d75c2833e41b9d920f0b686590b51b78f3e8ad687088e207434f0db2593bcd12c3943aa5a7fc42a05eaf8ad438bf837714c8bb1e3dac73aa3cd1baa7765994bdb9c3c4ae544efe03d97badeac840f3bd07c6f2d76718e8853979f0ab21de64d49f38db64705fff6f672c1b1917361f9c3d8f938d6c6ffd57b99f5cf8d6318aef1aed5aa5cc930f2827f88df892de1073c4122b9290037c39f45b1c7ec11e31f589f451d437b1a38508fa7eab9386d9267b9fd68d49d5dc4d3b9d5ae2e1890c17e06e74a35 (by decide +kernel)))
        (merge
         (checked 98437 781 0x5097e6b5a4ba9ce9bcbd9ffc1119e81771548c6f08c25462749c07c966fb511e113342162a34c7f2026ba3abaa653b5a0b010e2ed979dc5f7f86e171febbaa3132def806cf5b671d5000ed5b07b1788ee0711c16ffc098acbe45e097368efd9be6408829f542e75668607be4529cb516aa5adf53d5e1f407c42f2530cca143c35ba4f8c6d21384658d43ee0304ed0f336c42eca6ae081767dccfe6e898792cb5af054222f6109c8e7590ade1db084e5b8188a11601846a810c7c494b559bff182e0225888dcaa55cd16d653f3ed8776a30e763eec6ad1c8f42b6bb3d5f1f3714e2ddb879c136afb774616754d6f9cd6084c5d89cebef9ba10708eddcc92f8c338b0c2f89ff87d9e8a0d73b2088e7391be649109c91772ee85c3859aea184e95f786f2f3ba9270b1a0172cde098521de5bcf94586d8b0be23aa128056a3eb12fd26122eb2b11689a87240aa0a25f07599c69c85c512e298bde9d511ce32e29e6fde60a29c75cffc6563b51b02a2f70ce8c619f0d1c14bb28985edc1c26f2421b5d55a41cb707385911a9b9793517736a03d90a92071b39a641b0ec838557a7c4bb968a2731b4cf75abdf9fa6914d50dd0023519c057650b0ebd57edd43733fba8efee9859cb3eb7278c32f88a1b4a87bc66263b322525b27b7528ac5379f8330a12ac3e578a375885f24eda518fc1a83423ab10d5e4d312f5db46cf3a6c69b9d5ac3037f51a9cad5fceec0f9ebdfacbcbdf61007379e5ef4db28305b2f15baa (by decide +kernel))
         (checked 99218 782 0x44bce55ed0524656178fea2261a0a3af535373528196ef9d2015cb1db7acf4a9a7828464f347483aae4c46cba89caad04a88fbd9d6b787817a882e5b12d6c37d386c2be4937caaee39694cb4fb08e8b60b454556c42b12ab39c4923485d38bcb5a76fb3370b54c8330647e7ae83264cd36d65898bf7b5ea41322a5b80f8d41aa45b9b34c429b9b70da6b9f5d3f4c3ab5a26ceff2ede17b5f503cbba25d10658c9d7595b756567702923b40149bfa78b5aaa285f862784a0eb649d8dd8b2e1cf36642963886813422c7db4935c79383e17ec792a798e19756a86802bf4bd0049d81732ba037c0e331aec39e6f48d67cacc149abb5cae1f0e7bdb6445c1635f9a18fd9c1fa1752ebbbc9c4947d049de15ce38dbd86454462994eec36812e36fa9e2f854be0e1960fdc7b12f9b6ff2e4236b3f8dfa090c1dfa7fdc45b3c4ec37ca6c6c45b8a981c0e3f6cee9d7614bd276336d30bcbb3c00d074624d130e21668189d500d90b3a0171c5a24fa62de688f6e7db6f0780cd6663d43044077c1ebff1b3f56147aaaeea6b826a73f2859d1084e333da4131a6c5ac2d73774a84684c11a7df0c5561c4a5a9447ea0ef11aad00cbd256451729a3cecfc5344e34f56fb254e2becd4a62bf2f4a7f104dfed5795657b522ef56816be0b1ee3a692281010d68d721b4f00bb81355c5ed9dfc930b0e3589ed295612ad4abb484c98ae553a18d61a736ed9b299b12d2945c779a71602f3604801ef9ad62329d182026ca8cc8700 (by decide +kernel)))))))))
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 100000 781 0x2a309fe71a8aa2662c76ae91058d612779359b413e2e20c1e027a3752d323942828f990a0c1e84b70a691654bf7adab1132cae3ca0cc31b7e3958ff1197611099d4ce0af0b4bb8af43c4de95a99aa847d35080b232566354886dffc36234e726a6d4ef74688bd77c61adfe399135d5c66d4fe42ef3573ff034ef4317d70234249cb56c073d232227e6cd156750c52dbf25b12433a6036603f94fc4a7db1f8baaba2c65b77466a032965a3e4b5d5a0a958925482a4892c3409520cb2942608a73fd6b8c559246f91015259339be65018a092edb0af70d1de2da7a3bc8debe23ac28b2747ea3c065a42fe0ed555a9c188ff482aa3e4cc8c74cc329d0faa884edf37615126c54c36a7dad1f33d1219be7b0e5cda04a1267d96ba77d3f648b14b5697c4fc9f662e326b996a135ee78d8328fe7b83a099e021d4f96e5bfe8ea70c23733372d19d65bd0be42f94307a58a187a83210dd2584618bf3280857c72a99fffd705f30da0f0784061a9e8aa28a71a0707aeafc1a5d79816fc908a06e1d031286e081459c9dacbb7d27e7b8b429e2ad0cae9d2bf631c9c7725cde1b5a4fdfe4d7116c155eef3e140c0047e0ebaf94fcb1dd0edef58461972c17ca07a8d526a9451f1f601edd6f1f1b930b3c5ab78e590072dabbad3a2d7324ac55e21f223ad2826eb23b4ec3a0d0862f24ddb1048ba28ceaf64c783a86c2eb11a60186868cf45a0957a3b66d65f5a657eea0174ddcb2ff6d31a11f18cd7bd72279cb2ad91d6ee (by decide +kernel))
         (checked 100781 781 0x37778e506adb32e653642273b5d0ec12d3564cc8a342e46fb08a9c16683c7aebeda5e851dbf27724245d31a77eef3f2766edf996481ffe0b321d86217cf158124e87d432cc1d730220bc4db9f9050275ec4a2b0f1575369178433570bf19bf10da29aeb11ff2050d19d58aac6c1d411b27d4ed9a10a6485a7d98e3136efe85561bc329e112b5e3527d13445a051dfad4755edf7db84a538c4cd18f98a03e49cf35f1d4ec1d33e1ea619c2264afdcf7dfa6c858d148a2994be9915acb0e14dee29a2b07ff137ecd9b1ed2ae6095df944a1ee6bade84ed85d8858f67d119da8e8f635f8c55a3aa1b6a4f991f75c32158fa70fbbbbdd4a12fd7394eadfef7ee3daac9831cdd637a729677f36192d48261a983674ff4b0b9f372e827e7fd3744dd80188b6aa08d2554fd55a1523cb2f4e7aa00cd762057922e76b4e3f75ef1f73a685cdd6ad8909f4ec941e246fefea24b3539a6cefc384d99e66609060b90749fea15e466651928656d309390c1166e3e5fbb27277e4346a64347f7a8fb007ca4dae6694ae346e9f9e4f194b1a0f422e47ba69e024346f3085374f61f72becfad77abf3a27c55ae4420fd7fb30b8f560a076c50b761426abdbad5d5411434696bc72568182b5fcec84b49d640c87fa5b8c6b80f9ae3332539a479abf6d6a38998de90e73315933df26a24e4c60187988e23f017eda774ca7bfa21293254fbaa649e2e68c9c48a75ffd3d13d9f7569ad16652329a4b91c4d319a355c7b51cd7d75f2e237a54404f1535 (by decide +kernel)))
        (merge
         (checked 101562 781 0xb2dc570efac739dedcd9c093417483d55df47f8113c2beb3cd6279f2643667fca490ea074501bee09259ee8fb363135165efe0ba74c42b87875deac3929fa4b0e58ebe12abfcb2a62d03ffc441b61b0152373c863f6198b2e37a2b3d9304de11246303c06b612a8479aab93e0f0ea69057744e0915c938d4bed2746111bd4e6bbf34fb66b25445c7b03c27929b4333a1600fb76ea392c8e776ee0bb84bc6eb37363d9d5d9a16362fbdfa8b77296f41504824238009909ce898b74e49bbc355d92e90d6bca65d5330e8850a86c9003c477dd4c7894dc6955484f12917dd4c700766ce2a7b24ffb985397ba65fd3eb105f1b3a4414b9dd01b9e6a2d3c85a1870950f6ffee3392bb4c8266c4c89a74c5808887fc0dbf8eafcffd572562963fb45768e5fcfd8a62014450c35f6afdae8a07374a9d40724426aa667de4409eb55dbf2699a063600ef253023821202e1ca6b41b48c585d54e88db5c36c0780d7ecfd91b3b297fe61bcd23bdd1e70173458cf6981565ab381c8532588f59f63660ae5f8d5c24b01043ca487882214d9afe200bf81156ab515f7b77b88ebf430b7ce2dc6540e478838856183923e4a431996eec8ec7f279577ce8a7b32cdc303c9986341fe06114886e9bc9131744942c9a45188dc2d53099eeb65fa3043fadcc6c96ce9e8ca1ef9d597f88338ecdfc2371aeb0820f1e54594b59716a04d325739d1b181bf07d1d4f17d4a9f099619422d7a19 (by decide +kernel))
         (checked 102343 782 0x145a83271341b3a93f1d66a6b9f8fc43d4b3014ba9eadd467dcb278fc80c3ab9b7e88f36ae1fa7e22cd3369913133e5ab33ada77e65428028f2af45fce674026af52f0572466896c2ff2dcbd97de84cd68c3b9abf55c6740b0599907c8d8047aa7cf1a7aed52236f9f4f1876d74a346a92265f3ae2ae4703b02c32b8b89b48de6881b48bf8cf54f971232dd022c2a3536ba157f6884dde3e956767186dce7adfc8f99c4433da3c017c006f5bef0e4e415b2be677c32e719ac5a0ebefde3d189c4d45d8e23613ac34853b91c7c4f0b283938afbd614d2ee71c14969e57857aadd7006c0b41d4ca4751204a745b76cee43fa7bbe58b6d22eb838cca9a3acf63d1c8888be044d8bac25c4b33114586a751e546eb51204a6092e647b47c9753f0976b7c04b7a359ad9fac5b95614fd44057c50a9b190e25c6ac956208c401848b4e4cadc44c9f0c62c8a0979eb84ef3589c561f24c051ece363f21d7d1bb496a858eb688c1794d2d878a9c4b3db4a1a3412fbd1cd768ad5317a3500a36cf81393cd4a6d79876a7684e2985cc2280b35700f015f3d225a2897357e64f0bd0f9067c2eee542d9639f11e9da3dc0d4bf002870c9ac0014cb189a0c739a37adf8d4779b167f7db9ad21ad805a0e205ea1bdb6f8a6658cf6228b443042046ae18aa6b189d9c986a65ec440727ef90546db70b81127ce634045b2818440ea60aeba7dab448dca92173805b8064510f2ee92219a2b681b0d9491cb2f019aac0227cf081041e8e7d3180e03a8fdf7bbc125fc3593 (by decide +kernel))))
       (merge
        (merge
         (checked 103125 781 0x2847fd16d4d96daf64ad66500a9d995e7d1ccd2e8d9b35a9cb9177726f6ff524891f568556047dbb7b8030a8acfef11ec932dc93eff064b9cb0d42a761eff07979ba834f6b90d1a069ec64743711754a5f71fa9c70c6e50f8a8fbaa654635981660634772cb722caeb2acb28395cd6b331de41c1df10049193c6d6cebbf3009ce5b2186341dea0349c5de13f1ac119821e5f95b956f6a7db924f130b32c7d81e26568e556bfe1485430f81318932a6cebdc22bdf1d8727072904e6cf65c5a82c6398a6d3321fb727417701440e2ee4e13610cbfac30273dc37625d5b6bfe1174d0ab4b8519ce68424f2830a0eb24cc580f9450477093f876f20fb0339de18ed27efcdcf4cad1959dd9fae704e841704403b3bc201e8954348385448f631c7a846ec37d810df135020fe2ab3238223927e441494556a6514923e32521d6c182b6368c5ea2c3cd2c751f89d5d19484e2de8e59579f8539ab7e5091e87823417242923813a905d59f4c6f294a45e82cbea7085381a59ce7cd3d836c91974579eea8ff20856c6cc08f77a4f14a21633f6574593a21ba6264668311d6a96887bbbc35f69303a067b9eb0d8e34450331e2fe2f33b0b3bb14c352e06b795fd22b5ca3435a5d189881bff9855b9992f5a16ed6c1f751db4fec653a2b1d2fdbd6ea48596eca34f2e8b607cf9e677bc07c76bd4a1e24c6b45257ae28588578297877c6bc08ff68be6d4346ef3a68642a5dc40284ad25dfbeeedff202a1c2a9eb1169e07c2d7e44dbb2498f93fa6eba545da62 (by decide +kernel))
         (checked 103906 781 0x915236c5967d2c2e0c74350605ca6ff0cbc169bb048fc91f25e488dda17472d42c2dc96e9694a3d77c1c849cd58271c65ecf69aa02ed9262dc326b7addc1942112d8631241afedc6ef1fba4609c223438379dd2f2741a9bcaa4e315a5ded39010cdeebb128e18d57e2b49de9c38e914320ee78a48e9aa015258da5c8f3c9f261bd7375e2965b6249b487a82587c64368eddafc81a38b5c15f4e51f38729418c5ed0d9e3fe555054185095cbd3b98ea6e79e9b77a366e8da750ffd4685bbb422f3205b3d30703787e1a44310b364f58d4a0d4c215f3d0512af2f0907486b65b1d6beebf475ef46e6a8a8f3907d95ae9cd884e3fa2a369456ae97d6709667c1600c657a88aa167ee61cac2934f0bf1840c9b211a73c57f689d6709b3f371d9b374637c3f071762dd95cebf32c02d32b7a74177570289fd50627cfdfb0c873c883ba699b44ebce3f6f5036b8b41d2ae1997a1be7744542a4064b6e67370234e869b9ff143b36fd4dc44e2817f1d35692bc1d6832f8692fccd82cafe9f276d60b1ee50e9a06501251f8a4346b93ed906cd2befe7b873f10cee19aa118c091926b29a5501c35553a196bd9c415f259a72376979d8809675331c8ac613b4d94f0b46d56a62ad7711db7596f49893558112c52cd110adbb23672fb26c64be0fde2916140cb1719965ed23222b4208263176d23d6863f33a080775c10ec34cb7bdac7452e5512c36034fd59d9100f44ebf1da8af48c73f27172c7b0c149fc03 (by decide +kernel)))
        (merge
         (checked 104687 781 0x1ad8378856be6cd99462b7de12ab118094aade33eb579c72f637b38aec46e07adba6574c551a1803d78c45d44b80c71a639192e85bc937d7d724d06a23daa08412732e9e81c66ac67228df759d823873e6836f56265a50165fc9e5e7aa0f33a7663ace4b07ff041b5e18105264e4a56873346c52c99e5c7cdaa94a3cd507427dfff4fab35177dd714386de9471a4e60550b38de72fa5d459ace834711a1fdd6accd8057537152ba7d050f2add51e5d48828025dc6c16a9674825354afb4421e0514c5cd7af86fd10e0651fbfd2725a6bf223ea1394c042646da54ab56230b4f32cd0ebf230ae0a57f3b6575a2a9a3d58e94e8d066bf2f5f200b2c0bd87cd9595a4fdf05fbe2a65181fc043d3aeeab86c09c77021cee9950791f2e71b607c0d775409d0c8fb1d64e29cf4c3d0247a543cebce615fafa24337f43d31634c54fe2ec9c273b8d90a8b79c478ba03660244e8954fd07abf8d439e47f626d112c1b14060de71e579f3b6a1bbbde327fcab874eb85f8cf934d82455d9028e94b02764f35fa384e5d17984e152f1f6bff1117d837b7361fe82e9051b80f4f3bfaee83352b20fded48fda3958158210fc0ad0838ab3c81b391b4a8a875edd8c2d4196ade1bcc4bb888932721be1788eeaf6dcddd9cc6143659a9eb225dbed52a8fa6a5f8368244b52df52f28433fbbeb43cee9022c7ca6d375c9c85411d59ae72302bb2bbdff92b2b5d689d7eac757b7e83a1d2f1dc249209fc7f9ff4a97b04fe4ed4ddb663d5357c342f7b5a14 (by decide +kernel))
         (checked 105468 782 0x7a4ba8dd91edb0cbd2ffee769e0e6067a5a4f44edfb9931eecf4aac0d94e2126a66c1fbf375fb6bdf5e1c52be6eaa762a9bb75275f959842cce064cc09b3f8dff89f1c0f0eca2f8f62c52ce6d1fe00e1aa2cfb856a44282f9aa491efa828c6a54272d4daca270e7083d1e0e1b0481d8e8a5bf80a031009fedb02bf228d5e351f767f120a519982121888fc40ca064f28fe860c93125634c10cbc196d7c376ca21ab554300f34beeda3dd87534254d991c77ac19223d8290f2af48b35710f08050c2028482b98b2b782f3b193de73d175d3526451f024824ed31963adb9dd5e52a1a53675e8987efa33d32ff7fb23d5b0b6d4c103eb5bca93dce031b285c6c9c7d4a034cadffe762242e4d399d7cccd6e1d8e04fc64341f5416a365ff672372622c459fb356450668a801f0005c8bf5f1dabcb8c9b3df1afc8e0f1e4263ee5003cefb365b03e5aab434cc22c0c36f0e8d462e1cbc0eb06a482da5d376b46e1f65948cdb96915fee90be3da4397cb91ed1ce0cd1d35340902f5966934e3aacd5d569b9f373ca30b1e246503f3ceea8ecaf45655f78134213bbd5a9e85572502db4424a8015fea83ae973f3d33e4a54e69a856a0c78ee9e509c577bcc7e82487ebe042dd369fee0169f6c13101e0f49536a414464b7868f6844d213a9052c10ae2c8ce87eb8c8d4f6d66989269697764026669cd6573ec037d9e711aa9ac734a7e3d515579beed9eb8e9285ac74fda47c17404d6af47600c22c7c003e5b96c39 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 106250 781 0x1f1d9af58f0c93989da9bf1b82c46f767ff5c9c28240e662039e6bdf3c79eeaf3a7d1b2fbe1832050a09a415bc67ded07b354210aced2f7207911082b58b4435a3ee3b24f76c1e6adbf295d9c7b3347d9bd0f533a0a65c5979b1262d7eb0338ac80a31b702abd0ac0b5dc0e088c2c8ecb44fc6ccce25be00011a6c4d9820a9e2c0ebc042a189be20ec629c5d38c171e6c3f4b7822a8033a455f066268519c9bfb499aa58311ba8ea6a64c7aac43a8bfd5ddc96030dd36fd9ab5c52bb647154092d1f03aae04b13ee3877dabddca4494eca1f66022e7647d046cd210a3a80ec3b7e161554f0fd80f0d64df2bd56a1de5ff7c7de8243cc43900238e7a742fb4494e95afd6424ab78ce58191923dd9afef906068a936a5def34942c70c2bd15b199123d2a077e7ba37497a6afa1c5db2ce553f100a42299b35a68f5834e5aab015dad1f3401bc2313c4b010815fa457bdecb62b82c72d8204b8f573c17fc81a56472f5e7daab1244466cf51fdb7ccd44892df8cc5a5a07430a0d188bc9b280480965c98fa0f57c2f430e6651f8875af6488227c62922be96a6fdad77644403145e0ec6c572af2449221312cfee8095734121ec43e4b5883ddba6d5f8b93440906966c0a34647c95df9d95ee3caaa172d592b4101fb39019eedd19b07b0c58b25f66a2c237c9044a3fa1443d940e19e9db6abfe4f870f26bb5ed9c36bba75ae4bb0e7beb59a0a6d8a909f776789fb79af82436abcd50e9bf3a46ac7c4a74f6cf817737d547c (by decide +kernel))
         (checked 107031 781 0x5ad0c04994c69cc51f699682f9e19c71af592b667d34c99ebf82e367c80b3d8c97589c7c5d57376ec2d4da5f3da2eb06a6eafae034887473acb477a03be4f837c24b19930b0ffd909746eb6ffe5732901d59b5008c332026d0edbf4f8a65646e1e8c304802d3308477125558bae7f08cf5af9c1c75feddd7e33813c3cb933f4798c4e5ad0b3155da6f2037c77f0a8da5ed0f35057ae7cb5ce900a91ecd75963b19a5952a9c800438810cf97bf0bccd6b5b1e3d76381c4c429073616fcbeebf4d8a8189e1e99ccde70f151e7c1f41ba3d93ba6f6960f2ce9745efb84af5a55af9d534cf39e99796988ffb862e52baa40b7df053e549dca03f8f1d74ae0a292afe7c96dd968e20c6ac86423866f2563ad6e0e9947da5e6889d60cdcc017321f8b61583f221d36d37d270d95e181319d9bf673a103c053ac4bf8b43490b694a4076fa42dc36da3461a5486659838899cdb8c31d6eb4682c1fc25378ddf9710d3688f3d41a2673ea9ca19894cfc13dc75cc5eb78503f71aa58cc08a40f1e28fef2a6e1832a177a7c7d9305da303457e55f13022d269b8d72a8044388e66fc046b67ee9c87950a0b02e65e66f022fa1e1410d91753f6697f28a93906d7ebd64b8de5aeaa253e1ba3b686ddc11b086536bc25004f5c4cc517f3e1404083dae462a354f6c797188eb0cd85b36688f37247ca584e428b19fd8eedd8e35a2f29528520cf07eda401ee4895cc2c5b1bcf84e95fe32fe990b87fd3ec39170e3478cf9d349ed48aea7a17dbc1a9654622ec13ca94 (by decide +kernel)))
        (merge
         (checked 107812 781 0x1b273329e4553c1637cf000eea780f62c5996554d2e6ce7926dd7d8a999fa4ca6e7e9456e4baa21f70faf3a63f9397f46a8c64c0eeeac4f85cee4e58d7b584b65f38cd42d4b4ed752d017335d43fc26614590676957c5c0adf833cab7b84f45e226ccdf7ec7407f4dab293d605b7865abc5d817bd0a5a1610ffecf4f41c593815caeddcd685b73ba614b4b5e9ea394f3f1136d40ad781c7c5e0d4a0043a5e31bf1fb19a1379c54ba3d89854cdd6cb66b0f4cd0dfbd1acac580a8f1a35ffb20b2ec6a5341927f82a717301c2e213ffbb0ed716f0a44b76c2f8419173d776d99a98c6da2fb3a2237db36a81327e94eefe44afe74ccb63bce18b73bf8b8d75cb51508cd01be611e66ec855b4ebfdd7331f89c0800cb345756ccba9eebe38017972b9bfb5107c2345f5891d4b1c72b804d48f41b789d532a66ef2d208b6313500e2cdbc5c69caf1b7c1a377f12d5c53e562a38985cb552d4cd4b4d2aad4f42d0c846581cecdfba457acc6a913a9ead279e55f208f59b25c655d3967c29dd1455de6aeb35f4c431ed64c54da8851b3c0258a3b8537e56082b861fa49cf631cd91d95065c7c29a55ea755564d86b05d5c3673da1b5537e8b196611759d49c71c12900609615fc55be69156d971588c278f4620f0a70c023439dbf5c2b22c49f160e8b5b34afa21b28b13165d370477fa321188c98f89cc7bd7f5858b28b52a21e0e42eac6b91a9a98d38de4068faf0fdcd622fecb3b1de1b855076ea0239f94722bde14e12bf0ad5 (by decide +kernel))
         (checked 108593 782 0x1533067886f2df7c707003caf1406a212a722a424551cc02141afcd5ec0a0afae8d62af14fc7311879cc8dcba231f8c62d894c500d9ba367e40812e1348a6408b65561d8d111dac34677499356108d24b8147c7b098405b970e0652a359fe0a4e2a6fb5527ffceb62349484bda1c04bc6ac2f25097b921a7e0f78b884f1287032af368dacc8d4bded70a78b94f9575f857b154ab35fba6074eaf82f38abac7b0ad1467c8a16e5907ae1f1365ee89a21f756862ab94280d65b411f23d3523418384b158fccfc9c194b79d599166570776274801b1cf3936dc94b1931c082300a621612812efd0d2715e9e3e0ed2ca0f9eaedfc2baaaebdf6d1e826e2b1ea878e805061bbc26b9c5ca9aaaecfb820696cca5e5cd8bc7ce8aa20b92e240eb9240876a4f97912b9ffeabfba6f3f15f5b4c77c59bd063198a5675039a60b636741938174d5400c15aec79b8ebf78d23d66acdb310c91ac6c68107106b49355113e90e7df1c97eb88ef141a82b55994602048ac3e87fa2224fccce7e444d70e63a9f4175eb2f4a4cf1987197828619cbaa39f60acb521ea1f6c890870f5b46cf816a520f59f0736ae8d44806260108f45ce452dfb13aa81e7b883d786192c4515296f66c66153482ed89d508a867f5d873508ad52d0c407a11eb9ca7786231b22f1fd743b9a821b855b0e36ce1d5968274b1458f3f06b1b1a87270232664cd016e25b4238bc1bd656f6b1f0e5ebac65c771b3a706db2255e5034a60092 (by decide +kernel))))
       (merge
        (merge
         (checked 109375 781 0x4e08b697703e6590f828530ccbf9ee6215b15b7df82c61908479774e873d8c0adf745896ea7d425071e7a493c35ebff6a5d0e305440966689488e65f67fe8790beb073c458096d817d40f28f1d6f85c2588c98e18ee65a6b1eebf7297d9c88f678c9d836be3d256fac834031cbdcf98123b51a3060e6f3e22980b1bd7f92e0a4e994cf81b7356bf06d7e92171da76c6178810ed01d917b9bf750b9950d11605281faad10bf85ea1b613556e940f29110874fae27dc9a1926856431f4c3eab4b036aa0e9b0c9a65a9021f7cde482ce5f28fd774f59d680c6be136544d07c7a0057b9b3a416a7aa906be44738a2733d35be4fc303fd5829729e7d1568d7bfb3acca94c1cb0b7e9cf4bd110be587ee46b8efd1356d09c06f8915860f832cefd4bb58160b2fbe796bf9bef4255417b3317323e7d0410387a80a750055e2319c9783f06643fc65144de5beb2490890262633a0a118a6d3f11abb1f84e38ef691457a6776938c51a889aacb8477aa56080111d441a9de8b633d13332b8837b05e9bf84c92f22dfbe83b3dae012b30b599555d7bff90fcc15cb74ea62c73a4f030a4748ad2615a5fca23dd6316c29979521d1e296fad0e7a2e52036df7c898f4587d12df2ea25ab6c3eb6a614f4cf673a5175182dde3d31d9707a29c3d3d6bda8cc7f1463e28f13dd0c5140b7d4c2b62c7a0a2a494fd15d6d0b52bfdf9bab911a641efa8f62549cfe8d178e392dc8ac5cdc76a1ee06ef260cf9562ccff16a331e33553703a413cd73f2dbf59b771 (by decide +kernel))
         (checked 110156 781 0x17fec4161822ac1cf0b9457f552dd3b4adb5390e837c362b60e30e95b9992b20b6130be7378028ebc1fff04eeb846352e1894d4a23b2b6a3af9a8052f534784c97f2589580936110e601f51fa40fb31fed2e87f70a5f0e3caeead69610be933046c2f1621b9fb33f8a025ad2f734bd3c889058cb4d456f4de8707cfec3f58f6a02344559ee961e20057cac1a5042b66da41ad539ecea3284fcc320adf42c3f99557b475ba295ea63e94a10058bb5acec1a727f6dba1039b3bf788136063097b1c6bfb304248474416ee929b2a166e7ebffce73ab287fb9c24bef0b2e88aaa448424847bb8a1081238ee45e903c6ff1698a58a1212fa2533ff6cb7ac7210e4caa33f8f16a657bef57e063969444cddb3d0fde0075145ec88b7602e6dd3c94f631cb24d62faf89100683a7909e42ea0d803889255709b6c5aadc484d0c175b57ea433d285f0bf15770b8c2c60312ea1ba269982fd05ea67d2737f4a484ee0bf1ba41b0dda61439b6c77285847295008971eef9f0df9a151f85babb032c1a706df2566864d80373774712792dcc96611230949905b6537bf37e6c88ea3fdc7de169d5bfddfef5d620f1f0b499781760092e9df9318136bf87e68a38395be82642a5cfd69e6a4495628f17e32d609a1dfc78682019ab2ac2ff3bdcfe08344d3b83368322db65ee2695be32c29f4a1cb2c4299dee7c33a08026edbdf2fcccbee78800029e3ef725fb4eba04199ae11407ced1424ae06e406aa82d6b32aada6f6a84 (by decide +kernel)))
        (merge
         (checked 110937 781 0x8d4ca6a936901d9a0d8d24e2b5504d0a4e70b6099a095f731e1fd3e1753eaa4451984027b3def771519f1ec77b002c817d9313a28f1173fc8f6375feabdae1acf75168ebcdad0e0f6d656c274e0eb4f846201dae95536f8c6a4c551a5600dd94e21dc00a0691899bdeee4a9b0cfad423b0bf525def484ca1f4821feeb713fba6c514f6b1d3243612cc0803e376348ddb1ff484b2b46094ec813da12f8aab1d7f7771f721dcd63f7a65ef110bfaae3b5c11e6cf2a17cee0445ddd2df1b989d64f8d9b4547e1ffc2a019f7b58fb3ba686a926a6e9220b03c895a691a5258673bd626e9477b875b4d0f939e1001fc799279b6fe1d1d5204245ec23c32abe8fdb93688d037a457ed44696d6331a514ed68ad2bdbdfd9fe5b73114dc0c077298c7e422e6cbac4f02fb160a21617abe2781d19c17af133c0162b3b49b85e4564b408464c77d4a3e348869e6cf757f5f6f50a48ef479589e1865a042e3b9afca3b64bc8122c1b20425e14c56e4ecccb72bc6e2a0bea54d127e36b1457d183ff261aeae980d1f884646230ceac52c059281524dfb842f80d6fd0ab5ee0dcd4b3939b91a466c5afb158cad0fb30edd7ff1b7c4b6719c853eb4cb28001da93a27ceff38cdad7af53747f899980bc2bcc2eaa77ac39099bcd94049ff05c3fb22af30883b5a63171a16f8c1ea0a83c9a9a441e3a5da22c9df6a02d0b8a44eba9e8ca73eb663f4a1735165e6daa8793f13c7aee8eab4a86a43b9d0f611712bb44a61ee8a6e7481a063bd5330d364b4abfb75fe (by decide +kernel))
         (checked 111718 782 0x53e918d9a00e254b19d49538a83b1b62b81b19aba6b66f198f74d02c4bf723d68316fe2e886d6e9c83a2ec60d88b7354ac94d4984af90a576a2ab8402de381f6db1ef58abc134ae333b1774c8445e986a00bd5e69ab76b73c613c22c306899578105d5a161c169b939c60e11b6302814ff962d75ade4f8741999669d2070118b89958c377ecb9099cb345601c99f5730ce930d962aba75cbd8fa23f525c7ae109c60dd9d016aab9b25cd1a8b9e741b279d28c3f20a749ec81cafd61f9c6b2bf0ccd414a102a4805e9f0b5477eb894f670618abe5ae831031e22864a5ad1ef1a1671c6e40a69048fb9398b872ba6b0a7fbaeda01890e43750a5653467a14238cb26269a7cc0f39a388790837c03273bf38e11836df2eac205cc5aef4068dddc5f3273131bd7be122136f9fe5cc12dd342810d966b6a54ece6b12589f0c51970601f4534c2c9c1f322cba5456fd53cdff7aa97ee3bc2d5d5c8b08fef39398d67c650f39a688afd7a38c8bebf2b72518008a2888dba0d04f7ce61c3b948bb524bc0297aef457eaf4a33e9ce4d9887bc89c077b6e8b09c65e35370bae10b20c6e82bdcd09e957a3685eec22fa2c3acba2e273eac5e7004ee1ef972437229af6baa145fc5192b1f73d20f415f8a794fe2488f81da3e3c2c477be58db25cc6f7ab3ac179ab75fc3c85de6769057f05b35a2f5ebe9efea49c9b6cb96657d5c9f04145c5c05d2256926bac17fefba78a59db59ee2a6c8e7ef214d266ec139a502786b112fee92a068c6001f13c31ae188060 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 112500 781 0x18b577894f0194cdb8a3eeb505643a20c1bacef57c7587eb82b7ae46fb9693194fc1fae6bf19d6c2ca90bfbf53c55e200455e57e78174eb811207224817893df96042b7782ccd6c466773c54e628b9458f65516cc5843687629afe66880f68580db53f9de56df761506137f9294714a9f94a7c2ece9c8db18f6a4558785b98c53fd6db120971780ea3c3e41951023a4f1a158c37498ede10bb7be05b9cab3b9170a3d9d6124399e57c0cd661dcd060271d8f9a07e7e8ee8e4f16b46a090def7a20a2d0f47de0b3e6fa0c40f4a1591c6e8e7364d6606cb2e91939a642c0ac14306b874fe20dbf5147e5366b838390fe073019dbbbe65b161d3028814bf4d6b5c9e05cf67affd2fd8644c306caa1bcfec6ad0247fd4034d9ebc2c5d3a95812af8eaffa3c8d656f8129d44c677d5f17e08b3c7478f9a1c7bd69ad19fd1a466a17c19bd2cfc0f6a89634fd50dcbaf76b69c3812e94b749cac4ed4c2b4bb328e057d6f093e3e2143abd88341187066f3275792a8c0c8fbc998e006d19cc04fb2540592c014055ec1236e930cfc4c10a7af235b21b3be6e86dac5034a8085de3ed2326cf8af10251c375230e5b2f64299dfd28000d30367ab4af3a53d3405c93f80b96ab56837d118a6ef50c5dad2e5c637525dd631722c45533c230ccccf4ec4b169333a2f7ddad4fd9e9b39bc7a38f112826f22af75678cad2e6fee91aacd436dd2e3ecd862b4441b48bd06603a8f8395cc608c09ee25cc7db28f95a376d506867f (by decide +kernel))
         (checked 113281 781 0xc50b4a1ec3d6c89f3adcfd43e7aaf1ebe3efe5e281ceff0c8b8c2c18b7a30224f75aa6e8b0aae884dc7dcaa4f35fb648fd4af13059653a671c13882c1cde76f160d8d6fcb5f77192c0503562f20d4ee763be663672f210e295d9176c3ac3b69089306f0bb2f9adc0bb4bc2819b87249a42e5aea79792d81c0d68f255b3514821d9941c2b0d6b2c751d750bd238697f111c60ecdfe27992562cb9b076de0c7d166ee8002d5e27fe26d11d96a268c7db75d1b8ef9d3ef24c39af1e2d1340cce1d27ebf2be9b2d72ff2331f19359b1bdceeff7ce0b001b6ded158adbcdff079430e559dafaad6f495d417ebe4248148a28bac33073c21fb4f39871949b76fbb75a8af0a854191e71922ecdf63b538e708e0a39b23fd6080cb4c028de2fee4391de2d63fecc75f6eb49b85881121e95e514c7584b8c7f5df0358049776d4b0386a543e2c655f57106a1bf7273d4025021e6173a3c38a528d6fd6c5f8d2703445c87f578740aa51c426f5c91898117bde9d0d15dbd0bc89d83154d677e78fb3d814ae276d5bf675bd1ca15386d9062499830a79514b45dbd481b908e3bd5bfaa45c675bdf09311be6685b7ce346c27ce19bd203312b4be5a678caf0cb6cc0513f73c04d029cf9cd20b33cbc1f977aa78d52069c9e907d56b1c416bb7090dca33994a9c37328a1e7e993fdabb69bec986b6374ffc917c27d2039c00f6742aeaa60ae39c85a9006eb7a92e85b1298dd72d4e14c9454aaafdc1ebfc3ef2e62d0f05cc6e0b5e3314008076ec501d7dfae5b (by decide +kernel)))
        (merge
         (checked 114062 781 0xde11b829b6a223584e9627a973264f145ac3331e2427c77aa7d72ee6386190d026e2c9ba514df2e2efd9be85d43c92909f0d9d497129365f158f0e4bf1ca2dcd685cedb34dbbeeec069c0cf5ed5dfc84bccccb7cb38722e41df0a138ae90df23ff105b2b0dc07f68ff80965984d7258e8195ce16485dfd5d6961502e5b001407229341e65d91e607ee61e3c276d6c038162861f43d9d19ad1831a2dd800f924776e254bf04db7e19661aa0290a56838e0bbcd788ce64a4740b5d59d4cc44d38860a12780e36e7b357209b23283b96a45c64d7255952529588fef2731705ba7b387aaed2926f7985f42638d1210090c48571ee48005426ac214a51bce8c4119939910b949eb2a49e65f9ec938bbbab21d590c38d7f9e818cf7f604fb6ef13244590ca5a8bfebed58c3b40fc8ea87fe2bbc0faa41037c5df333eabebb22faeb3c43a92ef7aa67a4d580bf14c8785522fe3f1efb05420769fbb1828d0442c4476ab3f03bcbc1b65f3eadbc49bfc74a646e52bb26973c82d1c302060db25d5505fa82617aa477b32259472a7a0d62873e5f31c06c4b568adce16b3209922f1af5437c1ea30d0f620e7e46dedd5c59cf798d3c342bad20d638dbbf5379f917c1b1dfcb0062af5fb0db28d908c6b55a1e812dd907638b6e78f4f270d8b51573d29aad1205fb37b831b7a87aa96667447930cbae1a0a419c4dad3eb94e6209ea552b7139ada124b3615ffea9696373e794451f2231c6553f846c1c0ef8d2f1c037ff86780e80a5468f19d8b2f1316f2ae5a2e793d02774 (by decide +kernel))
         (checked 114843 782 0x2444648f4d83f324994716c62b3b442dae66e6f61ad4abbbaefb93edaf6875bf067e4d08f0c63480d305d37ff10ac26db4d633e74c3460fede45128eb23fe893e57770cab2c5e2b787242e949e9aca8caa8076ffd4b9cb2628a8e5b35142fc9355ab8630bc504c15fe3a449095119183ff048534cb3208d7c9d8b6f69cd28d4584fb2c32ff0a568265fbfde4412af12aa53d97e88a0a7987a7a30c8632b4ddf9b2c1dabee13f6d5860ceeacf2f2d28b2699140070095dfc04c706e83d360ef84bcede7f1450e0b565379f945a43f0d1429c400872339e1328fecd8c6e8ac704465d82331c3adee6ca099eb0749f90bf3569aa615ef3a09c35f9e3b3398d7feff8ec6a434c3f53d9d2d6de9fb786713862a8dba3bb0cfbafe2a14529fed5c33be6f059328e6e56ce6e7b9d1d32f9484ffe512d4ab8eb5386689daebe0d501d1c5362b43a18f069272d2bde6415764218207dfbb0ca33c23ec164bff4ff54491524809f3ac27b426a3d1882bd69c057bcc9f70e7806b4ea6736821c98fbacbcbdeaaf208115924e54e9ef46533203f23a0bf49cddc115d7d19cd5ae5d124a8aea92a38fa3866d4929e11ce4eb203c1d4db443a958c4ce6d19d7049a9029fa3aec799adca48280425e25cc173f0a3028aead5f076b248a4e460612093c181b3afb892ff7e7986cbd6d342d7a0f94cbca26b767f7b18ee7058aad626cbce84a9354cf48df9ba9db038ea7f06d5fb943a1a11ee3e21cac2b176bd69049d0928bb8682317ccdda5d6b49170d17bca8 (by decide +kernel))))
       (merge
        (merge
         (checked 115625 781 0x13fd873b7849ebe3c77d3ea620088e5d55e2a296b7e9234d7829f46f726a0025f3cc3a03807064785e55aaaf5e7cd72607ce0bb31a88b8c51aefdce3f3b2becaaa213edadb7a817db3f4bd0dd2745dab488eabf96e1e10d77e9210726a93bd69485eaef1c903058e8f0edd677923dada591b4e936c73b773eeaae247af8f6f2fad7f17304ff58b8398f83dcbb54a47662213dff01a424b5df4f07762c9b7118a879d08442ee4cea9701967943065756f611e280369db2a97dd04617c9124050a88e5f04933b8969610daca24b04d91c5a0acceebedab0780ee868d2c4f288ac38ddedae12fed25d8cd3171a201c72c8515a54c364b2018f5f992bbfd4957df306420cbd38ed6dca948e290733e305fcff5e75d75973a6cc7f3ae21a088a8f0a94c2f5e63e0476623a6fae5e7d100ddf2cd4fd318014011b649e206604c65efb6c6d09e98502926d3b0016baa16b1e29be026265e6cf44d49b3ad286dbd2bf4d33f4167eac736850dee45e6a9781fa491df34bcdbf98a2fcb4633c93ece185ef9016fb0b4632cbcdacaab181b3220ee8465d2f1996cb28264e4141229d14305a5d3276f009b4579fc03815581b933a8ad2363f68172bfb2575101e914406f32a5e9b81809e600118219e8d87cdba4b245f672c21fa7e1e47af623a82c4abe336cb54214024bf9a8ed965a7a7a15221087ba8062578811b897b1f529117cdc3dd2edc18dde6094d6d08c616ba9c12b778c2cc0d5b3efdf2de1df91955945a72814fa3272c241c01a36a30bca3cf911b38c (by decide +kernel))
         (checked 116406 781 0x693f1a4368433cc7da358ce39d3aa881d058ae7d511a976f02f74bfb020b0bf14886e0fcd8d65f92abc8e04cefb9eb9d0c934792835b0f7eb3a3abe49301c2b19655a394d34282b8efb570f5a7cc520b933f52754b5fe75936e98de515fcac578a3844f35d44bb4f7a8393bdde43fe3f0cdd7849cf8dbc50a546a6f7882424adf60c618d4469d9d1456ffa69916d79b7d7e44ab6f6c7c3d7c95db877f42646655a18fd05f35e97123f6b39d64c9665681097837076ac9760d988436b6831a5ff1cb7d3987cc792889072e35c7e22e98b3aeb20cfd7479faec73442bfabbb768feba8c98ea9e31cc56829a3451db218c884203110b55d9a2ac56c3bec7855fbe00e620653ab5f40ff25c0040a19b68a3e8b29d3ae7d82097dd0b2d914d638403164f00b83b3d0edde2377587be3303e061cdcfbfb3b9f2b7353cae58cd3849127a1fe2d8f12ab930dacd12a9d28035f27139258a5b8bb7082138fd4c2ee9be615730042a5bfc63d27e8bad7e6ebc97aeb16627039d0101e408a95ab949d62be1ad8f63039a9135ea7f8a4b48bd96c25f606d135933e3f4760580856370883167a6d34c62a142236296cc43ceec1cd6a037029354e86b9262d8d8b5400957ba5c1fe61f6b23c88dd0a9e05314da0c91b3e55ff3950a7e84bb6e19a18f99909d8185f7104e5cba36d66413b340afb6329bf231e2dc724cf33f8c64bdef116472d61473abf100470c12acf890d6da26c8a368656fba4f7b9392fea2e4d10ad36d300cff5bf7e2ddc (by decide +kernel)))
        (merge
         (checked 117187 781 0x1b2736e8f59075a7981f04d1cb1e7cb7653ea15fbca1d356dca0c172a172a52524752dc69f9ecc692c9ece3a554ca29ddfeb6439007e466782d2a014f63a53f9a76fd1ae508a1a11eed46833cd8f594d039caab7359105c7e456adce9628cf389e6e9f6e9933979675f9cb630152e59ee88c9aaf0630af57b55817abc5e4a1da7303c855865d458ee3c855a13a0ac6f69615032d106e76486046ea7dc4fb317677c9443bff5ec3be917a8455f26e37d2c604d0a83349fff33a272d8ef7889640146036ae225b048e6fbf7dd432496cf39fbba0fc54f84b0d3fe8d1f74bc7fe8983d0a0da0457faabd0370f6ebbc3b7df1c637c69c6c42824b4c9f88b6b7c69a1e6b2537fe1e1c243da2b8e0e63dd1e8e884d742fee90b48788d722a2bef23c4b82429e5cebee935c1555f8089917d398d61c80173eb7b18f40845fc3f2db5560b47f247fad2d8f3920f45650ec2701827cd37cdd639bcb073d197000304e3af200e7b469104b5e2c9613dc1cad165add3ecc61725204136bd391bf564b4a604573e762c387f76d35a85ec72541dda6ffc3beb133bdd9937e41ce5e2e6a08c6dd9fea860b017ea48a1700aad9d59ed2ac5d2d6f3d51f72b66d8e563437110599276ebf4b7101357cee8329269aeb0345f691f46c54f08c7bbc3797c5eb8b3cd6249950eb316f0216bba1b8dd9f5cef71cb626de376b6cd994cdec983189e05a2c936d3cc5fe0a781922933ddba0811d7558cd1b07e77fefde87fbaffe9008494a4cda98c4472d490fd1997bb8 (by decide +kernel))
         (checked 117968 782 0x3491bdf995b0a6da978ddbc8b1f63cd2c1288c486b93c5cd2e42060f79f858995ce3222703cd8e4f4d217f61c6d89ef70365dfde99eedf9c0d481f026a424a62d46ce3cafc012b8afa8bf62f78fe18ee3738e5f976161aadc02c3710f38c53b4b9631eef8d749a57d9017f1efb856a4bbc5f8370bfc92227732c86447d243214cd59a78b9585835877b90354a8d9576351e6345eb289c56f374a681af555eae7e866f75498c9e15daeb980ffa92b706927177ebe44935b392f8d13b18eb959194511d0160f07048a4c51c225928000f775a74409851c709b6b28aaa40910861b22cd220ffdca0e6449a6125b1189cb5e7ab836ac0aaaba94135725e15ec9cdfc475a3dfc13a4476e24e67d32dfa05524a9f04b94ca985cc31dc89512071075ace33314767ef414702f95a6a41db3087b31359c900c5f1c7675e0a13f19a7b05bd1dce9be40fe9ae9aae8d905f5dbe8cf43f74ea097024e914d46b32fd384fc2f9859d002c24585990ad09bec969893248389da70130a1af44f178515b326a204c00efb7120be87c2c2e2342e057e1125042d88391c43234aeb967769e1cc50743ca0e9670905ac88b5e7553737acd3f431c6d0fd93c7afcfec9cd2f501e50c8262ed1d44e8df1ed69619f5167ed4ed4e05f0b40f4e08f6b03bca7524c57c12755c5794dc3f586f3d24681a588237ffdab244d0fd28f73cc1e36b910a255748243bdf026fe104e5df9be7ca191ef1a2ff5ef3b8f35029de796d64c410869a3fa499e2dce6 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 118750 781 0x7f5db6d6b45f9a8575c070b6d500533c7ad8ff155d8245492780ba8e2fbec79aa5827daf4cde5377c7e1d301b0881f9a26a0a44d5c1ba6821c605e8e56bfbe3e1eb18d1ceb7561750100b451f42e851378658da7f249067ff0eb05d5a82b70084e250f4306a76e84f0b6774b4bab617548a1e36a9717d7641bf58514daf581eaa7a26babd6c2c99c94663e440414698d4b2eb68854d6e56cce5d9b26e8768efc292749f37cf605a47fd9275edc0d4f8baa360577375c2eaa4f8b7cf76a3fc229fb83d7f65c3f50384fc0933bd673d8d43754df39911541547b3b79508482f188bb0ae4c72d681a8d8197d9f956dd42b471e9131699df80023123063cc89175feab340bafa3e9bbfe17716239662b438e6ce3ea3f2cb8414ff587e94155bfdfa9281d59708e80f86475043b9242d3341821b965b337130c076770e98b43c7e23c187494c4234fb03a5c09f82ba96cdc0bc42c7a5f7cb2793955eb49e8445f9f0583c2781b3c97fcc83b9e98e1ab0b8e974048a06544ed1315e8a83ce9e57358d6ffb4e1926eb6fd9610d3f53384d84a54f92a8b480535d8dd82125b685957ed4841a2cdd31f0717ad8a5db17a8ed505b604394b82f412bdb2c73da1b226ea24f5fdfbf30aedd91b4c75e4351488317bb2d400a3d8b25f57d9b2c17c853a26fac3b0b161ce653f695eb61efe98c03e3d895419f826f64d8990734932d6ee9065e45a3e4b005046b02e5f2507f5d8b1b5298299a02e05359a621f142eca2237f455870dc8f3407770a0065c5ea7fd4491164 (by decide +kernel))
         (checked 119531 781 0x30022b6194330585ca1c2c45d936808d519f14f4130f2e0cd18e2da49b6c1403bf1d5a1f2f1d3f70de4653ed0006f553dd2123754675eb9b0f8a9c0c90c5c8116818baec070b45e4194c53ebcdea6699e7d000c585d09309aad6be62f153c3acd41a38345a383b48d1f7e1de0fa2b9d0773679a569534ca13315d2547dae6e705f89b82cc39033304f1ed86b2685585ea92325a33ddc5d510c0a8ac11a3104b43036438df86de195bbdc4f7dd68d2c99de126958e0b04cf24157ac0a24ff8fe561253cbcec8136e9122e25c28334bb5673db85857c30add92f5d4837d95cd3d2800290f543350631b9cc24c03f4153df81c6178186e957ebfdced4e94fca22a257e4aaf9a78b027d3fa0e12645b8eb1b91c270f8012d09d22730870162401003fcf396215f133b7ce5243f15cc5867852b1943279dafe1a77382589570df56e2412ae74fecb11cfa32147686e920090fa52e2dba9aae0edf68eab3225ee3325e3d6d4c90fc826e43bda5755a3e26048b435f006d09bafe95b2455be45dac2c9bec01f9aa9d3d3a23ef383e3a71028bfd30cc99a9f5ee73f22b0e6a84dbb0b23b595e4f6bd5d047d2e47f109afe756c8d7c5f90ff94dfc84d688757a7e910912e1e44e8988e5c88c5a423187b5588a2e0b71b388e8fcd74146e706704eb9117ca06a2a86f792d67c0ca7adfabf135a3fba1ed469c4154a29f1bf09a54eb5c9f985c0af1871b1ad0a02366761af40f27ce858cf0be2e6699c4b322a92cbaeaf94eb315816c3fd1aeb6db (by decide +kernel)))
        (merge
         (checked 120312 781 0x274e36e7eaf6698095004e70733105e9ab7c32d6e5ab01bda5a425b927951f927cc68a5bc7017d0b58b39af22ff366a74ab2c62a75a5038918385d42dae62e1d39a0d707e457fdf561c84bec6d4b65c435c363bcdb44d4bad1252c4504b0c957465150d92f82bbae0fd0d53fb4fd4c8b18fb2e4924dbbab1318528cc528ced90a38098347f173a3e33f4d89e1e141c99c4f4eea0f8f46cb33c7ecfa7728ad69db6b88f01c6122b01c3e45c8d0c7b02e47275f9a57f930c8158f589fa993ce06cb5b0506861a9a6f6dd94d2b8122069aff4d1e3b3a5f1806f00fdee26c0bb83dbeeed85a758fdcac74c608cec915e6723fdade6787fad50165ebd76ed271e28b0ed073d7a290e9af80f64d74029ccdc1a5b3a629545636773dd3015736fc302db235e45912d403ebce273f04a5d4a76fd5de75847355e0c8beccef3041d30e2d5f5fe7d360820c47e98c6f9ff6c3325ae402ec0fe34fc37a7af68539fc76dd1afd6f4ca7d597b494c32726f1abc1996ad2e071e3e0ef04844c28e734289b36edbc9b3c7fdce8ec5b871209c48a615d1a6cc9c1a7335ede43375997684a76585e07a10f6aa1cca8d38c66f9ed7d654609de07b7ed8c82eea74f89ada872f1a2e13119e95a32698d3e8d60beb317c6cdbf9160acbf80cc04b5e6c9ff65d03a3b020b633f581564f5688c768fddf8009377a1567e45ac5abdb1b33956a0b07066753cfff3c361317e9a5538267020e8d87abeb7e07251ba0f349c78 (by decide +kernel))
         (checked 121093 782 0xd3fdc67e61351d48b8cc93b80b0f6d684f136a7cbcd7ae257407f99b04de3d9fa9911c9b18195242b060c6de1803dc0fc1956cba540b744347881da55651eae305f495f86bd1110df497ec220c6cfc6a6a1cd7a996991df548586f804dff07a00816437f5cfa4f7fc15042e9db43d74f27ea734647ffc46a54760ee83c300e44d865be6fa9ed13678f7f4714370c249b912d2322a87c8c4dcb504d97d88f077ded6c114ec8ab13aafe596f31601c5be60f16d1f1cfa915ceecc5d15c3409393abbc56d512ffb3d7b1cf5bf2def8e45f0f3a58549478fe664b0bb4c8c0a7c9f9e63d9d056dc454449fcf55afe6469991776b47d0add0e4c0e3ee97677a8de87f59d6b49c6329295ce36f879deaac067a568b196485b38e20d7bbf0785616acf5bc2a3c724ed9dd88321bba39408f64238ae9511e629bc680616354153145436ed3357308641dd743aa8a6504ce9d743839b9a581b608a13f1d09809e75515b29ea53168489f140e2355648ed9d8e1f6d7ba983b062f08e3a722cb3fd2710db226ebd0cee6b35f1543166cd32e03683ec4d8d298f1a024471ac2b11ef6e8b04afb210600c59692c13f89e4cdbb7c62af614b7de0553d98c6af237cde6e825dc4abb35968b3619f25213773ecddeb750f33d5858c62bc6840eecf5e293c7ad796f57f18b065b7bb1c9a6a7e38cac54218d7220595b8e0998c8ce088a9b5881db8e15219a83dd88873548d9e1c2b671ee4f07164fa4073822ab7976f530c1edcc4aa8c985d14c128acc9c65e0af5 (by decide +kernel))))
       (merge
        (merge
         (checked 121875 781 0x141af7745477a0a1d09d59098111501e00a88cd8039df43657bc4cdc08581f9fabaeb427c3e506f5025d03c26fb4e2a4d236fab600e06c680bdaa9358bdeba677babbd0a5cefa02d75532c85da23f855d5650f2c1c0d31150f40457a4b1f0e983b1f8739b9d496688f0ecf0adcaae1e0e684b8c0fa3224339cc43d52379cd65595260ee3dca47c3ec3de01a6a995cf6af18eb1ae4d63b9d9801cb887482d861e8900b44b41c3537dc5d307d9f1cbc018fb79594e6067b353dddfa46076ccc19c14931615fd78cd64653c2bcd3904d8d4f1c2dcba2b810b3a97a7ed2e21d494a6f698adbddf3d71bb7236126d9784a55aaaabae80f57f3414b98735ba804d3202b27847e92017ba7224e012e722a90fd0b4e95298893d240dca4c688bb73fda8e03b42b56c6dfbc77eb248c303b37e49b48329936abd414e71ef052cd351201eb2cec5cbae64bebac62335728d89837a6140cdd3a5eb08b1df57ac5dd9f84d076ad5f6bdc75178bd564b4d295759529e0e63cd888c5ffbc4ead500219cf07bebb7d83ec6632bb6259aa7cf844a1ef1a4fa9662be536c736b9ea1caa7e55fde6071bb253841cfd2288df6678cc92389e8b5bb8f1d00956a149076e00683ad3997ec7c96d006b1ac739f255a9f78f8ddc7217cc7a1017daeb18e978f527077527d07e2375c37f56b602142d305f0024359f9820bc71fda0ad29737f2f8f0f873135c72ebefba1cd1ac8c749f89f31f7461bb2c1cffaacac93bcee471d0d4c33e939ecfddbe602c7f78945 (by decide +kernel))
         (checked 122656 781 0x7164a19ee649b4f8f8353bdac769475d33125287d8167492bdabaf311d467158470d9ac44d44488f472ca7afaa3762723105cb0029051d47acbb8b429fc4ac068101ffc4ee856dd3bd5ddaaca6c1a6a2189b4bc0221bd0eab0a7d8fd600fdb7a1e19d99f07e0b035728ad4f80711b8d42594a16aa92bdcf3b35b02178bb2161c01b329b4b98ec04d53f1f36db7dddae0f945b568692710fbbef1bf3034c3732696836e6429cf8eaba67c332f15c902fd822f96021740e668339e5502ce7b28b8b94dbb8e9ace4a95d423ed656c250217df0fd849af48ec418b6cdaceef3b865878affbaebf595e7965db93067e410ec507c5a81115b89539b47e7bd4a0e822b164393051fd235da6855575c23cd129092bf6a1d66fd9da666ebeb61f38e93c568b7d302714e471329f394668ec764c06d4653bf6b80644e2b9e0bb753d3dbf90d767b4fb259540309247bf487ca1773c5b2d2fcf81d3d74cb25120515afada787bb8b33ce70f5749e522cccadcdf6ef6d536d5d4c0931b25e46dd8d7a6837138a1d8d01636dab32f400547f7713908a5c63fb981b62a69c95f595becbd546f972948af95ab801fb9ce61d1314aa16196e11be323a775da4e1785701f1c4742ec269e1583d8c4e73ca0fd8c3561fd1a75c943936604d4b4a8012774dae63717c64c53443141037e22a4c2a4a28705443c2639e4165e039b65dfd8a6dd7d8ef3c2a8daae2b7b5456fb28e81888be5bcbefa46203cd6ab5b3ebb56810d5a3803c6134edaa2af8ec7b05e0 (by decide +kernel)))
        (merge
         (checked 123437 781 0x568b558e47df20f62a0c57605148e5798dbbc04423129f94193950130a0bb4fe37a76a0be3bdc59bde3d565a922aaae5e798ae1f0a875e0981d19d86518bae026c8cf140dcbf6798a8effaeb159ca75e4535db3d87b8dbde6f45d3f318a6cb57269c739dfe9cd3acbc7a2d3cc06d6cafa51400048f96cf0d58d5e054394ef63fc8a45afe8dfaab06b896bb9a6b34acc3a7a6a60dbfbb1d8d515bdf01b4cefc45fe12a57829319993cce7c939e8338f397f924adf19c6d626998ac2ea38027de39696f53dc230e977579047e8abc4870548493fec98dcfb2c8cb11b450bd6eaba1bc9985fc27f4c9e9a91faffd754a940e7648b75d72c0c8555962052aa5cc86cf35e160e4b77c919b6755c28a1b2ea157d8a36303000609f4e87c3a4b5c48f857465c0f21bf3f516af024dc1d1cf9aaaa624b19771eee5f352b68296dc2db864ac1b87562ffb72762356e1f3e3fcffaed526a0ff2409cc9bbdecbbe3d1b4627f9552dcee1ec6812a147c5702b6c13249b25a46a1ac013d538118df7b715b7a6c956f2649990f684361906f0b320a6ca2426066d423bb3a6acd349c69a30a3c1a92ce352bc6c4e999010141a752bf9b14a19e7dfc24a8d404a8d9a9141867d6034235824e8cf979adaae71d44ceeb7265c9cff4dfaed51c686fcd64f9521a67b4ee86b8baf7750308efaf0c4686fcf33fac288f189f9cc0cbdb61152b7258aad26733f0956460c104f86cbe8f95d21355bc0aa52a472624c8452af4d58876b5fa9a06935c7c30c095389acf2cdc (by decide +kernel))
         (checked 124218 782 0x52913bfaaa9604827462b852b426df850c6c5e62d9e643eacbbc5810ed079b24bc72bd7f7108cdd6b16fbebd72a15e96d859f4a6c12d4ecac8228730607081ea7383ee17338eba7db38d7ee39d7c2ae4e2e6938bda4f721ef17d38d6166132b384e3d3bb94a328ac827710537df52715b46c3094cb1110dcfdc89bb14899902915d83d1c3b8fb1ae2bd42ed11615bba150cb0cea74dd3566d639ee8ba85a9805d71e6841ff8bb0d4be461d4e796b834975db88ae63ee3283741d6b2733c89ded71bee9c33e03070bc78163a54784d28d2fc47e678ca2f15dbd878416236782613314b5eb28f3cf9aa7a16ff7ca2b2e4185afe71d8a6c492f01e767273d7b7a124d203860659913a39f068ab6975adaf8d9cd08bff8d72b41302cc04c5c011f0f421efb6aa08256d9f59a4a9c48e4c5ba8ceb65afe1fa302a30dce9284bbdf14de66b58d849cc48d85ed63c904133a0999dbb6bd988b11b39a0e05393ba4e6f2c03c7e60c1fcf3f2e5b0deeab9c77915017b5030c5292cd8569acbc760be4a11c748d81be6612ecd5b800df5184262b60ef7bf60aa626dba1e140b0ae8e519ca23f2a473946c4d136c4e2f0b98a9cd9134bc0febaab2675f294a13a9ccb0ca417fac1e0cffc15b73bda81be29d4ac999a3dbf313467ad0a71d76ff83669519c4ec479e59360974f2d976b0c71ae2d0e6cd4f4142fda899b613975cadf52c1abe0477b9046344d7940cf83a054760ff00285520fe36d68d64f1391f35718d7fba4cb451fadde3777c5de0b7be3f6693f50498064 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 125000 781 0x112d25dcbdd1a9489af1aff21d876291da89fab639f3cce0090471bc368bec9a6f56d5700e1f4ba9cac0fe75e2e81607248c37b1feaf556df13bcc07fa37c79b912f27d359caf4a286a8f145e5fd202293ad4994fd1d9661de6786b814030028eb09dfce5d2d892b22826a82c4c9469c65e6ed0f8efd0341a2c1652a39eaa627f681e2de7d49f8464e981920900cbb160b508009600f310a12555d9070f31a4f73616e1523c9da137ea04a8dcf09715220657e2978abbaab5e1e5da8a240ee94bb8cd722c542d34b70c7ff0b2af7e5876f189ce5d623e505fc62494d3b2a3d69c41261e4331c366fad96896a1d5179b4a475913ec7375066cfd6fee69e59d18cab41abb94fa39c3af4e48060918911abf05bd6f3ac58704ac0a49757ff6301da62b4867fd156b58abe5a7bd4a357de9408c114bd9da811cdada95f9b249979b269693973024946fcdbdfdf55ee5f39cd0706bf85335e6f4b2b4476aac27f5b70213c2512864fffe2a21730ba8dceb083c09c6310cf3191ccb59d9d0a6a86aa233e6fa94916418e08ad2478556f78c52fabd168cd2ee7e6c0e7300648c5e37362be3b3a1b66e8af0453e8d4ebedb50b6e8b10c2bba4340f724777462b09915000632a0a6d644a9ea20c86c04b07a3c91532afb84393ad4397527f9d267cbe695ef1328dadddf56a61f9d5744d25b576456cddac6dc046f4d9a3c3bda84c68bd2c2852e1973bd6780cff61b4bec2813ad004cb211a257060a8501926c1e (by decide +kernel))
         (checked 125781 781 0x524cad36649016c20544222a073fb372ddd217482c0822b7862ba0cfbfb58eea58c395edb0d7b1b5a8740c67c5e5391c08fd1ac0e35c84c0ef69df68dd2d59e9da0b0f1d9100558eaab32fd6cd31fc37dbb50dc3dd27777b819580505fb8e14ad21407b2daad2b7dc61221e4f7761f7f0fe2a8c0235bf91d0ae0cef704792c75815aa7ac49d47e2db22937411c062a48faa20c8c0680c2a93f18e38667aa3bbdb0f3fc799ab6bff023fc7623277343cb55cf5d9116eb89f5fa76e73e9f25f82ee2f3a7dda62a409aff571b4d48b48b9cf1be09d5ca8507fa6ac6eb7e1872e305a8463e001a572fdc47b39994ad823eb84919e513b15c37513d0048855754fb0aeb705a95fd9ed4125fb1fb5651bf2cb30320d026649e0e702095fc22a286d1fd124811a2546a9121a5333f68b9d5053ac212eaa5e79448130d2804cf1efdc427228560e6a6f73e5981e5d9b3beb4187d7079824a5073c092bb67ee9b58452b0d1b01048f77e9151cb4dee42870758b04c624faea261dbc4cc3bf1277c562892ac2c98668515a08ac99851e4bc590b11aff73c211c3f3c5d1123b5c26424e74a3f2fbcc9236cf81953b0b4c66bbf1f9445b09674cf9d682e3ecca2a0e5c61e56444c7804ca24795232b0d23d382602369469a3802e3b7a1798e0401015af24dedef2da1639a98ab280c69094a767c853b8fc867f6557811731bb4a27044cbb0a33193c6b56e4046f4c9ae1500c201cc1ca34283c0e7f360fa73f0639dba674e52112687a95cadf1ee194cc47cf2 (by decide +kernel)))
        (merge
         (checked 126562 781 0x14ffc2238356bc78852282f676254413b978680e6240ef8d4d634203c724e66da5ac4c21e939897a1869106dc8abd4b4030465ccd52ee946e96c3e508f7c9d0aa7e768dedbe83a288eaed589a3ac1575e85565cd6d789e209315bc5b19ee6ca6953a2ee40658ab78baf74ac072307e691ccb61ec96ea4bd540b1949a7850d15a418c95dc488927b4c52f0a649d86a91559f48fab47bbfebca6cbc36ea21768a2f3abdbd463729f9f13d64d15b504d3716230387e31a344d6d8e0290b0f419c2fdf48a852c19dbd57801274e22d3e62b0429a3a496c39c90ebf958a74f59a03a1afef46680d2c43576d336e7f8198b534a258701ece5bf166fbae998aaa6f14db2c7dfcb7163e427e843965346af652b166c857a5865968651f33df5cb341e833518a9b332d9129fde2836dead78a2b45184f78436bc6003eca273e1117a00ea47d4a66bff3a102cc6e5d9e1cf18b40f2f684b11c02c8254b8676e999ac00c4846d4bf350a57f1d40acff45b38dd46c31eab516336981d7b6e0395f65d063ea8b8350b28b758f99947017a2ac85d640e12cf193cc3a39eeccb16978e7d203feb7da116a6875c5f46a15b56571391582c7041e50f780727a2d1f6c04c3bddfffc139acb51789165cfb9f35a96b14b908e4f2fa37d1c9c3c4b11349919a049fc055390cf7334dd2ed3c65b19e5811185cfda46e87d99fa7019e89f8310cc9eb1049af6309ac40f3aaacc684f7e3e03ef144551a9e7aa1efa6104300b23b3794249f885e744ab2be9a60a6f64 (by decide +kernel))
         (checked 127343 782 0x246ea95ce719c810e90e9ba3d3c10b33c9d009317c0cb69d9a2f1caaad8872282fd7819054ad918cae4f6c631a4e1dd66725422a9cfa137cde6758cd959f9b9940a19e9e1e3c7487e8d8e388ff18daeeb6a5d61d598534eb59dba8b9555ce5d452b43e077e00ebb51d3002b3eaa06d08422b6a12b063ad982263e55cac1310caca02ac9a4ecd864fe743cb184e53d74ce1d763957dedbe94d4e224226df1de28f572e02968d39c0878622878fdda25d5047f4d0d1e66a6d52a9ceab025050e2f4eb2648614852569585e10ed5b51665c535cf01f9d0748afa2f91b5c28136ea3b66650283792196daef23ecc09f146ea2168f2626f1c5db80b4efc26e3eff534b18998f961bfbd295aba8c94f95215de06caf864b1098a184a3d92104fb60ce720c428084d38d2c488342a712ada70e4290513dda5d07bb48531d258b2bb0476027d67412cde04c65033447138c9184780c2c489b2ceb021b0bdbb2b7ccd96bf251b4818c71e636c0a72362ebaab9e22642ddba358330592c8a5473a65842d3ec4e01f01df0ff9248b8d9b42a456f0b72e4519e260eedf38a56bbf72253351f024d80c7e391f3be9b0f16a3836d8935197afddc2fec1326c50493338b0f80504629ee6069c6bdb688ff7a167d1c682c972d2fb99c4f80fd6d2b4c4ff299de20c0fe512a24daa2648082e54eaa8f4f0e87208bef42c122f54a119b44ad309f732dda9bcd6b6d313047efa941e5f8a5433a76ea00d6f749fe999da1084811a77d300dfb8c55c7190 (by decide +kernel))))
       (merge
        (merge
         (checked 128125 781 0x33cd9f5afd73f9a4399fbba04c421f8c7ed3019c9fe5ad0f76db87310be2605f43168b2280ea0a5e574d998603a361f57fc0b3346ad206b35c222260587bfad6ab4dc2cb67a9937cbab86c8bbccc831ce6d681eeb40d5a94df9c773456ea1506dae7234544eb29a467beab4ef3b7f0193a08a93280abb484fa90b1037d5ccf81b7596c7f4a497434b92a315d03f1ae89376cc4f79359277ee454a0c072026ac04899001d7cbd73af57aca184e266056af4c53e1e929fddf28b16c058081fb35143c9aef09065cf26582fb9edbd2e9691083e84db47064d3fb0b37feacd350782c8de148d3f791133781f5238cdd4da8cee0dbb990510bf394c35153c54046575bef4f5b92bdcfe82ce53ea5fd3efc0e50884ef01df111671a46c77a6c551496778d7cbc4cf9de537cb3b2e0f66ce7db4444c6e433d003d73e6735ce19b020dd1f81692e71657f307268f758799207fdbca9d39ab65314287ac7ecd0a374196a7fedd8a58fb6e3a31abc90bb4a9d2f7f19b2c221fff265f5e21a78554211ef1ea93715ab3c43cb26128a1785715d48c5f673563b6fcc7fa6206d04f47905082209fd937957aee70f2eed1d6300e40f9af14af1882cb96e0d98a013d1790a456f0b016e914fb505bea8c6fbeeb5a905f70ba869c4748af665610ac0a19748c474bc409c2ee388a3e9eba5eb906277fb463f4af7642745b09894111b203769397dab487c6411a5ea57f31f8575be287f37edd6c5c9ded4958da1708e33d2f9cecd68 (by decide +kernel))
         (checked 128906 781 0x3489fb308fbb62751a10b65096e9c398ad16aa30017d22ba6357c8e3a5be7109ac0702ceeb4a3e59d99a58367ea5fee3469014f00cef5b01345ec96019bfe66e54b039567efa67068fb2d03c6f2298c2af37bc29049cc1f2457ee4dbf3b9b90ec6740458fac13609d564254993f5656d7200e04c0b91f993faf026cb528a8da4d9bfaa751ec0fd78424b8412ad94f4f20aae214421f8c0eff20504326ad72b567c9e7377dc8f8d996f1bb43d4c21cb48b489b9f18a7044fca9d300846a5ba3a048e31f75667d0f5f371605be764c57c3adfd73a4cf6cf44af6560d45ff160734418046b2f7aa4039b3a324d97fbf5dec338762b0f7033a312c7ee476f8d200dcfe35ebdacd4959378860b356f56d63da03f0d13d1b54f5eb0b1c3179f8fe0ee8916a19f25652e8bbbc7dbc6ec239ed45b1d84ae6d67d5dd180bd2385102119fb12c4794a4cb25cc558a16c023c0ed44f3fe204ab18e84f9397408bdb2aa1290525b01e3e184e9032011d9420d61b3bf48c50b983af56869edbdb9bcfcadf756e8b6f0169d791dc450ca3afc98a69818e7c6d7d0830475b24d5c11a68d234caa888bdbeb118f2d6054c9ed525cf6fefad5488d8b1b95efe34825deaca64949af79c0debae528e091c49abf31f3d1b877f1585b046c1ac9a44eb81ddfe8e5162d0f57b9977f4e869145683a7819399ac06ee559dc9b0bd04a1532727ec7e54ba1264da17d954381ae7cf25b7753a6e642e33509c1aeb0885df496646bcfa47c8bfb43e582afaa4f548a45f (by decide +kernel)))
        (merge
         (checked 129687 781 0x49952b396540124614b4d5fb2589b75890403d64eed088a8b2bf56681a5551520ec32cc38f1b010d142cad32c2491efe0a988918ceb591f0cc5c7db5588bcbadc476a51916087cd203819fbf4686cdae02b6b4be98e96f560f2d625ff74263e31460225bae60ad69f88b555adf9554b495e39fe0c8393029b2be0de0400b4e4865c0651f7b75db3bb4542aba3bbd384f96e478fb654c7023224e4496f06c32823fc7bed1d1aa1d9ee045be833bab9f97f04f58df26652d293a506104c74ec5b5f9ab6bc878f8c57027fd13b57657195748fc3aa490e9ca8ba031c944e38099b7b29e0c6ceda1091beb8acf2652a40adbaa2bd0663e22df676b5220743e7be2a794ac116d1d7a39d8988c0d14f95e6f1f4dd208c39bb1b4332ed4669030b5d1c1cf0bce1edbf794fbe31e4a4fe8e051b908f2bb0a7a3f0d1ff0c207cd1081ad53040d33f85b162f876e85601147475663fb4e12a030c6e500a6505946523d8e6590c2d5277ffebf85d67bcedf75866d6062a531336d970356dddd501b1f2f7422ef62d52646a5c80ab074ffbded4c6ec1bc720380ccf152f366aed2661f88fe3942ed5067351650ca3ea6027b0d404da1976247552834ef768e44f2d1b381d1b145e147edd3d0c9b7a2e66440316cc46086265615f54f47a433288826a1b3c5d444bd4fafdd491e28b5f353f6f114c0deee15a207d22182fe0e5afc4661ef0dc6ff0252a19f03cfbe77d544d14276e7009ec6e87a9348696df33ba4df112312d8368d62ab1b9c3de386fa07d7bb4a3a13bd3f55e859595179ce4f6 (by decide +kernel))
         (checked 130468 782 0x1016dad2fbf3a0f9b2a00245921009bdd6534e5ac7c90ff7ea596a23fc97efaf577c12cbc41a6e8f812be331ea531db7edc36423e9668c7b1630651b839a8408cc119d69d714b44c7710cf62dee8287bc8517e82e059019a187305ee843ffd800d5db3b2644aa27badefe9d5c000ab1fcca9dc4a8b25e713f7505aecff48625694fdeb44336062f2ec23f666e5e515034dcf9be14db0b860f8afddaa47276d549bf7708f0789aa6285aedb4b01e9e586b5fb4bd5beb4dc9969b591895d441992392da9002156116bf926ab3c1c580f83aea1bc230661b10943cecca5609b450f6fd516e2c497f2ff77345e744d19f7a139a640df9b16f939f36eadb7dc8aa5f3eff0d0bc0c6e229d23f2410659976fdd61a1257fcc62fdf05349ddf22d1a7b790def688fcd521d8edfe54d5904a853bb2a23d3136ac68a1eadee2a002f3acdc4176e6e26adea939c80b9af898b5223d2d2e7f5bb0a1ce4e6626de5f474e7384db1abc8725855bf153ac4703adf72e048457848cd5694cf185d900cd37e47fe6daa32136e3f885ee0664952ebd4df60a5bb1b4b14ebf689b12486f43b7040e358b4d58d9ed02001010efe2787764d945468d76cad825c14e7a7e1875d939a020a451c0e330320b2e9b13ed38bcc746951270d2a3dd76a35a391b51d7b279a6b823d40b4682cb95c0a602f5067f95b21ba0e0cb6e6869653e01f49c8289544f69efe7b1d6dec95932e36509acc8c2a9068f83e7c07984cf887f35d87e2397bc5f9e425f82dec802f2fdac0e190 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 131250 781 0x6c063a67d52172f9febb746eab5e6af1e8225d49568231a5dc9d96328acd351a068559e470d338b305096bd0cd3794b8190b9b3c53622c467ca2c90ed3b5ce8e7c09a923ea2a38ae81a514ccb40c72d9ad2701f126370808f63ea34a0a32db327d2abfe48a58d78c8c8dbff04b89c1da000d4aa3e0dac9d6c2e4bbfb32c91335c021e2b653df5beb003489f75ccba037efab1255f113f250a5ab6bb864769150b223a07d4b22704e989b85b86f77f130ee1773142159f6262616f146b420b6e507ddee95a22557648f18e7a20118ce223c7165d0c719b397de04ff58937b6c7b5761666fd4c0fdade663628224c6a1d88d8d6f1ca47e623600fb649bfc11451b593e73bf7bb22809891b1268e9751465a08e6688edb928e4d239dde0d296ab84ee992898a36781deaf2a2b03dbda2b1da2b9fbc91313c7404e26887aa592be9166b883fda5345f15ea1876cc1627b357ba2f38b29e27f2efe50b4c8d947c72695dbe537ce629a65679ca6aae821a4f433338a2bdbecba229a5ba71b0db88f2ae9c6781fcec5eb92695763f32273b2f0094919789acad3564b4f3c2fef12c0cfca04a5a2a64965162dc64b6bc384b5f8b30c65f4f01ddb9fe702cf585d54163ef51414682205cd1220599c25b50a9f5a044f02831fb2114bc4eebf8bbb1745cacc73c05257242cd0579859f9a0bede95de6b6903654b08350789b10f48460e122aa034a8eb447ce9c8a27fa9bcea49640216d277bddc0a81a4e64f4054ddfb1babd06637a63a7fae13aa3c0820a7d59c9233b27edfd51d24ed5e49b (by decide +kernel))
         (checked 132031 781 0x8b788e97d803aec92582193f25ba0f1c0b3709152ca39dc102cb20d0338f003553b4894497a45f5b52310e1bb35ff080f82babd75e8a7ad4fb329d0fd0fca647c114e31ddbe51140606d23fad95f6fe0523500d72eaa4537923445200158cd13386951890a097e5b36f3c5fcc9e856ad5c0484a32badd0349eee5b905063af81ffe83dba5cf15cb3841b8d8346108b28bcd1496bf98ae156f874db2d52934f464100a4510509ed567655391558af4867e543d70d56c368645df2508a1838b8692190a956768b6ce70b8491dad603a3b3459104e28069e13d223d66f7566302752bc30400c19e880b8b050323de2c642007feb2388cff1214380885418abc4addd1535934294f428bc588ed3ef620490ca1292850e5ede523f15f674a3e9598f85800b622626370bea271ac81414e3e621a45d9cdaa423686f37e9eac0a268e19c428af51dfaec0a9a1298112fe1882dae2f158f63e35aeaa74274f5f8b8f10eff111652aa696e5581b191bb8dcc94c62f5d349020ad2396d737b506b24d7a75febc096c84ae2fbe6cf4af39e8b97f01a9eab662848fa53ae91bbdbbde85d2b27f938fa293e02f538b63d2081f699934227732bba48b908c9d9bf19bd01db40eb3fab3dba273a2712f0751cc03c5b963308b814a563913e050b7d20f421f45fd479d72d9dd6da43794f24994c61b53c2483f276cdc8cc6ad500ad42817f102f20048e01830510a9d61965d14ab38073d54f5fec5c5c9ca4be1c7c0d3fcca4deece6219f6b3f8fe0a9b0 (by decide +kernel)))
        (merge
         (checked 132812 781 0x6815af8d708e9c815ae90208d7f409404f50829cd58ade2bf946ca295ed70cc8f9f535034a957520e9b354c444d7565274a5dcabeea5f2dda5bf253d04d82aa501b5f7eb3ab21d5d1d4112372aabc90b62bf12037f0f5e672d925eb4859ee9321a8c452dea957c629c9a3a77810fb9866e2bd2b11ba6cee08a4143a06de09eab6d40c72f0bf77123966574664d18659ed5f8d0eb436fafae868eb61ca7f3c87627b6d7d3fd31872934ff7b5ef4784fa7ad62e53a187812733dfd4006b4480437cf0e4b77c019d318a19f6ac5f4a7b7c04ca16d5c955f39e28d9a93773e0664ad1ef8cded3cd13c45a2127717442aa854c92081875c41bfbc4c5368a52d7d7b95fe5c11622f57d90c93bd8eefb4f6967b4b4eb0de4da39a534dbccff4b208c6e3649e29e8fc85c143a4b3dff583eb30cce060a2c5b8dac1aef8f4620cf40fa88765d89b5b6e6786c875bc7a831ba658bb5a33165957aec0de90a8a56cc603f052dd8bf8349bcd77dc0a51c875804d662fecb106464de71ecbab6e4b11a698da496cd709a6e2b15b04a8f7444ec344a2aa7e78a2bff2de243c88ce0d19440c9836c09dc95f58561fe367d718e7c212aab0d43f89ab08f4738718c4f77d96c2a00cc4f0c909fbad6c70a3eeedee7cfbdebc1be92f0c698374e0d8e51cc1601f853ade4f097054cde61e1b3c742f7dcfc7b0d5b5547c598286ef8d9e391eb14f4202d8575e8e4aa26fdfd378e4c4db314324d3339f6840d3c1fc6ddeca0fcb52c096e623f79501bbf3b62f501bad5d096cddf849ba1d1cea4a (by decide +kernel))
         (checked 133593 782 0x63847e16bfb094618d05f7b7578bafb0ca0117af670abed898fca1913c9aedf5ceb3a0553f68472daf3ae878cbe6186312b54430f21a3a0235fb74320d2299d16cdd8fb35c46cb57453c742455557c4b77fcfd3e9524390485fd450b60c9d32da879e8e2879dbc855988e60a96583bdcc83db5bc2885583ec902d2bbda1a5da6d25d36240a5bf09b966e2abe3994a8a6ee75f3b1c4fce1ccec7f9249c857d94aa437940badb3c7ff636bdea7e11a937f413f7e19392649e39b589649b5c20f3e3932e5839cf6c897fdbfc0a926376c3427dab4d6afeef4ea451a7a8ad95c627b698e9eb426d8ada00e2e5eee39874e38544f546f214a2eeabbe807f2372c23dbae019d24887aa81bb6b1d6d90653cb53345c48e549d6bbd97b55de470ba0575d8290c4e80befabc940fbcf6509630f0ad9d0753db047b11fbf7139fa00d09cb5ddb0fcb5d7e3328533f1e882e0278c82516bab039a449e12a3ae0272d73831035b88ae7ce9769d2d667ec6bc9d7d2090f43f4fe62016f4cda168591869d10dddb5710938f3d095f06a7d61898f94147d2bd5c08dd094e084ec65119ac1cdf5f155b51f0feed6b360eb1ca4154fcbd05a35de450a920a9cb2ebb4e5ba5bc0e741cbea31e89c302237265f439791335362273ab627c35cf4fd942ff483933092ea718953c206e66b3d86758d67a34594e72fd5e3a9b062b7817606bb822bc2d6776f481bebb158a91600e2e029da38459eb56707ffe4ce86bd0c0389d77eb294e54b71174b86e258d2390446a (by decide +kernel))))
       (merge
        (merge
         (checked 134375 781 0x8f4d37fe51f69af6b6d6d83f306f4d5dd9b059e28770f7e72e14e0631c3e37d1025a5cfaa509331235b7676d6cc5da1df1b158b8aa4a668f87e23e31f3208b87b507f92269c5af1900548a54d296904f0731c55e542e5e6686a296cba47f46c8a4f8540f4a23742cdd2bc0b0b362ad470bb54cf58621e9675be5969ab4ba7917b6feffb2c650f29642f654f53647b7e29801526833e03018f18490202aae0d69f81ba978c92edb05e83af80589f8a5334b467d9e747fe2506dcb6946e3877eb444523e5fdd895a6425c3a169dbd8f73117b1428dd2fd19f9bda5c818abe25bb1ed0a84ce3884589735f43b944edff9b0330e3de957692adb79c2c228b8f4b2a1cfdbcc9911cab8b5e58f258e161f219c6abfc756338bea2122e4c976834bafd0b9c49279051a4f94b914b2c63c29acfd915eb97242c233e40059173baa4c53c3cc0b43c046ba918e27eb245521c0dbc97d07835a45251f4aabc8bcc4eb953ebd657c7ef12ebed703db2424851adbb85dd781e87dcb5346c5525d1b686ebe5a726a78c56bd23671574929858310659f0dc98400cabfe3a00da2b23b67a9de003fb278f35926786e5825228b7c812b7ddee394486289861c8e19db34200c711c1875e07e5d0a82de4adea4064279c87022810a022be264391b5731dc3ddfcbc1d5a6ac911e01ba187fdb8ef7d3060b4db36a9f6776dde0810039ee528e191da5af83f63505472244d3cbc92d8ee8c2bd3c36c147ef3a480d4ec5d1a44a94c1a43da62383437805a8a7b32ffa5de6cdad82bf9faa1870f7d111a9d92d1254e75dc8e6e6 (by decide +kernel))
         (checked 135156 781 0x5ee51a2cca6274d4e80f1c033f5b82dae24b18e5578b0d303300889459f7ce81c9ba9045792c098cdd3f759e4099a66ff55a4b6ca2964aa51cf7380ba9f05a3f94183f0f546146fe4e5905d768700ec18fcaa501895225ee5fee250db7e79dbc931077659a645a842a61c0710e2069028f457fd9a40265fdcfbf7faa30b526213814d5d13c1a16f4180ca7abeca70494e8cdb37be74c9d524f2c62ed0e86d37062b09b4134e0441a46c7b94aab46e9aca000b0f205e31d4ae15d204410c614bf6a1cce117956aaa40a34d33cbb0fc3187a93545b53a3437a12b2afdf503c2f113da613053e12655d2a93598263abd7a0bbfde43596604a37fd5bd56648d41c752dd619c57a236d7c3f6019a97a0fb14aeafc720951650e99130578b42706e21b7e5a0d04a96314891195c453bf01d4f465e5221a9d58a096518f775ce10548c8c453aac80a9840fd166f4da52c714234e4ab83dcd55a1d029cf062e6224c0f0216e4e51172c6b8b9bc80925fa452908f050cc4e9c5894d53984c460c039cdf23b333ce488f1b5b2b5e650cfcd5f50513517a9153035255cde69ce7711296fa5ef9303d81f6ca297a30ae5c6b0dcbcae916e894da998f512be21d4ab3255a71ba94548251b720a0aca29a97a2e1c6b899f3911a9a7e6ada70217661814b9774c63c67b9e6f9948973e1beb7858c40b9040685d12a5e687a7e6da11873d59b15d881676e3379db040f4dedaa909c4f49b007bedc5cff1b4487b1060a977bae438a7cb8d6e8e730523635f84b0d69d0cc620 (by decide +kernel)))
        (merge
         (checked 135937 781 0x492b0cfadb3fee929bea75c231dc53edf3358ded61fe3cb174f751a667e69771e0c58be81ac0fcf0cf41065beee682a4b78429fcd6f981fac61d0d28d12ed6a8844e13f0fe35de094ce47968829d4a79dffb3c407e1f7ddea7e487ce3b9bf5464f9916204b820e8dc1b5f888c7dd20cf6844855abe11456107b802983868b05d1c07266d0c946ed5922db68d10a0582e9cee155d6dfa518fe0ef2f8fd6bcd94fa9c8d91d306d64ea7dd340ecda1a2114a548479a2bbcd25ad96e28a46c16042f07fc6f15364e435bc83a597e18f6409e2e028b2550ae882d5f6a8f45c650e124eb4939cd6656f3b9f89ff50beade2573ffe3ec355b1039e7ca40cf492d1c056b430dea78cc6d6659e35b6a3cbd3085220991405320c2a0536f1b1a7f36a006f4a5092d3111cb376af6952f8710e59469d2705b3f55143f35147b177c5ec5b6dc4cc23ef7c710ccade0c788e6724d4afdebba06e5fb814a100b683808179da9c678996831ee2c880fd9887967ebfc0cb9a6e3250f820d04517e16223a93711cb03845b0a8909e4122aa5bcf071039f9177a4782faa512b448078ebd0ed45c3b0e3a780070b686e6b5d2ec370ea242bd42413cf879fb86a3635091d3d121ed7192b85ca1de753524e16085f426fac4e9ddff634745b4b2d8dee359980f9f3c0844aa4e651c9550f8b46d92f3a582897c52c8fe6f925d3861405c6f073bb96c6a8dd20feae1982473dfa117d1fa81996ab99e052a58f688b109a8d36a9274bda4f0b25cf99d489be400706ad808df91e92785e86c6ef515ee5a53b664bdb7354a84cfd1a97c958 (by decide +kernel))
         (checked 136718 782 0x18b7c7a1b484a3e8a8dcb1dd391990bc8543b90c919c245a8977d633116430a948fa04fd4c0079fd56f9d79b4659ab81eb86e0c29b74f441b99d52215633287509a59169597d52fdb5f1e6b783c6e4c95fe80696ac9addbd5ad2e3e041375538d146d95dda9b31586b392424eb76b07b58454ead80e19884642150535eb3416d443b9930d0c61a2160dbdb73298a9c667e771de20cc4325d1e93ed0bc4c91f160b7de84e8dfd23b3553232a0b10246ae8328ad0853a0d484b9570383882cf1090f12ebcfb6eeec928c77ffdee905a64eca163bbfda6e1fe98347be2905c0d280f927334bb590d581eea75551b60fc5ac52f47b9df08c2791ba78f93dc8fee1f20e7010902322aee7eaa71c712553f57968a9c7802dcca71a027fa95d688c599e28e6e0d79d88d740cb4683ec7e049d6514a81f2aa1c53725d3c462fea07a74d1fdebf51f8d28d61f117901ba5ffbd4cb104efb69cab9627bca9fc9cd5cabd7b1aaa8d5c5f8346ba7e9d3cadb8726f4a7091939de3331fcbc9af3011cedc456da139ad1dbe94472f783c33df757583e91e769191d1712dab69008d0fb13e2bdb5da81c2f0d02ddc79bed4915018f267c794a918c60211d083123e93cfbd378f009b1816d6bac5bc225f4d716a9e02d333f6cdf684aba7508744205bad40f2a32951c802ac28aca99040be1a66f3b7f3b8c0e9046a56a832f35412a1297e736c2f47bfdaa92c583390e2961028c7aa1607f9384d3135ffe6763f71f40f027a8eb666eb3f797349ed657e77e0668082a17f10b6c4b19 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 137500 781 0x4a6eb60e484ee03bd0755c139d21c6ac6c499ce1e2c968af7d48ced602c6c87928b985da079400552b546308cd3b2413aef716f7588f1d6656b5b43276274ead839b24eb7f3145c8e99c6c2eeef06d86bd00eddad2dc4cb31e782d7d68d7e95a279806dc6d7d4c04717af4eea3f00c743e3c9b7b6c7ac970dd01a24b22a3dddb53fdd69df4e25ce7ba10eeb6b02738499e496be9999c4513b59150293cf3845eac1518d3a0b84ff285873257e9a00b169adc4bb859d43ba1517aaff4b22abcd801c3c6365c14ab19dfbdf7cf1f092470951baa63d0ea250cfded3d0c1fc86454915dd78c6e3846895b9027272f179ec165c432223ba4f0be1a187b6b57f822eb19c232856d45de145a9ebcdeb3b687632cfe50c934904dcae89a5a2295b65b48013655141e54c3811a9a949d4c0a8508b5221ba71d13d8bbbcd619a7a698b1d4b0331865977d65a2b1279454e257046e44558ee5c0ccd536f93be2eb5d7aa52b2941243248e108a39b5dfda587525a8c028116ab2e57a449ac26539f5d2bacad100a7ba2da24851e5ec276e4f09b5db6eb845a951f30a31cdf09c10228e85ba4dbe3ba2f5fb9aef49bf22d9d40db3d923f1d4d0dc486062c55dabcea05925a7450ae54478d3ea680f464e16baf1e61024eacfe0b72cabab187ec0950ea959d200c03817f53896ce84bb422ba4ee9bca25ce88f1c126beb6b49fc6016b880db0d743fbd11bffb69dcbb8e80b9b23ada7f0a0735f653f1a429add36766c227a4436fb71ae4a68f59cf8f5fd1106fc6ded7ade4b1bdd895d5 (by decide +kernel))
         (checked 138281 781 0x21897637c79d0823c4d4e7c26263a6ebda92d40d29eda040f9ccde9df83acb87eef973f65a42aac44565c57593a6d490c645d87a527c648101e8eaeeac34ad8715b9892648591d90b17555d35633c3e271412e1de65fd6a9b123d1eedfc0e0fd9b334e2844cdce27fb96dfda687c1be3e4489a956d50f4c84dd62ae1542208c945af570e9fe79b73345487538a69321cc22b0f118deda47621a3f4dbffa7e51a6a02725c0e5804d61be3897a3beb4d5ca0fd47f6e2ed6dc8de0c20f7e05d41950df81f75e22273482e3968081ea1ceaee87d51bdb3f89f4b740689e13e7d876666cfc0bbf9adbd852ce714e65ad921ff41110de84ffaa6d827a4c1fa11731f331a8aea37d23ce79cdbb54fae1967b399826db08bfc2163a40af4cd8fa0186621a737a46406d78cd9119655a17a3926984bbee841f4487ef1c9ec1475b1a9150530bea02b188b5014ad26a2ebd2644e0dc15990e5aa3cf74c861db62e5499c354fa2077a738bf7c33ae7f9dc40241fc4bb2c5edf01f35ccbcdd890a4362f712c62c77bd9091b6948547b855d0b617b17dcb6ccc8208a9cc7c7786da4ca1a60169904b50174698f9202cbe5fed6d995319bc840830bb26be109a1313669f934fa7eb355b63ce7fc06ded8f8aeff9fe2059fbb373670ce974dab65a09c63a9d0e0ba5cbcc836be90f95d0816926ff23423a19503cf8f93939d37ad064dc5e5e5bf22d4a97ca32dbf0c5ae8ed76173b0911754112b46af03f402bf8a61a4476748b9d43753459f49b3ce0c9c39b41dc752e8380c9b33 (by decide +kernel)))
        (merge
         (checked 139062 781 0x2ec8aa133a77e5efb8baad36bae932d7c78622f1c5ea32197cab5f96b647f8e2dca3a4f38824e5f1efd1c0629458712fda06cc4a49cfa76767173f30af184ca0cae14e3667e04281fd7d9e66c1ade5916c2a035a55436d1804a0406db55fc8bf574fd7a2af5145c4aabde573fa529c67154acdc43907f5eb3e7404d1e682dc8e0649c5c4d5e9ca39e209efed8e10dbd6bd4c3334670b11bc64d316cc10976a1f9861b59b7045b17bfd8cb286f4e2af8cf7c0d2a17e94d253c6a5bef617af3b054b529f4a1f6f37cbd7ac729b45601f285b4fc95b7eb187d3f941126102fd78bd952a6f87bb88b959b955c6a34924e15a1462f1e99198403a9c805e49bee89ba8df0affe690bc4e3dac962e761636e388453d7df24b99a8b6b1be31d031fbbf54717fe7efadf3b996ea4e0693b4ec78e9fbae0c72b78b06ca8f6cf02e98dd5ca9a125cdf3309bc3fe356fac673e2838bd520c23123aac7241776ac8ee82c0986e695e1d3b8e3563f178d07f889148ce9361e85dcfc4be50c12c75dc7464d8a68ec267db22e10e7ce4fc39d813267244c5ab433a33c11213898c0d56b580761fde962cb7ca4a823d6a6514b8bdfe40b254b5929996834d672f1b5753bd79e7befe848d11d1eb339a5975930cb95851a2355bf7e89d56e88db7a7b287183f62540c02e4a5c0e453c1dc4e1ac5a9b6a12ff5153ccc1b45eda1101c86725562a72f2d59db3e51554ba6d9679fe6ed08b380ff477f663919e1913197ce3dd47b50e69216e84af07a956de22fc053cacb3b02460e0da700b7c246eba4bc47b5c491 (by decide +kernel))
         (checked 139843 782 0x39839ff0cd2cfe5876470a19d12cdb53d97130549ba5eb76d20fffb6792ac9d35c6cb8fb0fe71c2ad053d8f7b05326b625b11da35fdbef2aa59f5195a1f6c66fa2bb9dbf026273dde6fe5bbe286b13ff1ac191f26718f6867ac59c8009539fd902ce55bab5cc0b656fae92a46a461361c93a6d4cd1cfa2c889b0f753bda2b18cfdc68f9a840a303426385a24f534a03589438d1a8228284d3938a6fd43d713b90d77c5337f9338bf378377997fce9056969755615c502dded9a0b4dbae16377ceae5c05874133fd0f3c58d218c469dc9b5dea2f783ae8c9c697fcedaf40bc44084b4dbed93cf5eae16927b851d7879cf7bc4910b725a4c83d4dfec1984488fbb94e373fa01f70c241616db06857f9bd9e8affd458d4bb0fc3573dd42a21229c62e4d563a4e16139b45333f964b0a4ec79e093ecf41d71d38440f1383a8a8069e849a8d4ce3ffdea5804ab59e3d1c561f3a75d9a424d80fa276a2bae6b0f3b499cda80ba37748cdee58405d9cef13638f36ae3ca9d5016e7e5a18439b882e97f085fd08baeb031fa59bc7e932866c3cf2e7b8e90ca972954927c9a22b9e123e1b36000d22a98eacdeb429b959283a5d55305bdddb573a6e98fbba383a49e71467e7af2a0228e6800d717914dfe40d5cfb7dbe879e767ed47936537986c267daf6dd0d7d493e59cd1a4a4bd55c7abbd722605bad9af591b5d7beedd1245c7f0668a0ac122630d5ba00f55d8948c45b0454f1e6d6095b92c2d5ccf0156dfc490fce79fc82a (by decide +kernel))))
       (merge
        (merge
         (checked 140625 781 0xa64263ea37013471ddcf451e540fc9297220e1c8ffc297fdf7491a44dfc16d0297c44851cede15faa2716fa1c422a39da4a9ab86471e13b41f0c8ea7ef269dd8b6db0f42bf9a193d5e17498e71fb60d1d4f659934634bc7fec832ef1df091966ebf609a2e0a9fe72575551bdd33f6a28e0c5264282cab9738305f4343f5a4e5593481bc7b3c90cc5d5faa9091d46705a329a6fb51789568cf19d7bdfbb99ea3a45b53eaec3bbe3a497684bdb9b3a00981e1c107f77d18d9075ca9e82db249f9b1df16af540a14e0dc02822211000260aa0fb91b63d3578092f2b8ae543a40f6e4bfcd7d5638f436b2d2ac819502157d5f04786210580c7dcdc28903953f9b6ef62d1d30f35f21f7253ee5ef25c21e0fe80dc6fe9ce9e02405c191965eaaab9343ab44116d0004fc232654fdf20a682134600c84073e5d108af63811a1524c60dd4c69fa934302f9b3bad70c718bfb4d5e183bcf465f3da4c70aa2c3464a64399058fed98e654bf254567a883d3d34136fb5692a8416a5699292cdd4edb152b3ebb38fd1cef2fb45636030d143e8fd2851a881a282337e0fb8d2c2a32bf32aba98078a9d290a4f54d9e920c9ca483b084a908778261e25d17c1960fba6c01fe45016fd83e29938987cd3929b9ccf3418a1d39cd1c9ebe5aaab1d6d0cddd2235391bcb5dc6c94bb551ad4bfdd16790f521895a7c5e74be134829e88758ae40a7c291728e200ed5f9089d45edb46c4bfca552a4e309313d61131aa96d40e8961845e7ae007fdf74f540961f2f0eb345bc00cc23913d45db04fbdbce38fa7ec0b43e (by decide +kernel))
         (checked 141406 781 0x94c17ce606b349289f2b6ebb064ee629f2f80fbd17d68acee7567002c3fcead7cbf8ace3ccff18c43f5ac891c402736ea478159b7908407b8d18d90ba74c87020617db3e569f51d2ca968fe09ca56efb2e228bad586c2afa6ac05c5865d3a4f7932f8864ef5754e54176bc1de6cbfc7563a5ab7010b9c1447013fd60544106727d28d14d2ba6a6d951f8a4fd2386995d314c66986099b906a6f258f15d9172ff4fb806e8bc43f9c91e4efeeafa131405046a7ed8db2b91adb593d834795595baa2cd4bbb37c5d838cf3c12ac7c8da9b43264ef01ad6f3507171b85d74f229dee82b30fe2d93f615f876159c1a4343e021651df19a52830c47345718a66e058fa1609fbfbee1e6b3fa29d0080dd30fac4820a211f1770598a19778f8039fb131b3befad2801d2739762409b586090422165a3b3e012ec12c438b2478ffa1af6871bff6452a742fa4c9600bdfa11feb83dca7ccfdde4cf148eb40c90a6b07f913daa6c3b0103edf596b9d83fac9233a333e0f36472b482b9f305201685fc68d2ba7f65fa9ff6fdcca28e20fd83043cd21257b3d0e288aa1e495b407743cbe678b19b9df20d63114f387558b23da83a81314d4f2e3f73233ae729ffb803cd794e01781c4e8c6139a20639ccf23b867e5c72367a422b4d5d251e44fafa31fee54b5c0cb27e7d581e8dddbf0609ff069bbd54a7ee4f72aa01c80f431a40c2effdc60398305c9ab6cfcf5ee27b6cf1838b6737caeb55586e5db5d3c8c6097ccfba919a1e9765b7f9e3a0b26d2b29cfd (by decide +kernel)))
        (merge
         (checked 142187 781 0x7f19870100ab224dfcdf81b5db5d5a0e0f81634f8f76ff9b0eec2a6338720bbb1b307c7a5583447e1765920b07c87e79e0cbd8af49b635d523e8fd6f5c27d5cc81e7987b5553e6354147ef4e658815bbacebcfef3a942b6fb769ddcbf3699c43d85e50d79af97b8cd7a6be343a076bddedf8a81e18fc5da96729a4fe75bb05743252b4ae679073b763c831dd6d9d204fada11aca38885561c55b51e0fbe8ae93838704b37e17e13ffac0caf0613a4dfb45aaa3f6ba6fc27cd4160755293c6b3a430617449a58843ae6e4a277430e3123daa09675eeaebb929ececcfaff6490453edc1104aed2e7506731cf33e46ffb2de0b34d3c17b9675cad4f66146b642c70d44333e27cf3b75e24859f3f3c999baf42271dda96057878a6e8ae14c872c9fedeb974b387baad1f2ccc9871e2a248862f93527f2fa37866ce46a0734f73f2228b017da9ecd1506f7c887f0d8017714f06728aeed802af680486796930dfee163cf150add8cc6f543b08ad96e72d98746827067230c5120c8edbd29e1eee61e549dbb069f04086c2bfa861b6958c9bbe8279bfc3902b34f2142071b7ce6f03941b2f3d4a93cbe96f72bcea11bfb83a573a011a11fa05400caec128de1030ebde2e453a8518fd970b0bc64328d9ed48af9efe54891d83e427f1b9d74c2ab24071ae4181c52fbb93f723e379c1d505e7bccb26b0cf26e7df619d892afbc57ba5b255668de03cd0a980b2cb1f514012bb0316970714a907796ab1a91a5fc0125a49a4d3c92494dad1b4604ab0a0367dda01e1f1572575bb7352f0809910d9fc0 (by decide +kernel))
         (checked 142968 782 0x18cfe12ecfcbad899e4119f669c76b33a65014443f6f78aa0a5e20eb926cdb1effd4ce4dac6b9d5b561c985d36b4de330d005d063dcfcc3a7ec6efbe996183b1731b7a6980a2a93aacaa0801e35d5df9df66e4fc003b86ba940e30176199bcefe75b982c9a81b2a8cefd4782ff5a5a124fa3f5114fc1d172191e2c41a2b8f280a9370536310751af8b1511e9217f306301c952681cf83ee02443fe1967f3fd83b1f3c98d8705379c3af03c7c56bacd2f1b89c09168753bde455679284f3647501d18be90d670c9ff4da2f4dfeb8e7669c8c1f6d672da7739d2bb06726701b4feb3800b293bab2de6d8f0ca89dc437d18e60332fc85c472dc3636ce96196744ef4776fc81387f7d790ec12f75137f2cf59c60a884785103463118f38528d10b4997beb0a1a53c81a4ab953f1d0b959fdd3780598c6d913ae5686dc469b13ffd02fd5e0af3ed5aa934283322e4392129ce585fa798a7a6dfd72ce7d50cf6a01492dd4554e6f5a104a3d4d7d25799b169c5d407b91c886c01fc17765c223b0a45ab7dfe9b932ea169481a1f757816a5647c2b02202a7a9f74eef51773b48363010d4ebae491d44ab8d61f924c35086e1afa60d87402cb1f6d6bb8d5778eacc17f9e19d07ff83a8f567b10d455bd6b258440b0b63f7a0129165d35a470ca32065dc74f10fc9a0ebb7634fe76d4e648f974e49fc51b1a6e35d3a768ad67ac1636855783b8cadfd1bbc36b951d758546a8d5aa12c8b504284cae4596cff6671c7bf2a58c97725bf2895bc87fa0a0e02afe01bd4b4e5fde087 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 143750 781 0x241beb8325a314ce8c49679ddafc2472b96ca32fb3446a36246b93b48e2a8b65182416a81e1221fc5d48727116f73b1a6829aa08932e8897f14b634def190294b3235ccdb146e055bf2e1fc1dafcbf9a10576a81a3cdc12afae71d4b7fff62640e5b6c3a93ddef269ee1ccac14d65facf2270a8c9de556b1475de48953ce395a95a501b17851aef7be119732d3648f2c726db24131e0199f7dbb01250044380a8977c6c19e769b1b960e7e0a42971018d2c390f8ee10923fb5a2b56720362db8e3ef8c05603d72fba5e2544415263f16ca9a17b0e38497b1cae47f9587c1241749bb0afba108de2cc812ab83a1273aa715c5b36ffdc7e792c8b49f66b97105ce45aceff4699b7c6dad95cd55f8dd90f226e20f7a6feb72623ff87b22b11037f8730d4f1c3d0b0798d4a7e975e52ac602358beb4f70d80b8db00092cce2c916168a4b40da99dc7e80f359fc3bfc65f74f55ca8e8f71c71aa34352beca5954ba2e9f57291eed6f02df73c436406dc8087a5cabf1b9c1f8a751eeaf2d529766a53344c44e9574f05baf7f2a3f5eaf01ac3b6bdcfdb24c721016f72deb0b8081464d9f74217da5bf379b4f4f47ac69623c3c2daf0f0affd9c59d26805ecc63c45585803702bc0b110a98c7257ebc3269a0f72e544b0f834a1b98beedb3fe4487b93146276705a07a0d26d66f9df63ad1f360fa5def9b92537b99d8dbf93e99eeaaa542e9d155523dbc5b4f6e83263b5cede819c107e15057c1169d90303f05df5ba970621de95bd1d8cbac43cd29a114ee (by decide +kernel))
         (checked 144531 781 0x53863a4c73f3941c2fdf268d85e8db805452fbfee8e802b3af7189bfb6cd14967c28cc14b6b4026b9cc69197c9fad2a080db6606f92ebc6d42b372e44a716782a7500438a28df5232efbbe530683a850686903f649485419f9ed6ca0ecfe448239014e0654fb7952dcfd22c8de87abba4e4124127ffbde8128ad0bd62bc899a624c8897479134f65afd73a5241cbdf8c395bb48662dcb45e359e1f17b303dfa85dbf2a700d1ee6bec825c3582ded21f65fe9c459221e6679522ef4bcfb0427e4db9d3975920dd8cdcdcd7f723fbd4ead529f24b82e0c835c88c7926fb6d39fb56fdc83db56bb917451a9ed8da541c156bdda0972a1cbc9078bfccc0a1a30672225ea96ba73f6e64f4dcd34295db899018bfa73846f9948c51c2f45a959d2eef46179d86b407648b194f2f2cb87e7d4406ccf43143a60d49753b647cd25dfd58b0bf7c83e7cf46cd77c21b1f5d37525de3ee4d4a98e53da5d7d9cd13ebd1bca7771c7a3679abca60ea7c53695b0c8fabff55342e42b5ad6b0feda1c837c1095890058100a94e245f2de8898dd10a920249c15b2a58e33a7dc3c16ca3d4b6422dc572656a1e80055a0384fe1c13223f18c54c2042763d900bb9b101018f1b60607628b92bf7de1b85d4303fb8bc4a97b7e5ce6958f9d63ca1f11fe0267ca22123b27aa9e63f87d4522b0612398036a4255420305737342925fe1fb52a0c9cf912208a63d8134116f302857284595915fa4f03f31ef5e9d8f7b6ce7db0173120f0cb046f9779fd5909084db0e4d1f0e5c17dc9d52b820e5d97008f54f07a13 (by decide +kernel)))
        (merge
         (checked 145312 781 0x79c3b44a8ff140229ace30a286d567fb3249de60132f1190f1e000c8110f22b3c81b1144fa9913c5badd2a94607e8a0c6c1ff57183edf7ebbd09f5053fcc15a9da1b82753fd0adec25c2770c786d1ff26eb2a23db8008da79db7aa61e31e5bdd80c4a0bb9146bdb21c3d5f8a02eafc511a22b89aaa998ea69283a4d7b9b06e8cb3a8360f7b3b3978128db81895bf5e30728a55732c62fb57e845e365563d02bd15fd05fb310e964b175cf77af6eb2f852cce5d6f2858ae53308f4995bcb6f7cd75ba7d549c9558a60ad1c46f7877a2c78d71e75250cde8617ebf13351316c163270ac5ee86f194a876c04896c92eaaeda1cc5c63ae0c358ddb308c21f48bdedf64c4e768963725c1a9130e04a0c56ed4e9b8e538c7be4a7f8c38f24c4e24e7e6a7926618cabeee014779cdea185194b63b5b458d6db54fa0979a8c7199adb00cf238a27a5bff4feb64d98ee6dbd92ac79b7956d5c16aa98056008d319e5e883c0a644070f9852bc9a964bfce15b71c7198e16341a895b0cd7db3e3cb282755708f556fb0ea9db337214199833f836b898b4ab06697abde580bd2b8b3b3ca526a84cd023762e5385e9eb774bcf10d720d9afa56bd908b9b7cfed8d903db3b5d76a9cebcf51964f9646ec384eb9a65b3742b3aa50e5f578eb6d273b908752659c7d1a0e2c32480bfdce29b27ce208605ece8edf92433d3b5b17583037ff781d1b3ac280e6c6d8712760c7388120782bbab794f6b9fb96a5377b62bc822aacd427f572e8c2e805d35a0 (by decide +kernel))
         (checked 146093 782 0xf59318fa7394484b6cf5094ca8f49c15b40defb2014d4cdfd32b420fbf83c54cff6342022da1444180f3e73fb85e6ce1e8ef995ea234a66c0449428de5a8c39b07fef91cc37ecc15e2bf603a1bc33f952752198d804cf9820868dde9d62b4ed9d66a1a572c3db314ab3a7b14b17c5a18e58e8ce08e1ba5555d73d665e4d6c6b151e63fa0cf27c8bb8403f6f1fa8a3aa7f21fd177c12e450ba99a4b53a1c3eefb8c0dc831f319a95d60feb9641cf69588533b7db34cbc1f21c455844955762d582c0492ab0c58346d778c5e25fe4af5ae5bfc8968ef192ac64902b146a195d6026c62124947af39f554778008f3408da81b1413e636df705a6a52b74fc988f7c1ec652b322b22818d9c202230c316e470e228ab71670744b1f43bd256eda5376b09f4c13dd71037650435c2fd9defcdc59973f03f63ef179ba4fb039893f13d850d931aca65ec4645e4dfe41d4e3ca0f91d2663968f44d9f9796f54fc986e2186f8fb786742d17a0327d18c964db191019ab7a95823db00ee7142f7f952600ae045f4530aa0f815f2b585ee0d28e79964b5b9acfd40d9ad44103b4d54cb892b073abe1276876382354a8ed5db44b5f1e3417502072b2bb083119dc398f27cab0e257dbeaafcb25ddff57b8f0202100a814a6fa4ad5cd09d043d2ef1258d0c366d9a2d5f6e542279e430b04d57c5704602a524829c5e51d3416aba0ff8f136f6dd937c8eb4b4b085042d9531f6fd28aa3bc52d415bc43ecff06c4a69b9c6f83635272334b1ca240fda073fda2b6979724b042e9f754440c79a38468f18e2a8a79e70cef (by decide +kernel))))
       (merge
        (merge
         (checked 146875 781 0x9abd9f0ef612ae959a628644cf086247caae9c87ab91f34f5dbbf42de6bfce26a0c262fba78770f997c2b6a2d64b81367466347b1155f4e1f33a096956e65ddc53da5c784669a83f796d6ff3bcf979939adafffcb6d0572a286df18d49368ef8b5e024dcae43275ae004dffba0705f79864b75c0ae20f42f96387c5d2ef692281fef1d33f2538f10d1d5fa8e6c317a629dd52b23cb7240391a0832fad35df34894b54e378a9b89faed8f46e618c8951e9f763f6f8a07233d27a1d2b48cc71496a95d8206a7010aa2a9379e09f068353991ed85a5013054493e166178183a50e077fd28cc5a06862dd674b6c7e17afe66a3aeb75dee31802fded5825fd0d6608351da25b019a85ae64ddf69fdca52d85a6c256c957ecc310941ce082a8b25e278e30c491a9d5c6c747df36fcb535c15814a3fb91ebd6e995c4525059e4089a81d1f10d45ef71bf274abfaccb28556e9eab1a6ec2ade47811d7dd32cb23f6979345f821f4e6a8672ca2b6601f177dcb2648108fd107c7b2b04abd281062c94e3ca50c5fd4c0521c1aa0a04ab153d862d6961483ec64fa582e6bf6baa8247277ca2ea6007c8e9c205db60f586399f36aab9c23339e5ebdd5ecc6b3a88fe3d1eaf0185c301d7c1baa319993245fc18f52e56d123775f1bb14d089ceab60d8461594c44a1d60a792a59d1ae2ae5da10b33873c0bfc43e0a32d1caee0cf23f8eca5ee1f97d739173057223f26bd24ff8d7ca140983d07a3d77ada4cc5897da760ca (by decide +kernel))
         (checked 147656 781 0x40b25b529b7b3aaaec99b1819368546363663da66fef57672b50e81ce393310a537a30e2848fdf7b1fe3bb384121d715efe878aafb60d272781288210697af9694c115fee4cbdf8e9104270c24dffadf61251accf398c4400c684a3515e0c3db5e553dac3311b807649c87f70d16c0bd2989c0ec40bfd5fe6e850f52a54eb479ab56beb136f3328abdd7daf7e8446e04b89cda8d3b0f4e5aa205ec84f8b5b327de90f53e68aff67b1b9673f22d4ed03d945324d16c3536b7c0b34fec528a338a9c4a1021e1dbfe87bcddd15129bb10ec57468545cd157cbd95da8b414ce2212fefa724f3a65768f11ff6f1dce0eb08fb4b1200f048996e768d85e2c20e1db951d6f5493b162c3bde81c221435f03c4d83a0cb521775d387e03a0196017fd4a56aa7f7a227ecc61e10598b63a05f9ceb581c549c161242a73d2f84ff78ae9b3494dd57595ad5fe8c0cd3cfff99e3690c8554a826597a3f3bfb3e4e914356e12d102454fc4830ccdc624694412c2622b32eb123b79ada9bd5f138f827e579f10ba54ac759b80747897f554edb43370da9ef033b20644280b17f36e4ea325587ecdf8a253be26024eee080974b40369fb1b20166b902b9c4ab090577e44f98650ac1bb2590dbff7f5f34b8197aad0ef62bbd91d8b8bd1ff0dd71999aaa86ef69f61c4964b7ca1307f6a34967881beee6f8959bc5b015fb0ce6a20102999712b31b4c694132aaf80595b153d51f52b1f0f526d373ca3de2e3ae1bacc3580ea60c5ccdafb0315c1bfa26b9075bb9ff7d12a6bfcd1e3bbb398e50777cb00ddd3668e (by decide +kernel)))
        (merge
         (checked 148437 781 0x496df7f4e690a7e43379d39680e237f618d804973b9669b55bf2715c1a91826f7e495373c0c6851427bd7a1e3ffbdcc757a6d1369e09235f242a50284350d98c6dbeb865f89f1933a05d950684af6cbe5b0e9045d2b271ef239f5b0333f2b69d9122e2b07c4ee24d572828e5c45c3a726144a057e315fbea314081615de9f6cd460b009937a52c426c811dbe9b66febf3165353d4083ef549059f7971d6818fec9b3ec1a22b87dc9a5fb197139382aa3ddb1d2b066631199dddc8d0b85aade1e01b89e4c5eb4114a35a65b678a86a17911bd35c8bbed5f76bcb3ae9f391505c81a921805504334c0fb2b5c2ce12297bf0c589ddcc44c2d708f1d4c7101ea8e929160f9e3096f48180f601ee11fb93e811154e60d50a27e38a46f2d50efe73c43b5aafc0d59b613d03c336f3b4c4f0db90ce48313dea99a9c6f1d87327282cd3679d6916284591b53aede8b185b54bf7c70c6a1c25e09bee6319c7ed660b890b033afddc1a193eff4fd97da292b2fcf9c1fcc84bddacc3be7c7c67287b385891dc06fe99d1a1f41e507cc53afff66c06498dfab9f6937d6101b2f00468a778f3f128142bee026f48514268b78c7158fa6226446ca17c848cec3fb73ae724d1947acc9290a48815e95c22ac34a546581bfb8c6432b72d19abe337050c6a856f7fb3443b05f92bdddd16e604409abc50c76e47732cc8dea5475ce3ca866418256920a65f32391fc86371fd21382d0cb324099c249ca052f3b0d966123b00defe41b87c93d788f7a7ddd8b382b7caa8 (by decide +kernel))
         (checked 149218 782 0xadb9445fe0d160ced5fd2da6ff058d9caf604f2bc146375d4157ccf67fde77a689c3940117dc22dee66348d6b7244036b827115350db10c71023c62d5b4602108e77dc7d716b47e42123b805d8edf91511336610d9ce5bc4372b2d140c170ce75ce417af86a2bfadefc60db627da52876fdcb074b1ece558de30dc66848b2621868ab1690a24a4584c21d4839710f7d6206e98b031ead0a6154d97d8e22668addbc0d249e9067ec3a2cc26034c8f0d80d9e22dd1c04d989ae974fd2c9a4446317c7bf8c27d895a00a1e151512bb02833994f705aac0881b1d872acf8a0349984e2b68de1aa6f5cbb4e5bf981e14be59dcb4d7d19092c83a1fea85977ce65b47e248ada18ac95556f18239c53d61e14518c17f34a3bcc3558493278987245099ca82547efe303b660989cc8906ebfd8aae3bf6992d7989979540165bd8a75c97bddc20fcd54c7c0bfa8532ff2b08b7a169d9e416c1416d85617db19d6e391dcf29c3b185b1ba5c40afb27b1d622979c22670ed0814e4015ba5d9d954bd94f66c31e39b07c9237d52adaf1ea76c04c8d1185da108a320d60b2fe89a7e95ab9a39fb4d3e60b90188a97cb26149c6d11359f5f234653c3b777b25bc2c78c150a515a1ba73f7a4475597d17dd107ef10837f3267e37fb403e3f80ee482dc4cc7a987eb3b1c204f7a42b2e26e611eae4943b519d8c0c2504b4d07f1e34c8c9231478ada1a8c286f8a2425d3671c724b7647acdc8c1c1f1bd8cecc98bb9baac15500c7b3ac7f05b955471bdd26be0c4f53ec4941227790bbd52a0a953eeb121ebef44526c2 (by decide +kernel))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 150000 781 0x3d43188d77d9efe718b5bff9f9fcdd351d3e35f7796028db5ff4e870ce3d32d4aedeeec31019ac7b8d4a030c7eb12a4994f2e17f4bc38a518f24bf62aa399e759379d4a27931d12e68a443af1f141011ba3907dc110a35027a105c02144793760dd23d19e095819d03b8c0814f6170c39721ec54224ff11877b9293e4ebd7fe8ad77829a6abb31c8eee5352ba2614fa3289bcdf91720fc5fa89fb2f11f7fced9518ebc3f482a56a4906c2e0f2dc35af9785c871f1b376bb0b5273af7646fb15794c486f794301a19dd1d36caf59029228948890a01f19731c5388c0acde787ba8280732d1ac092e1a2db6d7a132376933ab854bf1df4a7e92f822527243b10562aef2f5d119c5e7413ab1cba19112c8faee31863c53d16ada7f4ecb2562145d7f8c80742a8bf87718413dace770a60381fea2cf4da15ec07509b17b8d40ec05a578e399f156f83a57453a7b9a5c2cfd5cc83aa8e5d3d6ceb9c2add593c1967208c3c43d2b48f061bd2f954c5ca7d02fe1a6927bcd277254bf06a3d2d0ba41b63f3113087644316b303bed71366b0e4711b504a01591913592f8b6dde0dfc6da24b6e88828de3c7f3712491b297e128575ee7268abcc64a0a89607d9c253b268391faf292cae7efb7d4cd3bfc750cbbbf490182bf9521d20516478be4c1f803c72cdde21f2dc5c2fc3e9ffca5f370ef03ceb272ed0db6818d94182c13644bd6427f097f1fda7a9eb20d85ff8aed799e5ff6543d63ffc1d26d910914d689f9d27cab3a5ac45cda4ea6ba5be57cab94b63824583f1b559c07e4972c301be6e64a2c3a882 (by decide +kernel))
         (checked 150781 781 0xcea084c05f26995f6e13c4f45f4958bdf343b67e8655d05f9d00504daafef91eb238b9bfcc0c0a952704f2ddae921a61994ccd7819ab5d0c25568f1b59f0bd575c33e79038b18969f5fa3113cc4015ce97b21b2b216bddc637a4d0ffcebecb067c768c8a1d37c56981cc7d38c5f66c7cab76d7b8d2f13252df220696c8841e5fbf4200e82c8ea3d8e2cd0a36209a4706b37cfcc16d9ce4996698b70de473a1f8e7c0796dc6968f70969bf7f31f8fe1d61254de3d171fac1831a93131d6cc38b256031f516256045d55e4268fbf70c827dd4740b3b7f3f7a1bc1e9d222e1b3bf4818ce670320614461703f3ac1c93f07938522aebba4acb0c95acfbb664b513b392c95f62809b728efbc230a3d2fbcc415ea06da8d1c468ce3562b2df1c4fe926b1719d8c4cf983e1cd968091df9418c186b0c2f8be28df9ccde9212c98330eec914b3751d4362794278c1559db62c6cdfc3d1616d9ea058de2f1ce37b2f86586c59c3d3bf930d7e0c82546b0be8c26a309f8e857ff948ba8553c6acbeee2c91b896d4d5dfc881720c53d4b03d982e4d6cf07f9c6a822c0dde72f3ea3365ca884cbc7f42e577a6c0b2f28747070d2104b409600674e2cea00f21a9931248f30c45d4a0dc5e5a9193c1435bd070a0594551da12c1818ce8c7517132458c0de30072a2f930448bf9983d1643d865676cff72b5300050e8b650d9d762fada3967b5de154bc8d8a7b71de3632d463cb588ace0dfba554d4aa2828319052477077fb205914193de3f2c85 (by decide +kernel)))
        (merge
         (checked 151562 781 0x1986fd655564faa2c1bdbb4059525fc4803dd0076fcdca704378df9e08e010875812fa9cd81ed70d21e95791715888b1226704674a49147b87a3ecb67b6e2d196f8fe17aa270eca29f01011fec22a4e00da65879da7beff1069ebbf453140e8dc2f9164d60dfb68ccac166e52c6d1f2d9a60c30bdb81d7e8100780332a0121c72cbaf4eb8ed2a22bdc02583332a3e5eb54e8257fd9cef0614162b4a3c7629074554a8918cf08a6611a90a5f43eb4bf298393455a3fe8a1211a01225f5aeb5f32705c78f9124b2f7e9c281277e9791418a4cfc950db25bc9af656b587e579141c1a7ccd54ccd936d266190ab820919f18ec9f24ea621833ee9680992abcb0067e75cb9d733ecdd8d507510079a550d62807ab3799bc2bd0e1768ee59174c22415a2ad49d7141ad37ef55a5128c71c0283b0860cd15369df252a2888a5b1ab2cf8c9509b42f5873220d025429b4a0e8f75d3d3b5c61965eed22e3ac25b20ff3305e392afbea3aae1b87150e29b6439aa56645affebf0a467486faaa6b5bdc2a941fac348afae095591525e7769a064ebe4768fe38073321d9123d1b9196023b6d80dd280033366ed1d594e789fe6b87e817ed8c686dc0210d0693bf3b8b167fcacbe76d59ecdf2b670c854e19d56da16c4e1534c35218f09878d76290b15eadf4a0087025273396576239612946be4f6a3a9b205af8333d3f231c0f36e7492172fe5bf5ebaf06a4bb024b0c6c86235815ff4d95f805f1368e198db2ea9d91f15f14e35a6dee380d10c435bd5e6a43f09e1bf1d17065a633ba13a7102837b (by decide +kernel))
         (checked 152343 782 0x27ef9150f829f401f1c176be6fe3a9e4a6f56eb29c0385594527e98e48e4895906f8f1f2931689524c338740b3b37548b8cb71574c8e7d3c14ebfb202444e35c53750ee5f8ec19f489e1e9247ca1f31bada69a40601ed56b95bfcfac0cec0f48b8c2895a65e3bf40ddf423f945ff2f286ff522b8e47509a8539c57c842c96693fc5e1334d508190e5748e0796073ac1a6bb614f9c4992e5b4029406c2381823e7574b3e51fac36236f8e0cf7ada5d220e843927584ae9474d78c614a4945f2a7f3b0d88d48d3722371e8920ee97a6b54314d3f953e506a2860263866f9dbc8904fdebdaaff77d1e47ed48b7f454dc9228b611290631b109967a15d0c826b5555d077de18d7293faad04e5e75e3c99f38e10561c8bf976942cb55424c02f2d268939f2132d58ce42150e03da96fd3d205f84534d4cffd5996d0c9d84a07273d9c8fb772582c7d3527a1d4ccf69d10ecf0a86b02036f4a6556a59cbbbde564311647e5955a3cfa439bb518b8f696f60f880df7954d2ceb6babef02d7d615bd67cc1569bdce271af7203bfc97839e31ad517bc587aae3b098cfd0121029fbe337c0229cc03716e384bb45fafb2c0ad1642f1c209d52002e370dd28a774a82160e3f5ee62c4c716e4eb6969e2772c3a10f974b4fd127edba21da9d49bb3a39b2f590e12974c16a8ee4ced9b5bdda422cf2e5b08c1e4403a9d7ce3c906a36c1a1b598cac6c79d2edd33eca25cf281c6c1fbde5a1f93b18833d9af84e0681c8a6ab07b16d27ea4ae29b75f213d7dcf64e835b5ad3ce19dfe44d (by decide +kernel))))
       (merge
        (merge
         (checked 153125 781 0xa6a4f0ba4f9cfc7888d1f45f0a4e8f9106079d7ba5e8a4050bc7e3f16b45fb4c9bc2b573aa984242de9b79f644621b75dda5a6bf79518595a51e64350bd0a0806ce2ed12e5d90b4f4584346df2af5044789a46ffd9cb4fa5a1a5217aa46d2724fdd96cc4232135f557d79a0fd003bf78addcc98ae3c9497dd734f4cade5283fb76e14df9849e73285ee3746e920a5f79ca1808aa410f95147d086cb6fd859a45ef38510f3e4693d75ebb6f57f51910d74a4681eb91ee270fc3beaf2a8a70c04db2a6a7d3c6ae552b7a379f9af3c3e48e8c067f351985905591189001da947472e7ea85dde211ab76046dc8f795a9f6ea89da50735fdf4fcbb5b917db41d48536c4b8b16f162fbc26891bd29621503b69e4f26aacebf42c8f00c5857c2ac84c3b209d962fde13c7d9091f1d5206bf7b196bdb25ed733fc6a86a5eb873aee7eb16fc47c28d953da367418e6f6d1e8e0937373c645eb2d67dfe58dcebeee2faaab557fc58b5a3f35b7c2c8455c8b2610d98bc0178c46e0d30f26420b36213e12a368c957d66b6af532c962fc6b3a69700a723b24dee75ebe5b096ecae62dca56055dd7d4dda916a10be9d9c03cd37f96e1fef978e0f97181642705715fd614a540c8afe2bba937e608672ec205ef868b8a210024fc3501a0080fdeb5b55c6ebc9061215354b9c8dcb07c09364a189babfab21b7d138a362b02864adb78bc8618b73dca61ff58506c276821f0cd1b10af2028de452108cdcfcd3a9928f07b4aae7ec0d3d4b4ec49dd295450ffbaccf479b6c3af5f9043 (by decide +kernel))
         (checked 153906 781 0x25134ccbd7adb702f9d325f549d644a81aa658942a73d25a8b57271854eef0f53f2bbf374a235e8b303bac5a3f421225731c30dc421692010f8eaf0056ec641dec2ebfb5dd7ac0aef0fa0d6f445e17fbcff96ea255e0cb3870c65feab67ccd038394661db2d434d14612bbc5f275e9dbaab830b9fb0170d166dd0f763bba10dded30d7c492fec2c64a8464eb5c0c224d7b8670c8240195c6caa2c9d30bdb254dd24e8d61d92dd6617e742d1ae282e2d0d135b62ee20ffb6223f7cbc67d8197903e15981a4150dfa1cf57772f1e9d978423ca96978277ac82391d0ff76bbc4ac6f6e205ec49d1af3535922ef14acd8c4119069a3fc261c0d7a007a4cc69c51aad0ac98edb0054eac36691cde483244e9f72292be54374767380ef3dad07d0d6fd86bbd35ad9b23c5bbfbcf7d53cf1c7fba0d203a76128114bf98ea279bc3551d0fead915cdbbd69688e43dc1e2334cd41003505915bd6ba137d9912160614f97b3f12e7eebc4a47dbf731f0fa5f9c6189e4b2c0b6b5215561be97f2b3dcd29e8570bc2a1d22114d1a7eb49a29cc98754157197589b85b8349ff5d6078206f14cd50eb6eb572d67aeab46312bfac9fc5a5ff3150346e606d00f33f35620264cd856f305468f2a3fc4e5f8f66a8d3b4ce31585e8d798739e8b161e6407d11c240b78eff3e25c52f81f7dd3fb04bb3d3a2debd83c7e76ad3523210aec0cb8823226291101de0554a6ad35bcaa95e4561a6bb9c9dbb76f0039feb1a54c325903027edd3d0463f2769b342811e33b8fa (by decide +kernel)))
        (merge
         (checked 154687 781 0x27207ffaf16187be96023bf85a549e0fb0665f6d836d9439f179dac2d0962a598c9992d9cebf465554fb0f7aa996236105b88335078977c5b73b6f49e56847ed69340fe1a52d8b56bc0df2fa11054d9f8d0a1517891f4a43db2a6f275f111ebb5650a6c99f9c72c8c63186565ceb1e5b2d306cd40250dd25d9ad4ea8451466557fc1cee64701212c304f3d42adfb49e928294a34b8974a4625382dc00ba2761d8e98c0d6e6d4e7875b8e980165fc8909c5b91ed1881f863e6ee2282c031dbde0904a3fc2d86c8ccede37e661f2bc04e5923911726942ff75d6fd7d256de445e4749f4c0867c8801f4b4cb5175953b7d44c791dd0d1e335b4045dbb8b7967ff04cbba8799c784bc29f67b8e863e2c5fbeb9f88d8ba17536b72a81b40705940994ed03d403fb1ed554f970d17d4165376e3f1d867a8d3018b916729b012808f34f54734745d2e7267a68b98f24490bef58619d60448bb7e0ee62ba8b386974a26411f2429a224f6509163ee7a500bfd1079aa0c0b1fcb76a5112f9c0a79f131ce8952ac4b6c1bac7c5b3518511b0e0f34f52a007f1f27b3d703bd07faf417fde83c1df4d2d72658c0abd195204c8940de500c6cd0ecd9feb7fd683ef2725eababd80325534ddc256a7a7b95f0fad8f4dcd030b70999b733370c946541bed60fa3242ec4859d5b598437f429fa90e7c34bf2b37454591ab99fcf7f941cbdd7e00215adac70e7c2c70e235cefac29d2d4b2d8b8c3d5cc704a0ceba2ae349581d2021899c39a1a79546035f31a3226e4ae94d9fcf059b4f22a14b0e99f23702 (by decide +kernel))
         (checked 155468 782 0x5ac48cba08b48d7b055f8bf134db4928a13a41387b721a8dc923f69e7e184a1b4cbfb74d1791352059eff6e50b1e01049b886282b764faec02120b9fc00333f95ffdb258cdaadb0988c28e9908ae6f0f3f35d92ae83c6a27a857ad6b4beebda057d652f7823ad1c09fac0364ee07c767dc4b3723242be2b18112caed85d16f50257b0a31991a9e320402b272838deeb9eeee3da702e21382a64a22d7456d37d0690625ef6509bd6534fc8f2e674fe3613ce49d66313b8b3d95f0958573f7452dac9882e92f59f5b6ba373e240d77ebc77540c06291981e7620b8f99d8b6db7b07d48135ea1552835e6563b171f99572be091735b6453a684d494b17a374e845706c83fd2d857541107f14ff4a1cee3ab6a3d9734862dfbe3a57b64421f84cc7b439746929c50576ac2f1f328f8a990901cc34cb3c382da7494014e1326d0895df01cfa7ccf5488730f1253dcf3d04af3d3d46a27db39b030031675251c014aa30eea8b3c9b67fb3647c8319c1f7921126ad5e3f28c9e6c8be2affafc0b573b2dd804925d923e966693ace6c685dfd8d87452333efb1f3169a453e557ab3cdfa7a809289e10e833ffdd15adbf730f773c3702d3f5e9ee557b4a6ba8a37f91e389aa7cc4c322286dcf1d906de82a10b732e0920013eb268fd319a033d7873398fb1dafc387c35f71d8cb7f871c3cdb7fc60e448c9ab96aeeea96fd916af11bae554c0eb6d186cca24db7ed7da43815f4ce89d301666ae2c2be2ec75579ec6b1b159984989df99aca6dbac7675873c0154501ebc56dc229eeaf1f26829776f2ebb5503f67aa6 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 156250 781 0x300e055d216ca1a17b58624977a26f9ae0827cf634ac520643249185abcfb2ff5578e5e6723af5220c34bf6a74c94780949317dc9a261af93ed9754802d0bc0c234f3658b9e83ab062c0190d8cb75741472427c8f112f7c2c749075c6093c1327bee07a110750e61e455c7af42b4ca8d91519beee0bee2b679ff93af8b0e7839b1aaf3f10ddf52ca1f7ccb7cbbd71076e303fbe1730021f8c46fea7f65061c50a35c94aae83fb61e6a0ad471f675c79ecebcd6e9aad2aa40b678012c9b88419e325fc30fc458ccac95804f870594c8514a07a0146dcbe71207d00c1e19d97321918bc522b7a4d5e14fc7c8c5c5393d5cec3fb33da8ef78cbe916e8ec3c525415b38a28ee8dcb9d6fc554bc004fcba3e31e30ccf8cbe43f3fd1d0bc988bb20c8b907f12639c48ab865a208c9b3d08f3ea03e89e15c7cf8b652af6659500e4fe13bbdb82629e4475247c1378064368f8646ae398f8ab79056a494490f263dc51f9cac6f779e45fcda784c8f5873cb1136a1e89f472ce31755a560c4d6db0704022173f2939a15ad19176223c69adaf97a3187b8fa453bd14bd084f1d8453535f1d8ca191b60e1bfbd53ed2f2ee938386b8d1e6079a52072ac69b42e22468e66a698d7f42d92d4eccbe66c8bad305e5a5dca7c2056692dc446019efcbd43fd6ca11465442886360e6d9b2a4f4e86bf52b06a0d81855104ef7fa5c128205e06d9a1c9efade579e2df85805ff71b9acff8da2e83af0b7caff96dd5d7b961bcb0bb8a7c8ca50a40e5537e483b7310aa36c43285bb697720c7af1f5fa6a0e8 (by decide +kernel))
         (checked 157031 781 0x85880ec1ded37907599f9181f96bc8e087dfaf9bc9c186a999d2cc9e7faf20d5a11a73faa5ca93ad36d64c36f96f03944a62145a678d214e4af3008ddaeda9ee8e639454741ba289ad7080cd98ab348069b2609c31aec81fc2c93b1b151d122255176d19bf0ded3a8b9cbe81f95a6263c2f7a2a1d74b3077dffe6730e190e97091acb8fcbd21ce5f1a376dc986a1fa820e3dd7459523706185640c5b107b9431680d703c161f3d358711dc0a0089c7051c6dfd6ded73b1300f2d000499f1e3329be9a800599901a541e52b48cc6ac4655ebd3fba8d9c781cdc71feeb55fcfaad207b0b054252df1935bd90f0fab5e7bc555f61e7b8015ddb421a77158a9e4717081237868bd9db61a9840fa119233cf9ec9416ebce8059d4e40da42ad7c6009e6309829b77453808162cde8376d881106f84f4fbe461a111d9f99f683b6f8cc48a20c9a61c480645796617293975155a67e05a6bde88f2fecc96ca4e1e72bac1302ce03d3a7c0b4c0a3582ba0a777047d07931ee691097e6cd981a8bf3fb173edd18109c88d9a66a568276d571a27e1c34b7eb105f78a2852188b00df8bc69d4d86da09dddc7d5fb5957650a2ff5196c50dce0c9d52caa55078a90eaa61dcf805fcc87d3aa0bd6f2e3c4321709b1980d7bd80df262d5fb4300da6abeedf0e17e0050530f583e640d20a99962f9bac61d11d834e46f093134038a30a13cd699719af0b12f508b8e57c4ca45a1a665203676fa6c79bff43a87ffb8cb62f3b94c3027072e313eb14fda5dacfcb6e81c6aecdb17cae7fbf1bbf89d005 (by decide +kernel)))
        (merge
         (checked 157812 781 0x36efe1f6d5a1d98b77c0f2650410e588c8e3e2e1bf21dc4e371bdb559faae149c0fb8a6c89056bfa4aac9f90d56549fcce10d480771f51bc4d5ae48c5f4e2c94674a424f28edada9418b7fb07a6875a5a8f9737acd8caf9bb95b0f3292da54daad6b11d7eeb44db058168d82317a27d6acf4e15fa2ccb9daef58db6c5857c02d93c0dbaab59ab892f427e492d7bef6aab96d0d385ab0181a90e0c6d879d939d0b673cd2dbd4cecdd958154fd9a120fd9d4c743746f2c5bf0762ce6864fdaee53dd932d15a039edb8b8d6caf47d2c06e654c0570da6e5dd2af6df831d6c5d1128a1321b07051da56264df3e88b65aa3fd093e59770ab7c95ed7df1382d8921725313ca987f512afa55a61980bbc7d81fbe0e1c88919d8ff640d3d856d704fa7e42a933bebffb57bdffdbefff1d68eeed521ad52a28e30b26efc85518a4a7e6ecc124d4f671663615c28be8957e52fd48f451f30bfd7dc33d0dfda29480fd10a322c7921ffcb8cc9ce0cab0b3716a5784549dc776d2acb8353d43de23c82d46f5a6879a502b82fe189c4497416c0100893fe0ccbae9a5318e13faaf6ae10851cac51d69272fee18cde5ad858616283aee1181a80dd4ed92359f851e87e28240cf7dea55126b9a6abf705bd2f5434c5a607cbff11ecc6162118bb3517cbe6a089894064dc03bb13c54425023b2a9f08d736ab2bc7cf4644abc85feeeeae466baac9f725bdc7bdec6495cd44a5f01311261e34ccc49b40ecf5478390e2d88e38dc32cf8f273394d6321db115e1df0f6c605d24ddc574514bffd8b4653645dc220838c52ad (by decide +kernel))
         (checked 158593 782 0x1c0f805567f5a01c4cbeb7ccc6d38e4cc3b8598ebebf49b24a0a23ee7cc9e8709aa7a1994032985e5d46ad4c0cf171bc3a457836c692c2e3c2a29f6e239996c971f2acb587107b7dd4acf01e12e6b3ac04e0fbc5767cbbad32b8586040df503651b0c476821507ca95834d6ef4c645eec76c82609ff68ea1b2b4feeab2b47dfb0fae408cd128d24acc14b0bd3b4777edd6e98e0b104dc12d7544bb5a5032fcc0cd383d3339e80c1bd0e47187dd0ee824fe643afcbb56316a585bfc5455341beb0e27e0d6cca8724942911d7983e4db1895c8f218a24eeb360d621330662c74f3d6f5f607594e609d5b6d3b78080cb297424a655f3eb2bf6d7542c3027b892a24fd5fc2bf7d06a52ee628560ddcf17fcebdcdbede14a1870a5a3c7efb1cd7fab6b5b6665586cb31450dff2e51b8a263c85b76aaf2f9a4e5e30a3fc5e033223d19ed8d8aec06f1269868fe9d176be2e705ba17b29a2f0eaba8059ca277b9266f53438d3113fdf18cbb03d380866dd9181bddcc82414338a7364569230eed611f9e6a6be4346bd432998ae4aad21c379a5765218377ca0045c0e22658863421090bbc5fbfdfe603d9b1e778475e2dd0e5760b0a49ff9c4095b8e28d78cb614ec3cc006539253eb4e2a354436c0059d612b3eb6b57b285e59be9ad703c51e7fea3e972d03a3fa15876f1c38533fa1c54f4ec146781c9d76081916c1a0b8cfb029883d3fc7fb183a70fecdafe21701d7d73ebb6dd0bd0dace4cc9bccb3aec125d181e0834af72a323f425a9ac974b6ff30185bec1e (by decide +kernel))))
       (merge
        (merge
         (checked 159375 781 0x1405ac6f4496217ec64ffb6c3a38ac0368e36ffd65690ad90071312c009e2ad35d090ad70cc23c02b70116a8b24fff5a6f254c69671f911b93c2c5d3e1a3564a9db4ee27a6e08d6619ba38d9c5be0ba521d84c9b22f0f4b30217a03858ae923ae43005bc1b628c47894ba2114706d103ac3a9250b19e48661cf966d0c6a1fad0655ff4a0568523ae737ff41e666836ee13f065dc990cd44468450165a34c91c1d89fe2c70b0d596f973ae526489260e0c26b1403ffd389e7eea3bb1663b790bd80f2249a5ea8fa578888feed2415a6aca98366101438237ac49e230c697166bbf7df47b76acf32ce77e5571eb30efcad3884c406aa606c6f2e34c94254acba576ca663fd70928522f293d5890b10e3d554a0a4d135034c34155e9f513729a5666fd207dedba5451edc5d4e1b05ca2249ff1fd67b95e50666407b6afba826d1aaa2cf10f11529b2b0249b1d788856184134c8abe349053ad68595018da2085fa0fd0abd287b6c796bdf636a6589dbfea18709d0ef56d6d4c15092aeec9e015ee045b814c33a9d94a1f090ce187b5514c6481c3cd4abf54428150c2152226367ad31c6b477be9e6a34ea1e63bdfec9a604de42fe3b76dadb2a8db98e024535d7bb40d9d9eb6c1b3cef62b1533dda1231a1fcf6dc4b1264a0e4cfa4dfe479c41595f8141815770c71868c933c5a82682e144d693ab890e109988fbb57f062ee954027b31c175703dbf926c557913409f9ff6a0b27670b564b7fcc089e2708366d7a5d2cbe2730b145b18956a09b02ed4b988c0d72b11dd14491019a82d6a6ce038ab764cd18ad75c24ab72 (by decide +kernel))
         (checked 160156 781 0x5a96fb165b6fb5e0e3f12199aba3c9d76f5bd621ced2872f2bae6d44f25f5348e9779838842396e008e924f35635f59f75f3a8548d9c4648c2abb0806fbe6fa6ba51a2a4ebd57b3683541c603759647a3e6f668ee6193d3865e85b04688fe7669aad0984822d3d54f6866485ad9cdcda6fdb38a008f726a3b7f1cf4c449b8c7bdfc368c081232a4ae8879f309a3ab36d99c24d5a5f04ce4379f53b7d28206366ad2a3a4c8d5418b6aa844b0ff8d49a9c8209619d20f027b4ce1a4c16d7dc9cea1d5ebbd670990dd073bd07c7253f4daba7b886d6cf69cf65f7a01c1a3a483046a56e89815114081717817adbab42d5e0445847e16d9ee365a9293b99ba7dab69c1620e3d197384054be28d9ec631145ca52f2c3efa8cf2980788546ea46f250d00a8e65eb201f77d455453297d032dda0aab2ba062a6ecde770668bbb16a89a81e58833423f79b563b2dc57756babab854cfd2d989a22bd5abd166809d0e5121d2b84cf9fdcbff3fabc983bfed9cbdb234771c719fe1453a43e80586afd9f9b4db90ecaf066d37b9323c9b8147f1ba023ad35f9bb19d628ee3ac244d744152fbe3ee2a58d9520921075e7616b2a58ae78aceb1a9da7dc475630022aac2b98ca531d0c8e2fae02bfef9fb38bffe7b30481c0062f3fbcf52d12beb430c1a6ba99a4d6db15005e6221e43d9527e57c499aee9ebdabe1718fa61a128fda0bd7660ed0f497cc380617bc626f51160b61173ab3ff1f0481bf74ea0f78559704521942c8167f2a83ffc0ed5035618a625543bf5371cabd2dd401e9c17614309d066981df4b9 (by decide +kernel)))
        (merge
         (checked 160937 781 0xf710b769ebf3a3ada43a91374fc0d6481251d4b483d50840d388749af130b5a46d9af3aea64c25eb2fd8fbe7ba8552679861328525728c76984d143a9e712075b73c87054ed023f7f109f02ac8e0462437e17a0f7b178150324351b90a010ae436d6aca33c42e1c9ff5b0eb27548b53f74818678dfda2d4dfa2fcbbf658bb345e66fd28ce68596ac98f83c40e8274162a0a2331f94e8938d09efbb3ffd7ad26403a24b8318fe8cfb876936deeef36c58bb7c49ded5899502db75e4cc32d1091872c7b9c6cbadb362f250e25a0fd829d7b387923474127781fbe06028feabe9d7616debd3975dd0bfcf419a1dd1b668768a4344d5f820bb3f64df871c14afb6f29f859fd8f39ddd9179c55d8c3bb8685861405db588121f88f828486b8a8abe8003d42a3fd8f445c5c0abb6344c68819d094f8c615c69a5dc6bd3f59475c026002cfba7548ffe96f94d26a876dfbe38e83cc33aba47b36bcc89a88cda90128dcb02da73e5148d1a0d950dbe52fbb19192cee0b59309b5e1343f0cb9ba1b1e19413fa1e70b836a4a583af234ab380a7242950974e4b7c0f82cc3c847d8e1936aa83a7943413121cd9c8f4716fb52655117dca880c41e668580d52b28896fad5fdd9efd6a859a152a1d590f37fcda780dff17915e18e6ef88bb876ece830a0e2136b1f036f742f30ecc8323b6bc1e8223454eaf6648025343bdc556bd7f00d5416ace3579d1ddc9b255042d31b23612c8c5b48a2c81b1821055f935b50d0b5ff9cf1fce2fe3505ff4a6d5267a45ae05b7a0b859a2b8908c (by decide +kernel))
         (checked 161718 782 0x667a1ef59f4613cf7ddc94d97e84062599e957fc2e99a4f581c9e94a171c60727d1c1820084d62f1b8c3ad8231af6afec95288144da478f69f05fddd30ad0f5aa3bf6009a3ad8c44b175385cf1cd20954f0fb500a0e9a064a72953cd6044d8b41955cfc731f6eb9e1a1bd64c3cce23e719f160eb3c96383be85372ac6ea1b7553ea0fc3ebea85b8e868a6af139d1f9161c37a61d1eef430e8991ec9b7aa0d2e6054b72a47f46e3fd6a72aedda71b54447065e3cf7418ac5427e1dfbbe8fe66092ad3da2d12598b0aa5bf9a6d830d9d1c557e9926b45c594ace724d424fb2f51fc951e6e834223d67bdc87dbd8f5ab419ba76c0b49fb995ee2846cdbf7eaacbebc1ce4dfcdfb7df7150b6a04f888976fdc0a3d7a897305163b05a9415da1797e0ed2b3663c7e808761365afed25bed129210054a41b6ef322d1887442d5ed4933f223b9a67bc6db41f81f622fbd08382d095127526916d7fcb4c26d94f8c9055f55e905c37bccf39909899d552e47713aae433201665a5b6f73366f4baaca7bb227df41305c46e40f56f7283d627c185da581dbc632cb7e68329ba8b2a5e08c365abb88f1af71e152cebafab1a4d0af0e66eec02ad583f35c30910406b7a73096307624880bbb1518693a10352fbfc814e435d497421e98ab17e5f069eb6aef3a58a1636a913eab937ecf6fb8e6e0120f1c086b3af25fc7a3b9712d22c8a4a2992200741e7af2cacf7bfa5d34b0932b38e8740a8e92904980fde44957ff2470c70094204db0e620891141dc57126e4d43e66c0d522 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 162500 781 0x4e61d48b17810789756fbfbbe90e7ef8b018e56108599f1b6ff6d5737629aebdc73b514773573658284f23db7a84b1b845c2f12eae8bb94da8ed9e053477a61778fe0677f33d96840478e2701584df42a1cc80f9ccbc4a3f16d508cf700db3232e55b94ac9786c0f7e506693a75c200338e4c6809e01e05c3280ae99a8c75df69613f1363eda5cb008b5f15c41bc0ae933c9c3b0fcf6614107218e2bbbf728a60a73c963338b1e81e8b44bea070ea3081f04228b005db0b846917775d62f8c63af2f6eb344534bbb530014e34d726dbcb39df51e43e7bb06b586bd14a883952ffe4301ede71028db4a4c97b48af8af8444a45357505fc2887fc1afc32cfc7257c8ab95b97b43531efa8ca38876d0de78364f2e705d73ff42333b48660d3ee143e244c7c9a14491482170653273a98306a9b631ccb1ef59f217b6e711d37233eaa62faceb9eab25d72fe76eaa3637d60859193d8a92aa9ab141119196e2f4bbb489fc65b959b293bb5a82f57db9c135aff580c8e2e19ee270eef7f28c1ce0e66de76662652a89bd0f4abbbc9a338b4541d364ce3947fd2b190e866fb7b33f84e36c246024aaec760cca3276eb99f42f8651161d543c70e3f67b0e3a15d2a29d36f5ea56783d90c74438148a8a481ebe4a13b51b486b7c2256caa28eff9502c97c0783755d09557448ed67731b5cdd434a8a5818303f0c46f0e9c9151d237d232e015e48f2d5424947c3cdcb26bb6e6d65498a131d67f052296b0166484f908468917ea6324e676789ad6df2ac0d2cf8fb879d0ef675a4 (by decide +kernel))
         (checked 163281 781 0x95a03eb3880a3fa2ff2cf7dcfaadbe46c96401c6f7f3f05515646d965b7a020618d7d7705aa5e0a6847ceba85d4d1afddb63e71bcf09774c479c33bb3925bea41b5fcd2a310126d1e6891db3468059147f1e64549efc63ef736bb66e96e124ed30d6c1c09d7dcecdee208cee5ee5d5ac8fbdf9c7bf3bb43257f6e18cd33905fe215814401a9e8cd1210757c14e6fab7cc3f50ca15cc2b8c3f5d695bd2cefd978443d35686fb454f0aa6ab8e9277a8ce4dd976e3bb7e56bb142b58f44ed14629f04746e62777f11567cdfa8222b06533c0c29fb289dff9c62f7359015af7a8582d2fb2a78c11cfda437ded6f368215bbe8d65343b8d4d22f03cb59a954ef45fa75e14a03a038f62bf3ebf943d5d71bd15d7618ad10879a950e5510aeb6e405be1f772919b8230fa52658f8e2226483aa68a17a30be592bd1f7bfc9bc600801199157506fd968b49ac2ee01ca4bc8f22e9a30b56bcf716078d810528030fbd4d51396f75d51384bbf55fdd663493c96455f497b83c3d9c69eaa927a20ef6ab4cfa3e85022569c600e2edb60e8cc83ec8dd08445475f3f734d9b10202d8f3246b3076d750580178557ab717f6ab67e87a378ed22d3d5d69e776e3041c78474f29653e81ad2068ff9880b4dcfd36ee0cee1ef497d4f0cc165b73e6de2d0044f7269da24bf18d79862cf094d8b27216357f62d5991bc119341d0cddb0e82355813fd9e6b62bf6aedef6a06920ce2f269990758adc5e241ca16b0155ae944c5668d5eda653350a5812f17fa9e4bde (by decide +kernel)))
        (merge
         (checked 164062 781 0x141cad24c1ec708330eee85272c278a0f2b2d6c897b63bd3518c4b475094c933cbe3bac325c36f6490b4be840077d8de8477aefc3389877b8adbbbed35342797d47d2cd90abc57597c2e1d155b7b179fc0f1310f397b73f74396fff0e053295ef3bec436b2f5ef4fc2d187fa8691ae4fa3b992812bfc4c979eec7fb862b209697fd2da086e8b3938e96ababe5a0ea3d9d4491705ff5b1c2bff6dbaf67cc7084de560be5df795ac0992921ad4926fbe6574046f9a73f89d0da4be6047816011d5bdced0be346354bd0547aba4ef2a4edc0fa6299f6fd3a45675c89f891004eb2053bb6b26c27b7e46d67fd99d27ae233b9c9cbfc9275ee081c835532ad7d29ec5d197b6a76a23e4728e6827c7a1d5b5cda461efaf7ac5cef4ea71d42b7757ddd8c0a12db891b05b5bdd6a0cc01f8d828aea102d2fc8002acc6049a0049c8d3067525e5aef2c4307a01c3bd6375a8eb600564ca005a3b1e3cfe1c05d652c8809a1d051c415e203971d8a83a0d6c12c23004ab38242310506db6e5389844c7b174d8c400601d19d07e3f0ed13969232eca51331fc3ac32b7faf709a74d6738365628582f16f4ac5c53fe89dd791faa0658557da61608f69e2fa22bbef7b9c7ae7b41e7be7e3597166fb1a50c4e7682f3d38c6dfa392d2b9c0aacd72488365af7a275625ce51d647f11d88aa282c46c265d8113eea4c772de7aa167f03c714c49baf046b1cee5ea0063604a26c9a65e3a57529114534cc9911a942fa0509eba638ecdbb74a74fad79955c7603743805dec25759026d530cf77c04dc242b3bc09e1d3c (by decide +kernel))
         (checked 164843 782 0x291756a215638e9c28895d5d88bef3eff98ddd3530c39d73ac7975e91e76864a4011e4feb435da5bb4b6a5cb20d4b526050e078370df41e4f795d18bc55aba93da4aba7458ce3b84817390fd753741f66f6b132fcb4cfb05ebccfd77ed9e76de6143e150aabf65086645e84428c6e1f2d80456d8492fe6011a85ff61dbea313e6bbe74fc06ba51934ce09ec1c7337d55fe29b7b56d62d2fd077e02ddd7fc31ce0aa5cff36d5ff65cbb41081d8d7134a5628d912d6917c18f83152b17acf88b85d78e0f007606e5f09f8acc8bf8eaba813612deb782499476dddadfacbcaf65e5af41c6a0064d09d42f525aa4af8d468fff994c0bc05fc16faa08ac557f685fc67f44bd92551a54a40ee1cdcd4457a6eaf85792db2e440fc70c4fd76d90cd43ab0985ef492a8fcdc1361629cf5060402dbf898b3e00ceea9bc7d528ef474d7384c8a4e61da812675b789ae65711c1541ba520421bb182606fe6fd00b20cbcef01d1c29d85972564fda52678c2073bf8d6db5629c4d5022715fce5ec0e409420f1b9425ce8e11f7394e0021a6164010682baae6cda88b5f84bee821c891e46fc8f35d8cbd9dc81c9e6f36b0ba5d7ba2c432898602a5755a7ffebf41526485b38b92ee2ce0db0f3ec72aad99164bcde47b02450244835077a26683b63d99c7bdec717c172ed63444223f8e8ef8a711d7577bfb77fb3cd1c50402461e0805cd06264285780f0d349c45f4f5bdba0f2ca438af3dd1b86cc7b0406d5a45feff3d322807bc5f10128ace72b5e9fa8175809e4221f53528e0c319ee2851ae090388562225cd45ff4fd702 (by decide +kernel))))
       (merge
        (merge
         (checked 165625 781 0x1909c93e200caba9d8095af38957b964e7f29491411894161c5add59d8512bf34f937e5f70ebde0c6ad6f8002365f346c01865c9516f424ab108fd5f0cfc9f8f529e251d938d683a5c372abcc46772a24794a39b553fafc5386e3f486f59536dd76cb520d0baf3fc2ae5b91962ac5cbdb324996d6a349e375e206afcd02c7d554aebfe9b2e4ba98747577fec5fa7eea0d2eb86a0121dd6b75ccf4bbf7da39b4ce522ef3bc4fef8290a539522b470dad8a80fba0c67f5a5544ac0e30aba93230b051631d6fb9cac9ce3bf7960ba41da7232ec4335a976a0cd29a343adf5d06d75db1050a9acff1999ffe5c1c191887d3a5a5659cce23a6cb38cc7d362e7da099f12339d4514ca1812ae8af0e426f5ccd7d6e02e5ea13d0e1c06c14dcf2c2c108ba311563fca02ae89ea4a5dac4d6d6461481610f1f5c8c11f1602eb76ac684365363ee71b05f969b0c4b9cc9e979cd7d08b0e7fd10a6e848b84f57da70d110646a0fa4ac7aae90c16b89eafedec1125feb9506614bd8c620865897d8c13758a866dbf53aa2c7d98bbd90bff703ee111598af2db268b0b1922c074973dcb6f84042ed24bfa25a3e8eb4d4d0d9c21a4517f5c55d2e63c2a2a6f97fdb23d71db3bc92243d702719ba4b8850d2dcc3bc10dc811086b99943acb5a197fb5d2e7ced2c34190559eb434e1c595c0a94aa8a747eb33cff6ff01d723984713c4b02c98cd180babc590b15af298475375e477c7947d3bf4097e649370fbdc0b9720b0174fe748117409643d4ecd53dcdfbf5e24f9061802988ad01f16c52e156b8a6daea9454e497e0eed0c206b8f47c (by decide +kernel))
         (checked 166406 781 0x75a87350e7bcd0be1364efee75fbac1a664ef2e48b0a74a9a15d3964df313a7472da5e9e6365eb1220afc5d79653a30341a0b668845cd22a5934e94f8d438916b0740c654459ffff8fb62f0f5321f31abf4309a7048250555603572bcfa9abe6d9ecab2f44627019dfdf4b3f58c58e175df03cd75311cab314397a1ac7e2d73ede2418894c084e2538ddf38b8106e91b1f067885cf3c2c7abd86cfbe7513ad3ee7bd916c20cc9f518cca61cdd0d6cdadd02799bcdd3d75e3f82182dd84426d89ea48dbd3f1132387085065a953f2026278839fe00e07a91a057975810bfcca1646cf097448268dfd79540d19f6ec6709c3405af076648c28b66919dad497f63ff318b219fd64d418aa7f2740ec4d09c3ad40a8276bd0ec6b70c6e043bf045412662a4bd6147c8bb3db34d7fdfa8cedf1a5f6c91e735e7ccf8052119b7ae3a1575bfca2112d1d330026a444e3e54eb871cb7bdfc18a7bef51f79972bb87af0269a9440d23df44973888dd43105d183c51abf873d5a5a226dd406d15dd23711a27409c516b5d51dcef31be38ab00da264ff12a7f66bea8e32435a338e416b552963610e12740041391b6aa2881734a0a6d125eb51b9236f8391f5eaf18042f97d220c6e3e31f566755266bf38b80647808e8da3132cf9fcdfe9714b3bd5c136c913ceeac970a2148359b00e945f06b44125f77c2f108910672453d9b9f1f2f179b1618df9e97b001a2767e0839ce34bf51d62ab7c215391616759770514cd3b68e3074babb9e3c2a0b05f1c39c990187d469be75d72da (by decide +kernel)))
        (merge
         (checked 167187 781 0xd7e7d39524de572e5034c3b0038f58986bdd9b49977da338c58304ddaecff971237ffdfce56f3e8ac90ef2f3aeaa5186c025edfea019f04b2e1ad09e33cb60c2a82eaac6315713be6626031a231b485bfc89f094962cade114f75b4b8dc11dbe8cb1d3c4c63bcf1eb82a77edfffe9b62ae26ed6f5bfd1b7db3c5c95548ce0e076debac7901342a24b082d54c3b3f342b4f3cbb07c131506c39a5a6c3000725a7d0253e17a235635ebc1729006ce3a1e4abf4fbc42993261c66db7a5e5dc28aaf273a5929874155ca4a5755b4c9ee98e20cb08505cf3961e577cae06cc0e3c282056a2ade17bbb64da79c9fd9d57feee88681a824799cffc694ac97b3dadc496be248f0a98183878ddf7355b0bde252e8243f71a544e59753dfb4eb9a3afba998bd18074f9081de8fc9fe2bf1db0f3f8f96ce6f505246ec8dc4b537e7a3ec6d44cccd8ff39648a9642962889bf4161bd48ea1605a29a1139bd8f6d86d5a4f8c79bb6e515f369f964536f0a70145e73794e0969fdde8a0fac659f8a28a8028f2f282335153146ead281b36e8af107bd3972c1a9ea8b562a3cde506f876ed37f67ee02dcd4901eafe5908cdcc8d3a89f87d3dbc9d7d20927ac027adf8653b2b95473e2a1352d5c2d98bfcc7e330198e5ddfa59c49b50b6c38a806c7f40c0414f9d9ab00480ccf47b02c1cfa353af60a44befb3a6194f04979f885b555c1c5a3dd39b04a494c0bc5fe37234f734157b464c42527bbd5df8c20b451c733eecfcff459b361f4abd2f1ce0568c62ca6c3b78228bfc9daf18bdbdb48ae23e03de615cabe7b90ae6af26 (by decide +kernel))
         (checked 167968 782 0x397f710a31a91eb9c8b99e7a449d9757a6eac620b585d6ef4f3da853089ee9d70a54ee36bc3af2f8024127513f4c0fffdb8f921dd35f77ead68fbdc3bb0aebcafee15c5fc2802e9e538e8ad55c8c98f8fe713b3c6a4ed0ffb9cc1d5db364aa770896d89700b2f8c8b6ae07b5c2d8a5f496bb781a7c7c51f73a21138610ead5bdd1288860611fe7522a8a0c99d01618a3e9c15973750b43163cf74603183c676782449115511545b294654dbff9142d75d247f3a40abd4ac3748d1eb5be86fb9d0098fccdb14afd792b055baf4cc3c1b00a0f47e39ed44aaa2b10450d61b82971ed39bbf12da298418f6452a8a288c4431a490344b8e8c0b4361565834ee69ce5afd3abaa372336f45e1f5ff6284be9f80f95a7b9a7915d6b35c7ca84bf877c40d74d64bb15ae50b021e62c9a662241625c8fe37d24fd3883c960842e54859e189bda58878895963f04dc26f5abc83069fc290a5d8c038e90654328b7ddf0a6f73bd250cfc57c0351f6e1215d821cd7e76a765c7d17fda85268acbbcd2f7a31da19e85d7c10965ab7f1bc6952ecc25983c548d283dbfdbbebd32d6680cd25438bbaab803854cfdd36eb81a8fc518c30e37397c86450e5654d445b6dc826eeb76846cea0996eaff43454ade3daee54eb80a28c6ecf7dfbf8ba1c5d0e58d8fdb4839df0a426c5a2bd0d2211838068e0d78ea3ebb3d8abf8e1f7ac41117f3cab192b2293bef58283c7b4e27f569df9d17fee3721df223ab78417a92894113f9baa6c6b166603295d0cb6d6e3fc86400893a4dba3a1fad18d58e8c6be266c71c704 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 168750 781 0x3799c251342759bd4dab2f23a23db10e78645fab9ee01ba78d73aa80681f31e29a3e1a81c2e8fd8f095064a8e8c49b8c9d3742a61ff64269f8593d7ec945beec10f0fa450f5a3a7ca1f9e1e589b392cb0d3b2417ba6b05aadd6c60b282cf91aee06b7cf5e2320c2e6d816c5583d6601da65c5e2c7b0065a535b669747d11e65067737fb74dd5c329768db5fcd7cb5e6f962467c538860e209d9a5c385fbbe8e0e808678123bfd83134f4dbe7452847135f98582bcc1d3dfb3b56f9e6f86497bda0c08361b725d9a5c887034cd696f7d3a04423555c1ee19636ad36a4c1247636c320fdfd269cbc5ca9b82e3c172b890ab3818980645687c7d39ffbad505068581da7ba06c4e349333b5e13b2c4069608587175b57334708f07f7826ba90bf0811bde660564329b373a9c7ab0e691b817f5edf5676ea3b4592fa884072081325ba61f452795c891b35488f7ef83d18e43c51515206bb7cdb31d03fbaaf38b302e789f9a5f4c32764aeeb5ffc2fdc53bd7dc2767df58119adc83653b0ef58d2f9d0e1bf549458825687245587b327606d2c656f6b739d21ec0fd3bac5d0d558561760a6be9ae56f485dce20beaae0f4d1261f722a941ac6a64e7e551e674a4112794668c534b723a9ab4b502c45ff2cff03b061c8ba6ae0b9a3e9882212129bec6104b2841098c3da5e1452d0668163c25061aa80a411df56815e1eca89b9084dea2bd9471d847cb8f49def682b00f631a0b20b323d85fdee06029cfcb6e717c9c484f25a4e00ca22b60c58670de6287eeb1df7178ea6130bd40c729dd16e116cd4f1a (by decide +kernel))
         (checked 169531 781 0x1096e3756a95a160735d34691fef97ce4537c553d608abb4013be7deef0a831fe67d2c21c3e162170d9be5eed53ed26448e303ca8c1311ada8492c33b91eeba42f682dcbc33a7bfd1021e9ba1e529467ba378e38347dc13703252f0540c48950f3fc44c0eb9c1df8816188cfe76d009c56b49a4707e51bfca74a3532fe5ea768992bbc40ca0653b30d41645bd0ee9f87148c656fcaec9f1534d3edd8caaec73380c78ac13c6c2fe326f6d6fc669c178af89900bee4bfd8920db441d2ecdc90471d85d717a52cff395ae7381f36e6357325df2f7d325ed9a32444f493e791537633768e1d299686e805af397292d9ccf3ee99c100848787e76c613168a937ec83c32ed188a22675c3bcf81065fac524c41526dc3da1afe1e3ea0fdff70eee158b7dacaa9b408f79496feff68c1327f2f9edd441770bc6337ef99614d2a6f0c739a139743002cc64b1eca51984d85cafd41568986efe8297d4a0950436cdba5f3bf5150b703bffd5124bb3ba42d00bf37d302b3c82e79f0695489c04c4ed7df3005faae4aafdb6e9f95ac716b0c29aef151f5b0d0612bfc25914fcf167be3631663dd00fdf7989c1f27393f1126477d7039e4a7fbfbb9935326ee4a0a8ee8dd3019774281306f65260b20fd9713e15b55fb31c250184e40ef3a48990481ccc2a35a0a089e71e64a55c24f3a68ff61e2150a9d414330a6272f1156dfebde082f4e73c54d14347634d8642e987239cc5f4c6f3540059971fa108d5aa58465cca067e6878022446bbde14ef0d2b1b70688bfe80b4cd054ef9d55c2e49a0d0036ad828265f461c (by decide +kernel)))
        (merge
         (checked 170312 781 0x314a49f28a0e843e0820c4acd323b215582ff79d2bec9c347848ec45629d96eb9d2a7febfa6171ea69d7883e2df475a3de0b5097ddf60f23ce92c5c97472a9d09007131785636227b9763ab053b4cdc9895f86557a4a1aeeae5ef42867ce68e53bbab20b939420eaed68564eb263fe7c1ecb6a71eacbbc0f66cb48aac3b811c50610dd3e78323c52c230eb1fa74432e5fa335d435d61bf457015f51ee06f3c8644e885dc1cde5a7cad9488a58bc20cbef11145ed445b1ee6a64d58deb00fd704a89ea7cd9bd057a6afe099a9e9039ef47162b98ad19ceb4747aad517115dfead378df84e1eabb8d3e66f634fe207316e3e1d59b4c6a9602959e883f926d2f5cb6e1101f4c0ae1a7c1be871633edc30b50da703f076312125924db759398d0bfc941d79fc74b6b19369e4acf2f834cdec75a504dc6d09debfef5de5416fd196f69d2c1f246d2b9207838e1b53f5e232a2ced469f63895460e5991ef62b86026a900edd371b7969c7ff266e1092d14f9a40fa31a90db4e3e2d061c99b2e0f63f5a6f64c10364e7bdc21896e49fbe6255127623fa1eb65fcc69311d2847f251eb93084785bc6420b753ba4260cc81567f765ff2044c798ff02fc2729e2a81dfdbd011fff874233c931496f9626d9315facddb6b48b30c83fb94277b94e7182c7b4b82900347503c51832f82f7a862bca938bfacc2601321eacb19709c8ea8db151917ac7303a3d55a67d3366aa639c4cb745d6a96272dd3f2175a0be508e54a5b56fb93a56b9d8f72c26dad09bd3f084831307bcb7849ca2c185e4821ea89a8 (by decide +kernel))
         (checked 171093 782 0x1301c65506543a1de94a4223c29f29d5ccf2593ec0b3948d87b7a45567dab9698886adddf5889381230d4d3c780dbefb1027968e49a6db361364bb2d65437ff70f11f7ccc7d0d1b9606d9d5fe8c56f4c7269f57fedcbde6edbb9aceb811fe93fd118d0e31fa7b477aa26c165cdd12d4a8ad90158c5aee825309fa2b8aec3e1eb47d7ac3ba52b9fca3ee56c35e248b5e6da352534ee70cb99c72009c30a90d82eb5d02ed7c0bd2cb7588273ce42549938df9a35feee05e9697ef0ab4a7e75e9405d46f9ca870a452ff46a5f32c07c3d052cca747dc1a01678cd0d8f7bdcf926ed6677898606bd01a551e0140daefe8ec745f8a32edd0ddc6fb4005841f251710321bf66bab99f32728c41ed122bd6c7e6b78848b3fe1ab36a0b7565a94a502c6a763dd792b323c1ac1fc2cc202d3a9b90cd6fceab3873bfa6fc34f29065b102d057c1f70768eb6f0d325680c0c1372352a5832c71aa56773ab48e7f5e9a4bad61477c46e4247dd77fa613c8a598be4c4dbb22d63b7b34b8e6fc9af92b48ec20c37f50bf0d49b73e20be92ae6dac4ac8fd0dbfa78186b4521713d5270a366b00f938f4026e44630e8c16bfd0ab3732fa05af19489f650513b1e8b9619533d95813e2a347998ff76ae478ee3b7b4972ab3ab7d064054cb92fa64a4364ebb811deb38ad491a64e020c045c4caf96725880be9abce9193c160f05fc1879ba67161881f6559ed618cac945c227143992272baac7c702e8af32ba10a30027323ca786895a398860539e14955e42f405bcda43d7640532a4b4a20017f8406924ca4fa8b4b1f37ce60a2e886e71 (by decide +kernel))))
       (merge
        (merge
         (checked 171875 781 0x16984c4f7c25609df766404940e278d2b4df52e224f0ea48eced0494c1bc5ef69c959357687ecf88c219e7d2c109fc298988b58fc13d62dc562a7d3e435332555dcd6a83413da2e9213064dbb1322a1a2c660ad935e5ed0eb8c11c13157e646bee7b6a8a55ffb4cfb7bc3241c39a4c21f2ce7baa5916fd9557f57af52c17cee5114fe6a4e300a16a06a66ab06b04107e3641a620d1bb11d7915877399d26a445562e0c78169878a32c054ad785137a252dee874cf042e47495e6cce56a145a39daf2d348404852f6dc5a2b82e63776dc3c09c3fa5eb4dbfe8c9da3edbbbe0daa432e259cf3f71bc6db2c1e4959a979a3cf4e0c9ac258c9b98b0e025e91e29763f182d6b5d6e9734a47e2871c13b18b9f6559402cd2c6311a92261ed7e8b1fc9c9448798aae6d26499ee0806b23148f156e8aab4f5313f77640859a9581e07103810b2b7475d5d71f4e17873c0652cce09b7d3c88f96df2085699895e067b5345ac16cdf439a98eb31bcefabe78b71d59a0af852628f87a965d975b31531b09e51abdcd126f6ad49191dd8baa4951e55c2e8f2ad4a602bb5851ba889f6801b696e2162e0c8385d352c02453e071b7c3cc7e6f564224282a81dcaf138894527be6443ed4c2f6439dec16891e72ed8a1e58a740596ea785dbcbcfef74f6f48d00805db59d041b6f147c031110fba5ae8db32d90010b2b779e927f274b938efc951a8648c94da2a4dcc7d750ba5b31a32b2dcd5c38e80ad065458a7618a78fa86f5ba7fb607e745de8c5f3b8e0988df14cb9580135ae7511c3287a0ad06a9632e76 (by decide +kernel))
         (checked 172656 781 0xffb8f287c5823808ccd53cb1364d81f0fbf7a2fef9756502e1988e460fd6efd94125d8d9abe94cd195bec5664ac26c988a0642c13eccee8a614bd63b07b4552ba6731a5bea789e8c5d18012ee8b7a6d680c5ecfa606882997c5e037201cfd73f45a7b6399c9d2b2898921085ecdfbbfed82132258714b3f0ecda592064e46ab6b554588d002e8dce5e64516bb22c3a40cc2c0c607bf060869023da68920cba3b4fe6ecdbafa4c3121f7bdb69574777ee5761c01da57b4382bbe3226f00c8d46635cafe2c1481883ba67a68bdaf6d0393db3222ae279ff89ac77c6b78542d7176652c603b3f3483e080cecb7b286ed6d83deb9dd28cdfe32ade9842e4c9267de443bd2c608eee3f838a2616a2c515ae0a468574b3da59977c1d5ace460bfcbfc13f3662b4ebd3d05b95095d7690d9071cc75236cfc0f323defa5bd1fd12c604a7d801c5b59dba6006633e58ae613bbb1235edb083507f29b07b5ae16d912091a99f61bdd15a885d437ef434bd4b9fd1ab1c257b8c9b99e8cf2dc332993cbf911377bcc7b364e746878cc463ac541c77e0d6662819ab769389ff98dd5245fb47e787470e1005d3491a5e227b3f644cbdd7d7743d2cb35b01d108dc1daf1ea06232d46e3a244ea52df86856c9fc26069260b1e4497bd111483f6ce9e5ced3606af44df949637418f9317c88e3702aaa708d16c43dfd021ac2ef3c0fcc699f4f8c8fdc854587b311c2a552c30c9826ce3c43456ecfec5917d00ffa7c62f93011398d2a683bfff410d7dc7ac0b582c686a4609a (by decide +kernel)))
        (merge
         (checked 173437 781 0xb4020c382ac0e3c6a74cb0337abc3e016cf19f3fce72fbbefe9769ec7861b480518b9141cda241bc608d00bd9f29ba0377ffd7bdb74272512b0ce603ea72afed78227ba89ee7b33f49fe3ee339497044b975a4e2ece0d960875b6e7415de86b013c47af3a40af53e599a0761416de793de3050696f7cad0dffbdbe2ec82b72f7d9ecf76d820a6b21ffa70c28f64c8283c155585693bc315d3601043f9280784499d8b98b502d49de817d01ec6d9e9c6fbb0a0d0b90f2b84a8b9a1a831d114e282848d517025f474a0d6556f8342e9b4062964a432ad2a03f135bc49b5a1e83e96bc39db59d6c5de74fe36a2bf5d5f0390f542a2d29b5b2e6f4d0cf58445556753c05690e23aad42e01e7ba3a9f0c54052b370de0f6cbc6ef26bddfac4573d2ff03ba1a5d57209855951517f487a0d031ffdc4ab56b4afae0351485aa5416cc91d06f80ff39cf5168d37810b8a4e803156ffdcb11964dcaf4d013b93d94aade4b41b0ce63b6e9d9e4339500f0b7a2b97cf56129333cd099d26e982848d6928a6f02ca87990b2990837625070fb178b244972cf440e71115927515f9c1929c1130d04794f6d5fe3bd652632bb413b2941342a641c138008a13ad48e6cc1e03bd99f54819b705765848dd70cceae0112bd5f81e1360f1a7e48c8b4de9fb6d1e8ef2e3b09dae309da75ffc1111752a8a13460412e903ae95fc8e425aa6bd6935bfb2f766124fe17f18e5d58fe9d60fb7da9f05dd0f732c3ee97ee404eab23540bdafdb3fd9ee87a51db16a69e2405ebf8283fd12053c2224196ca709515bcacc08555a023be988bbf8c2309036cca9f (by decide +kernel))
         (checked 174218 782 0x13f022b5b4edbb94245a7e839f9f2bc06079c789b3396c64719216aee52d0505ec90c1468c041ab588ae8352edb0e4665b30bcdffabcb0e261078b7c1c425004e4dab0a548eccebe00a3377c54c662a83f95c2f0c14714dcf89c874f83fa3e69cce3059f784b23052c298ad78e488616af205ab5200cfe8139aeffeac671dc319824b17d2ba506da23277626212b55ca258d993c3892085bdf3829c2383555ceaf4ababdf9aa7b4eb2abaceed615f11f18aa29c7aea34e788ba7cdf9cd660bd6ee6fcbb3693d0aebfe37150fb09ab02df4b9e43f2b6a6c589c55a3d322dd88af2924dabb3e8dd49fb477725f0ea1a3b1d50503a4233738f28934174313db64d6f7840c0bf1db1c99cfad3fb51dee6929cc99b83fa0200737cdb314d9f69f4ee5d8daf0e7499cbd4ef512caaa506426ab0b20e5281e01f28ce2aa5ade404458ff4b105d50296fa55ca2120ee94834f49b20d0376825069ab4a3c1d3baf8281aab64de6c2fbdf18a95bcb3a1824f1293bbd522add4a7aec4923fa8a53699ceae5c40abf17cb3e40a0baef901a3eb3953e3784455c475fa9cf00817971b39585c6790e13340fca3f22a109f5d774ec0ad1cd70b964d8f8136680b8856c91fe4f8217d72c33eaa70392d95f29faecca43658bb6ff6b8aa6962af3fbb9aaf5d4fb8f49b909b33fdf846dddb2f4870debfd6990d080e700b7c61df5a9adda6f4841622927d47831634e256908255b838a0506f1d09cfb9c1bb55980994e570267a8e5b43e53253589b6bc19878fa7e21373d17e8b05ab6b629cc74ab1b6d4bd853028df39 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 175000 781 0x423b3cd1a7ede3a774f1def10f448dd8ec85228b00511952469ea4c48c4858e1d06c228088986b02268433679a9c822f5404a7ca5bcea8ddac5298bea5a4b733835e8b7c4d46b67596ec28ab13fb5e4c48bec924ec59639e8a9c7c414b513fd91c5d17b93bbd943aa9a412fc5d9493c78234bcb140aea55e6a482197256a7474875e565827ca64e4f38c2b36ae1e669ccfd93556f9917ad1f39c9a352d2fa3e13bfcbbf17a5997df5fb9eacd3c31165d03e958b1aeb77f292a16a46e3ae4942213541ed08ec0ec831356266c9c0b672a5c66ae193590586a8151248c4848facf496cab7b89d48ca0b2c81fecd37fd08779c5a3855c710b2eaff1f4cccb4631a0ebbcbe8f142977976d52a12a381f0f828c9fcbfa4a7e802e167d756966472d57f668d79876d2aed63ffc8f98ee4701710029aecf7c3242b2975d829aef5084ca0f1628270a4d2c1a543fba215f400149dae998fc600909ace50ed1709fb2377f28af16085a7a62302846328855c44dda5759b8019e784b6414482c1db0adbea2a37a4a57a14bc3039b7948417d9caf3f9394a6fc27d601e97bc40bfca5b51e9691c874c70b451b77005907fd952406f2d29c9a2a59bc3454f4ff76b8fb56cfce84024ba37f64b7b1f3f5030ec00311f7af601d8ab6ae56760407f1d98cb3f7f87b044f80efffcb3a5c7f2cf585ea5303eb947d023ea928cf1cf9973df4a9b834058f598b850374b9a9ea4f8bda40348ee2f943a6a8d4c67fbf478fb4c38eb3483663ae8e6c93cc67c267147b754104831b6c7727084fd6bd482d3c5fcd25350155ee0caef3a (by decide +kernel))
         (checked 175781 781 0x58f2946b61fdb5c3363cba5dede7a53338120eba586adf6521bd214c1884b17ae59c023b28b332c05c2f79d7d087eeafc51209f3c1417347419c7d235df52e6075b30b6728bebc2db36e88d45318077a1793746b7e40d6bee981b882e10f7f513f4768e3153b2ff184aa2b92b0e0256606ad45d94948af5b78222d9c7e418ff2ad0b48ba2486c1c07113239ce1016915b701f1666d0fc3750cfda67212ea631b18e2582ebe35ec73c59cea13878ddd356eeec5199e9b68567c173e944598e203a4bf687fd6c6f349a86ebe6bef35502b7700cd93945435a683d8996e9348fbf62e0bc0123be081e14a8fbd462b4cdca78267d30235097bcc254a50a1718ccf5b40c5176ee9fbaf9f3971126ae7e5fe580f04088629f6e61095c0ebc3024411ad7ce5187e548fb480ed8e9811f42278a16bb0fe7b0860b7c07dee3bc59b0ae5bf2a310d865ff95e50dc577f019fd0f92ea9b32627d61fbb872dff6eb0c6d776c48d13aea1200146ef37c865c5c410c70e6fefd20b6a07d7f74635926cb55ac6a4d711a33ccee44a56e57341963c59c073f70eba64f7576a735d8d788a9677d74472c3925c73aaa847ed3e5d3bbee99242391af26bf374c72367e95c3c5c70d53564daa5b4309bc77135d983ec06879d79261787f25cf5339b3aa78238dc3af914c34b0b04de130de2eb2b2f329897fb0a0e349f3051de2e6cbf68d4efba600ca7d2f1f54d1c148470e731e28117e4782b8a6f49cbfd4f51cfe57b46c86d2665e9b8301159576867c1d52e95f28e5ac4a970c8acaa105baec2039a4888691e6ca19b22bc (by decide +kernel)))
        (merge
         (checked 176562 781 0x2018f5a86fe709a9d552e7c19226cc644452a4329cffca569e95a4074207cf68b4148bab4a2823d9dc8fe93359368b2441a11cc76226c8fd623a324b2ddba0e1ce85fe219d848dd84a7435e30c6c1e88051e54a2ac2f8f7d2483d07d489508ef044e24cccd99ccbf23b2b23017a20eba26bebd946587d16b4fedfa5ba81f2fe4c9a288158784c3ad9fbb1b814f72e90834c8465acde43c2ea0394ff32192c446c97d68b18880c4a218d179c92bcf91d75508081256fe44df466d22009e65838a1f0ef6c77be4d6ea73aa2fdb68c18353611cc08f414422d3c2ec2c7b02f057ef9c56da605e9b7ab23bd4a1041799d611be2c139c112d5a7e7912ff38bdf4b3536ce142dd0fa1def24fa4ff0cd3d21de16aa5e12ba2b6effef02d8502619c31979492fc0a68d6dd9f9925ea23bf51e089a7668124ba3a527fa4dd3be329836205453fc5c0897c7452444b2865bdbae07a97cf9c36048edcb5d4c1c8e9f5b76239499f2193085040f59aa90acd937094fe33ed4b07fc683973adb2b4a7121b0a0d86a4bba972e2052fa15eabfd957d9b11ce0fab796bf7e063ced28540432c53a8df6678bcf32d365e084ccc134e4b91f1fb82aa6b8f1fb4db8595732ab71a95cda3a7498543b4fd7543bbd8f112be28545cbef9448b0e06543e78db503edfc1415fa493a4549be8f6c725919e8d2a3e0d7c99f6e04af0b84992409fb4e9a98a9a391982d13c49c5061df5e4e342cb04c33654d5a4e23aec8dfabbcf037187469d84e60252ca60b19892c6c8ba7edea324fb96a6bafb4aebeb3fbcfef70ef9ddabbae4e9448d7 (by decide +kernel))
         (checked 177343 782 0x267507d50b434885028223453954f76b6efc5657d8a9208a9b0b6fa114fe105164ba4d988fab8da93934c44b0e6588cd72985611db030749da0915f452766e50e323b62bbbd6ce6b0b649ba31824d8ee2e095c937ba28aae4e92721a0465a9f00171974db0704a7289f005ee824608a11c7cc90678c5054b79134250a2a03a22923efbb2b7adac559602dede98237ce6837acb6dd0fbeb2418abf3af69f0de89fc10e92efa9d3c70cef00971bd74e91f72ddfd2fd0fb0c6b1fbcd5b54b05e5dfb1342cf21ab3a2122e5e7929860a2305fb112e857b0cae7e1204a5237d0089fe4160b27705b6b5ec3017b0c4e4519fb76c42b840ce429a2d9144664193f27d2eba4f257bc031c2d8a78147e4a18727efa0a3d012b0ecb703437f3e71921471f34bef012ff4197bfe96b6745773e4d17935b96ced89f3a6bec4675824804436688d8276e393edaf2e4b5279a977aabf18ad9ea933a1627d356a3a6106229b5d62f8c5c19522cd2f53da1ad7d5f23bcfa2415599bd5e4046b107746aa4823cf6db34e171aaf9f082a3196e94f5c97ff967aaf9c105a353aa8ebdcb69864109829144496efb29762af8b00c95d981b36b1f3d98ac5cf887471bf6ef3752cc80f8702baaffa6bdf78eabd667fe82873cc41a80640080f4f9534f837618574606f421fcffcf483c34e9d48a4ff02ae871121ff3b9db649fffcaa1773e606ae88e21fad2c782559b13f479dee84dea833a08ffe386bf5e92b48f79da6cccf18343b1577ebc14b1cec8105bd50e785c278b5921945b33dbc67dea14ab6a2c12ba6f942386da248b53fb12b5c2ddde8e5fddb (by decide +kernel))))
       (merge
        (merge
         (checked 178125 781 0x3a1adeea429175155a091c139161ba3bde5d4ee5a8907bf94a6b5b6dab75db73263305662c19080a9ed89ca50f245046944606313fa8293966196da0bd1f6e7a90cca832acaefd1d54e6f136003a4d3f8f7ea4f051b4f96d5e18597e41bd4542c655f5a77d0d7fd42168334557f04db93b059ac3db1a436c43ea177108a38a307192cc69a7f17f0440fd0199fd6c67780fe8786c7bc72927f140efda333eef2f38a453f979b88238871eef7efd47f43986843866037e464846a0b9ad1858226133781369eb72513369b6d15b3e3c476687cef3370aa1ff61448aea2965b36e616d8745416d1cf5680ee5258b38a3828e5a691195b1cda33ba3f0ef53c18e96d3d411f2ab296d9f898ea533089dd50b8762646bbb36e3bd3033ba8ed88bd61a52b245322c8acee9896cab2376cfd93941270ac6457bcf318164f28e99256fd9d2113f7b092ba783d37226fc11cb1cd989b42d1904a4cafecb29b68dbb520846f84e27c639fdf8d6b34b508290fe3cddf0022f448b570db0ee270112a23419a1895be51250278e0413c969b889f6fda08e028679b0c677c2056ee7d5363d8e1ed2b22a7172505f244ced3c3a605028442dd3adb5451d28eec545807d053308dc9640c50355a40cb9fcae3964f5cf3104f1e562040dd111664f8fba9731ae5b29025f9db6c50d21a00bd04505e497103e63e2248a0af4e271c9e297d55560e4cb7d8ef8e4d64b5d3065c30e246e05b4d159720897fbc14426e2ba9305fadb4279e7f8e7642c5305092cf7d7264f646900fc50ab8d2a000409001745cbc3c88ba81937a225914a8c (by decide +kernel))
         (checked 178906 781 0x5d6f022de6f1f43ab39431a0886e7fdcd881d994f52fcb88f8c6bc7271454f1205f2a46ce634312912f875a4ca70c59bb2f57c37ebe6b68db85f46148bee7daa4fe517ba019004db073b0f202c38ff1413a5e3ba7b1be9fd0b0d09d74600dab8a3f3c7acf4a9b1a41251be36c0ea0ab4d7294e6091ebe8307ebb9a9a5b847b9b6b31013507a58290fede962bd7795471714a534f15826c07ba4bdda94d5e9a8a866b927d5bafe6ad93ed3d0abcf7a00acdaee15d7239ad1276ff34039c22a6157f964b0d1289c1d8e4d418b54473a3b68817b1507ac71b1f81765b3794bca1a1b3a30ef0b7e127e48e3daa105a90c83d2b8365fb13e6f39e5e5bad167c78d38cbf0467209866ef8349ed0534e57d07244de744ad97d04c9d5efd3711907f814a8fc47a698650a28e21b686af92546e710b465030d7df9bf5dc955e6b4693ce9c81356a05be5c4d21823a68a38fb59a9e854c0121d7280202e4c2ff1869586b6a7c48df8af979e3bda4d2465bba5dea74a3586225805344494800e44ccfa8ed3467e27e87f2d55adbaf36cd92541ea0ec6a4243eed82a506b75bc429e55bec7266f626f49208f6a4fdc777961c4cae9a357ab21c794f8ae14c620f9280f884707f78dd2172a36d59e6907b23b1d2d90e4c3d164dfc90707a712a0f59f1b3d0590521b695384ad11d2b32190f0e241e21df6d0154d58d49305b9c9775aacfac993ab5d1a7b8e75732ffb7934d5557d728369856981d342670a72d0e55f25565b658a023a25795f275ce40147c8c9c9348bed37b9c0f0513b2d87b14ca4eb (by decide +kernel)))
        (merge
         (checked 179687 781 0x1cb6aa0a9f9596ab61072e5495b6ec247d2facb92ea8539b3a39156c3987385f6225259719270b146d3541e61c26189b9fe6376a6563800348fa529d6dd12d45d15ad50233f78ab6b91c4ce1180684414271d2ae8b0af310c048a92cdba473643a9da70f1c54490f5decea9de43c916c5e8d169440115f9f4790827c884c5f29a94b20a38695e47dcbd661a502f45eaad7a05c3afc781542ceca70b8edc37fd8c7347974107f8c32de00344d583bc62bb2fbaa48662f460fe49d90bf1ba572036cdf44919819f55f20d9f584854c7bdc014fa328759daa7d3420cb7f1ddb05e619bc45bebcad7ddbeb10478c7881e089fa67be06732a1f3175f5bb74d9070072dc42e34cf5857217db99e94f97ec6d7eca10c75bed5129df25037799029d8e0a9a6ec6892b893c166ec8cd2486406bf558d5aa4afcfd5afe930aa116dce2f746414427a4acb6a7717278ffc0a7ae9d0c80f3ec8cb7fcc814c0c2253133d1155e2e0ab03f38f404fd72ce2014a75e657ebda63bd4f3e5334cf8561af213c08d0392192a72928e6f92b85efb5207a95c85763276d8c9d1b34aa72b525766db889dc91a74517a6b840e0a5eeb939327e340f4142f215f8d2ce371c3f8615d99e6ce5233cad8a2bb7722c01bba644ba199371c51dc4de45a78fb12f83be431b78970b52e0a8eefcfdec9affe2f46d26eb515d15446c60dc67dfd2d84cb615dd7dd632afb7e9b48089206f65e668866fccccb0d5ea21f858c0db9f5a34545fe4da88240f3b455dc9a247de1ec996e1b06ebac68cc64e55f135a563da67f6023973928c47b68318 (by decide +kernel))
         (checked 180468 782 0x3bbeae885096265292893da7dff93288d56d0459addfb8e1a4ca66a6108bf466881b526dca713e0456072c5df7ec84991d7928bf5e4aec15164bf5f6cb74e623174c1580ce3cc1747e81745d6f793cc7561f988dbd6daf03f3c7d36783356ea43e9f5dc8078a9365e0896cfba54ef9de7391b27b3c76758eb3137424b49ccc97487cfae7c5bc590cc77afdad4a6577d9b2eacf8022c4868a77373380857041f356cb0069484f41309ee0d1ec4959555e65a001bbc855fd9d97e0ab6bdd3b517796581cdde001b9c784acb838e1072423556bbb1f523da2f575e12ce3abe2b705a36329ec11f3409af5ec1f7d99bd5fce001bec24f3506a70ca500ec13bd9c8f1cf118fa86752c178648457a5e1ea5aeb623e95f6ac90da0f1bcd39a45b4f1cb402a3e5164220074737be6a932a347d001b1e06d37489e8f46f3df3d4dd42a580919e2f9e77a2dd63a768973f0ab71fe56d7741518ff744773247ddcbe06f87987d848d75b4206dc53244a243f81a194230fae99e4e38369d41c3cd265e389a4ec71546b0d4e480ddd294526554001cefeb40b93ad80e2c24c4ea3e507ba8678f44d9c6375cde3b705ea91fe8327607deca0c9c5a8b6da8201883cee4c057ec0805f7ab753be44e921f71cfa80cda0ad17709b65a9947710509f892b2d5782107367a96655ecf3146f799318912e632972f42e66397927b07842b9b0b7f39607cac48b077477597d54be0b73d89d9b1e07bb49ac40e07337d5452caaf8a227f294aca5db0377efd3710939bcaca25bfe862f8a1bc3fb1fad5cfa37d0f2b2663589ba2cc3834 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 181250 781 0x2f3f0fa4b97844ae79f6a6dc38c6204cf23c7e92b3cba4f795d37e603d76ed4ec4d1d04b269e79356e6f8c05dfdc7c6ca4b38667d5a18a60e03128bbabc9a8f9562e040b6158023cb6b564e56b4b0c18c8c32fe9c4625270a29477f6b072c31a4d1556e602a76c5a59cb103b0ae6ed056d9a88cb4c54c58c34920bc5a7c011f59c74338556010e3493d84a1e504b8e557add648d1b3cfbca524ffe14e578ae4325baf9f431624ddb266dc6fd77d7b7a21d7415e30c6bba50f10b43389ba9bf531174c19b95abc3d409896782acd2bc4f6c77047f4d72b90d301c6f158532a48b795ee9e67529e070fe52122af082bfa28dc0f2db75887a4ba9ad2c964ebbfdf1f50af9bceaf1c1897453726ccc8fa2a681ea98d90dfabe0421cfca8c2122aa2cf2c526773e8e65198894f74d85cf180b57a2d89cf317b093c89ad037827cd67b277f8d8d127be7e7e0e1c825321cfd08d1d29947e42ba3862dad9a1b465cb0c4321d45eb45b97370b1b0742efd67a03b147ee26c0d413db49450db6d6d8bb0a4155a23dfa40ecaa19c3bcd5e11244cbbb968fd0f87db2c807a014baf9463b426dc81beb9bccc6a88ddd93ff007c3a925b4419c3f30282cf0a67b8003eb4f5ffaf579fa018701be1415e5650e6b449b101133abb6757347b32dcb566ceec8cde0239a6c9f6939dac0359cceb894733916d660ebfdbf95306abcb6fd335fa57b81fdcb344fab5b635811abbece7d39186e270281c9727d948f20c818185e2a037544c8e3eb06a4b65e163540ee9eb3e9826cff6a41c7365b917b229cb978f3c71fc37fa9ccb21682ce4 (by decide +kernel))
         (checked 182031 781 0x1d3bde40f88448ad5ee65509072e871562fae18e06879510be10ae22a54ea18f37107edb3c2802ba15eb0b231e5d183f407617da019c2c0672e392d37046e2183076a25145af07484c42f5b2e6055863ef3b44be7a5ccdf1054ecf883137a2500723d9a7c79c07852a321a9fbdf5d3cf9ab1ead58a18394ed99a7f9891bf9dc40f998d3896ceff4cdb7be837450a17932173d1c4001066d9e851e90609e491003bb67c7238ca193398ace8b4b0674440162e31b07b96b51a85c3a899f058fa7ee4d4da341b7b360f1c6b8f811fd942a023385050f144a2e6663038354b95d9af7e60720ada3db95390bea0e74e618608f46cbeefbef466177f95abba06490c1693bbc20705827b890113c570e650503261aa0f8203428360251a12131be36e6458b9425fd4d082bc3201891b633babc931b1f4ad8d0dd830ddffac49c97990ad6493399c9176fc4afca385ed446130d435b7090467fb595154ef9078fc98b2a81ef95e8add14df4d389f682d78a5b4c288a6a5b4d28afc70f11dfdd5598a19af2a4fa214eb38c182050d32e95f1f422a173889d508b3c8115d97c0774a6c331b03b852bee717b9e7f0df11b2013e34f905a3fe4578162a527dcf54c7dd922d1430b4fafdc0662c7480ae091b87ee8dabdda253cb09fe7ff8c5f98a9604849fce7ae955af9cbdb1e81fd3e4f8acc47dab6f6a4e7722d3c6a540bbacd9d9af51cb4ef47222b6277bac73d76fcd56d99250990c0637a5518622fa30e1e3174673b22e46a96f70d7243a6719afeb3aa0d74a16fc08e284 (by decide +kernel)))
        (merge
         (checked 182812 781 0x2e659b42c3278ee67e4f7e33591dfc71f930d81cab71e41063c5fb762ba9fc903d72887fd06035ef92bf677a8d50948de40e56698c1d0c65b99b6514a49b1ddfe7497e2956953b216b0a9645159feb125aab8a82688a5aa034838b9c66dab0292d277ebc78b0716f3e0fb5529bc3d64ec971a08b7c94d60e52bb7839660d0e8dfa5e6960229e5c1f8e6295178ed4399ae91fb6885fc4b75e6733cff4b2ed97c73ae2dae23cab9bda3305846d38b125adad28170d2ce767566a8a1d35fdb4bfad7897c47cda7f3de274216929c6496e565507681506813069e9fba0be5f45006e49a1633bb0ad6985a3acb97d8ceee9ceded9ac739bb18957ce4d3bf5f30d50a4516ca0e3936fb317446e592ae4500e5b5fab84f3cd14f622f70a16f8818f17796b8bd37f85da1d3919cabe86107256046610c0db8578f7185e98a1ec2f891d1fb7a6f5beacbd8ecf3927c073d4ad12fe51f660c66d9f4901299bf0ad2b4fe9cef96bf37c77f45e331aa5810b1abd1e3f2c04e25a639faaf8220196f0dccf634d67a51903814ac99ee855fca9520de224cca3e35388c808f5cb61c90db6707e738f7cd82b62af9243e1e256125605ee067bac8955a76063c45b19cf671f30b5ad6dbf87197cefe0d3d4411f7f7b55d0e66080ade4a61cac1f2665d03ef838c85fc767c1c1b68f77a0cb1d4182f7a1bd2b7f3fa36bc3f54680570e2b4dc95971844455e200a5fbb8a278b655af058799a301b1f91e7486d35383c9b62e72c10c5a67ba6e4d6f03e97366be4b7bbdb790c0be2b051bd490ca903b7f49d8e4733c (by decide +kernel))
         (checked 183593 782 0x156cb065506508ac185c385ab80f506b6e6e575e0e5b233447eea1a1f2d2002c3862c529009cc32455c15e1732865e926241affa423b90a4d54f96cdb4cceaf2bc00f1f3e588289b431ebd9605d9a0cf8ddb14ebb82c2501427834f69fce50b07c17cf2a70220526b5c3acb0208f02f521b3c250069bfae18b1db83ac61e8a15c9a871f33a16157158571e47580ea97a98c9217ad24f74d9825868f124f0c6899bc02ea8d96ca2d773b85562d2e8e5361c4d82e2aa3e7d9f86b79a4178a396986d26395ac865f7d084fe4feec4e1dea743321e963b3c12435178dd04b6f35bd272c01debac30877e9840d2141f875ed1eae33c061ce59f6b1541335466fff37268d50b1db15aee437c6a09787d8f68d1e39bae914472d4b0f6a9cf530c3c41354ca492a81949f276df135058bf1bfc283d2091d70df78aca08f6cf85e18b4f4c433c0e835adf6946e5084c6dec5c4e8f690a81adba29ba3891dc6c060613925e170eb34b2e59f51164cc8f8a9b3c0372d81d7ec1c582421c346225477d761f0333198ed122b1df10ba53b73b4ff0ddbe9dc4d0ec16e7b4004476e588e5396081a403f9f550993e6af9ffdaba44d8b9416de7890d8cd8f28e997324936f9c6672ad2e9d0e4658b94e8638fb815f0a70312a0bf64473e87582aab28a8d35fc3b40e6c38750fa73be8ede56c12765d7f07466fc4de12a9ca92bf2f88b62ba0793db5eb9f3e5756653e8f803f17af4d282fd5d4e49a367e22c1ff6e4257a621a12f89650c786dadbcf922e9eab53e2cf271ced3a213ed84e59ee476161b0fa3e4637050022d8ff7888e657493d9362cdcff7023e8e6a91000af9f4478e0830 (by decide +kernel))))
       (merge
        (merge
         (checked 184375 781 0x4e1292adb296f5e8ba04e8e3779e92e64b8ff848eef21d3e3525d76d3008fc05d0922acbde11a76c3721ccbd9f654d591179e40985bf8e9e15f9d3180486f89dcb5521b9039c8b8ed317ea07694bd9baac3fb95900c4dfcb3fcbe1320b9eb6f03d6ffbe7ffc6bfb659048c3d5691c33c88a2d7f525d5af4fc23d4830005322fb058a371b1fb872597ad6a4d201287cf1ed8ecbbcd3b65ced85fb4f48e0e0f9610a535763775ac5cf8862d108890dcf6d36f3b560746f63f8e2f1ae1ca16121351f5a26ae1e5b60aef20b0460044220ed69884fd135b214f7c906cdfab20eb8eb7aa3acf5ce55b0a2efcbe87e00bba055d1291cfb218e134668eb7537d576cb40d88bc6c21395e04bf63fb113a805e745ad5293fb60cbd8efbcfdc39ffac437cdfae25c7f2a9e9b71c34a1134fe38d243d6cfb315f978ba03180b5ab99f66ac3cb7471eca514cd02c3a06a404114fd0d49f32f5acf1d0f510a78cd403c21f5b61acccbd6cf594657c77d6d19652f03cf80d44fb2570dd318c31d1de542caefd59230c31657953a489f24f38462f75141f0a2ab8e96607b5f2815abad1b21b628fe49707bc444980febfbfedc7d67f89ed738f7c4f4a6528335fed3767f2df5fe0fb59a28f58ba20f5de6d36fc4727b0f5789afc3b08e76afb4ea5a4560e0be91b766302f87d51011133918bb479694388ed0d90f7610910768f65cf16f70617927fbde01e0bf346bce11ab9e479f75d1f9001500217b715d4f62900b2ff700d8f2f50ce75dd5c3b30279081ab6774db0e1dbb13918f982553370f56b59d937d484de981641926e (by decide +kernel))
         (checked 185156 781 0x22809bb13764e48da2b66a0a8ace1f5dd8a97404d3e3417780d74a529d093428eedf8549b2872ace56d1f32808b61b302a1a655ce71c24d05f661bcee23717bbd65ebcb3ae09a61c18b7f197d6c2d052f1481443fae4ef54ee124bc8348cd084e899b4649e859881c5b4a9a71df93f7277c6ee736bbacc3d50eb139a5ac277544b43903db55822565c021daf12736b1e7e731b81bf530cdba8bbace33b57c81c8d6c59c9a520cdcd3689265fa06c0b7c3e63839c48c9d96d079da15cc685ef31a78e63a0d19b99536875fa1bed02555a5beeb096d55130d754b321170b18d238a34cd708d3de74119a0ce29012cb517bcda8eb66155407d0f1ea576b52860ae9e971b3858309f4b34a3bd000c850b050455d9acda91caae733e1cd4579e3a7299b8f82444471a50afb0f7c8b056653b88efad00d9f88d69db5d7a761520f95e24da82106a0fb373d88d725bafd80ab8b33947916a6f4dbebba9c3c8b4e403f273370f74b7b718f8b20dbca89ce2813e76f40cf3340b9cba0cd511a99c6fffe54351253e91a1b261bc4db7b9d3dc37dcfb94a6a5eed65cfa817d0438d907f0ace6361cd5742b5107a4a0b6f4b39fe6821a93fb3741736d848afea4deef9c2cab9b9f4dbc65e5f03d753aa70ae86d7f32375d0f68eb4394c90a6c259bf2ac114b057f0ebcb9d2f5ac3205b4797a6a3331d2a0250afcc55155d7ca85da7d2aa074db8ade8c722d96682ea9f9442bdee22395e7d3c0aafa0c62c5a8a82b7811e068506a60f55c04e9121dc3b002249fec9c932538e6c7a2c11d33cff447d897f577df7e48 (by decide +kernel)))
        (merge
         (checked 185937 781 0x399923b5fe95ed4133c7c644031d7961ded7c36e9ec368c8c7a2e8619641a0927ea15724fb5b09825bfb78ce025b8952915314030f6b824b9086a1e82c10c7d96c8e5691ba41b43b6014ab5232f7572988145d303e4529de34cae158c209f615c3d111abd84961e6033f25a625da6362d9fcfc9e86ad4acc117cf2aa0f46f154c8e2c4f3ec10a92485ecd92917b961a9b052252b24477cec37fef77e50d287d69d41bbb51d088dedb3e7cb9548e4ac015a56e8f1cd8178d6b32d46eecd1bbd52c9d21981c919440594b7d3470e16b0bd0f47b86b20ef72c2523bd31eaea39b3904aea641bd55646dce318c160feb0d7b9eeb6bc0771abc7323a02076c14cfffd9f78c31c8edb375f36cba1dcefcf8bb9fb663fd8d515df9fb1043358fb2758c5fa653b17761d5d32a5fcb9183ef5ff18952f1e40f5789d5f7a447c70e0905bc5bdfe8d8ad8e4fc343c9686aba37604e1b13d9970234061cb51edba1a02edc8c3c9af50536b6d4854aeb1f18e3d11cfb95fd7399793b51cb969ecf050b811fc7106e1f6c1d5b1da2491625e97d2a8c6c78c31c21d9168b713ca2188042833dfc86fdeb237ebd5f62e583f4db85e2b764d95ea25af94a4cc4f2c647a88cc60d3959d2bfe537d7dc037528ae85006cfad1f191dd2cbdc227c8c41286f6a3cb0cc4d69c119e8b3af5d8f1b762bffa411bb73ae1b953eb816801a417f2300f2cd960463afc989f5c694c4c79c321baf4a971d900f8c14d1d187561af739edd216b12e49f0a556501923f01b87da63ff11fd36dcd9980454662c2168921426e3fdcd29c41d19fcc5f1b8100a3ce (by decide +kernel))
         (checked 186718 782 0xa15c87213961bc8aad67721ca0ab3c8d01b45710dfdb1a4391ca176c255948d94fa24acfb28767570ac9f852091b593efc826a3ec5999e3168a3b0bcc35e372fe8ffb785c2697902e6cb045e5ccd88bc3e4b6e971008a6621339eaf36cb4d66a12496435fac59acc752fe789fa6c72c35218455ab72de11fc664b74dc7f35e66f2357f12e38f8401ed4f583587cec0b9e4d4bb2edaecc2162c7d246ffbce7276daf08d07af6b320e637f1189de72e0d79847d909d60acedd5fade69e08b302596c4af70993550b71b30437a63227b9f3a1dcd5658b66789482182e771f66b733f9a918eb58f7517aea72ca8aaf7887dce0bf948946eab805bc744ddb32a1617b2a25921bc7e2dc246dae7cfd5021687a29cd249fb27648117b64c800201e7666167b4a2619d8e3b6a8d20b36093358d37895988220ce6bd7e91a23125ede3b757e31d7fa800783873835f5345f311bcc582e0db51cfedbf2aaa76bc363977c0913cf0ccd9c50846b5ecd073d336daa2532ed06b790028b18d165646d1229371fbad79c69e9eb8a8297b48e543e6ffd9b3ff84f6b5f2d148255ee560c9f228b9d3c7fb21ae2bfb8f8023ebf1e922022cda7f3925f1a2bdbca184cf65fa0f09002e074b8cea1ce57919aa6ad24a46252df52c76db141eb43984dba4f5bbee7ff3368eb40daedb5db187be0132d2e891d8c40572e47a6e7bd1a2397dfa56992b3392e7c654d6f32d7db5997f07b982443f77df4410e547a0db2826d297ae2ba1997e45f2260730d1edf4fa7a074749bb2cee407d1cb8b0f7d451ca37f8 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 187500 781 0x60f7c0df8e97bd8c2e35e91370894938cdf5670e400e6ba3305420c97ba48c5ad2616c83e8d52b3f9067e5bd7a2570f3707e186330b34ad6ef59eea4328efa8d3dd9d4079eb20a1eeb53ba3de89ef4d43bac741506dd12db7c0cd622300075b7e15069b2620991783ead4a03f1ffed3e1dca162f99e26c6cc97112a641557fea0421f30537152e3b6e190f1839c920754b1d265bf4269bc4cbd7f92c8b90b7c75313acd03de48592182db88846d2692f0a3846ec1861bdcc5a7d2fd9ea5fa3ccdc39c937da7956fa0451ee81f899a99403e6d8362b8f506a197aed7d8c293b1dabadcb6ca72d94d2ef6ef9c2c702adb293a4cf9ce9622a05d33ba49c6968d0ab6d113c0bf916f9df8dc7dc9dcc12c155c2dcbae8c4d0d77a71ae84ca29bf877fc291a03600318ebcd509052ae8302721f299c98fd0d644b8dfee0fa1f6bfbd84e05ab829b04ee45261306eae8c1d294be1741f6988b43d9f3c34b3e2b896594506bef0fd53b60326a83d3538aa9c36008fb3cf2041f320912541678bef91ebfacb4c92198b559b17f6dc649c62e32106674d59a70946a1f4fc5924e548a025ef4c1c88f22c83b4ba53c821160c24a5a39d9589cb28800a2a30ddfae0cec0216abcb941d0e1444196d0d492a93a527aa84769a2db9caba1a23595019e8e670edec680d472623a06b10d7caba0089d1115ab2cf90f4fa20f0a071e5c97444f3561000c204df223e8a35081876a1b26cf82f2e9ca6ae14e466928ede08b397710d2acef903557ce7688fc4d238ffd85696661b38aa2f500fa5f4f726381ae8646800890adee8952a12c7215 (by decide +kernel))
         (checked 188281 781 0x513125ee1ea4bea021da829ce22ce42a56db72e448cf29be85f7bcc55ce23a192b94957477df1ba4a55381de99ca6665b600c49afe33166ac3169bf91aeb29d780614eb5fcad643fe670d5ce05053f4fba4e25cb9bc63d29d73dc961043231b660f23614f428b85ab78f31313f80e3d9b6944a5865b282c9f84b9712ed37f3d3d514b97ae043a2b92ad6216fadecba28ab90bcbd353cca93438d6f3e13bfdc94aa0b91375d4c7b739d291deb900ed08b2f83fad255cede1915d422c407eb48fa3b486b6169b68ed097dbc5f527a645e963718dca96655749877e9c6bc3ecfa2fd732615c6422812228f984e4f0b83271a73f0a3b09cd7a5e915e661da865747ac2fd054ec0f3befdf7a459763ae36372627ee4a92354343e7a9b02e4cf2626225eb4c2f0e27652f4828029f522876da83a17fdacd6a5bc2186a30f831511b3b3e3eea9ea3e99ca5b6cf523308c50cd5c54d177aac09ff119528ade58e544ba69247b9c6d8909a580607a7a6cc78a159262c38cebc3d170cfd439e2703d964593dc0e2e7fa2d2a24ac3813a554bbdfcd42e332195c29a7fe24af17c1f8c811aa30a3649fb98a3623108c8c431c82eea8716fb11b94d108cf6f749066b339a82c4d2fa5dbb7778ac42c310aa9793e73a3ec092fcef54aec4a9fd0d7d00ed77e8c952053b9bb7e1a092b062a2a93f9958deaa35848e935e49823869ad5379bcbacc0ea05a4671f3c0be30a05423eb7989288a1f1ac2d55aacb4f39a0d17cd6ce1184a380b7c6c31c5fd96e8d66939bde1d0aced3dfdf0df223dacb8be5d10bdc30c856bf7b2b4e8 (by decide +kernel)))
        (merge
         (checked 189062 781 0x32d3b2999cc15876367dec343f18df209ff262dddf4f79fdcf8d175d1090e246cfaff408622810c83bce5b9fd80e8e3f5ae89e394ffd49959e2607f08f149a52a9b8242fc6d7817f5d2f486476f3b06dde113adf18957e86029fb3dcaf7ea9d7bbddd3b36c27721438dd92b20f701fa715267c93a28fdd0477e92804e1e2f9b7b5e36df5a2623cd492a59ffb6eaeb1b615cca7ca87dc714dd3968d48704172517cc061ac85f4d28836ab97cc9b5e7d585f5e21858353894980eb9b927f1aa876335041d4344f61d56c62f067892a055d375e994f7d4d4d7e3f7af6aefe921a56d2b9c4c2de7614ad2493ba5fd67422611c2dfc0e53de3390ff8133920c6dc6b3a8fc50d6b01c6b4edb4b8355e47d3b2d3a4a274157cd875ea3c3c6a8da0899a5294d4b1a3082db1425ac8838e765f22afc2587123c5a77cc822b2e57caf1b7b72ebfb7dee86e2e0ebcb77097767ae6c0ffde942b99b0a7f61948827c89a3d785706674b91654589f22829d9f84959ef1625c3fe45336b8a86bab7020cc37e08901e7a684ac5ad9264e612c3b00d7e786732b0de2cd4e64866bd51d28dd9c65ebfee5ebca1606db513e99f85422afa2971714679bc2b066d4f5550835d466821821251b968c62da26278ea19df1a832e4c802403b3c5a7e6718840a622f1ec116257e2ecfc27525a8398861306c135c79091ab666ab1b6c905f47ad11d17d82ed34e2e162c81d51dfd6ab10f3bb339017d1c567fd06eb47eb65cda487d69b303a02c598bdf9a91e38ea336495094e530eab33efacf6900be3f9b44bbbb6c4e0fd777a75cb2a3a40713969b34c3ac491ab80daebb5a58f08bcd111cbb4 (by decide +kernel))
         (checked 189843 782 0x2c7edbe31316deb5707dafd590e3d183618c94b7b720fe7e3641c36463447f8f2348f9fa1f4348407389ee0e62f5e98133ebd02db2a0961a78e3421e869ac1d0c5f19265617846d955cb3c2faba7af269d5cbe95419d72f1229e2e71b1f127eac279cc976f8cb03914bf7f866f8332713283bfd7033b5afbbb821c780ee5d28a17dfc462108df0851cdb1c8909de3c00ad2adabec875eb4336de7bf5497b6bac05f6ac4818a933cb470f426ce983704ce8a53f2a2961965bed481d4c75512f13a7a5639b43bdd73975739cd249528b5734ee9a5d5357c3b8bcf11a28009f68e8a4fc45a6af08883891e5d03822ef7f50ec58ee7fb2367917caa2e1035e14ce861a2b833c828aa80bfd6dc58b262b0b5528409fa5dce79efb4c9b24066312877b94cf4434ddca4ea18b8b9d8567feb311f288b8998255a32378b9b5be296bef100a17387d4607f05c90a7686a68c9057f6497f0c48601a72df1f44b843a2a5db84cdcf102445fffef51db59949753dfc4758a08d12911dc8742435cdbb48f10dbf076f015314389ee5e7e4be4e8585bcff6c0efbead1c9ecf71b3948e2c9a273e4f6984a13020c9bb2555b4113218d0f9c67822f00cae1e2891c4bf79a78e8eb21c00747b3b265ecabb8e123944b3cc6b64a2dce25428195bdf626fb88ee57ab410f8a6bf84f6fdecfcf486174386f19d70d84bb3c065cdccb68367764d83e8b1628c5738dad2cd18a84b417ba3f0d210abea18c6e6a2f5d4e046a9a2f9921498ef5f97a3464bc70f8239ac63b4f524bc2d2d0cee3775ab4fee3afd134b9d1274a5953accffb5bb589e5ebb8875 (by decide +kernel))))
       (merge
        (merge
         (checked 190625 781 0x870bb6cf6a00b3a84e791ad964d0f695f77072091acb6f871e860736b37491b2b296aa86274a08a8862f6dc4575b4c83a5ac791dc6c9d59adfaa35681230cdaec768858dea268c356c57310c3514e6d619df7c4766cf2c726180fa1c80b7bfdeaa9b0b6f8942e325f8050e8c94685bc5deb263c24c87641a392bc3cff7c903b4ed4272ebdf1ba21d760482c49951b668f99661f2b6bbab9afd74aea00a7e4832953ff20b96acf5c7e85bff5c4d7c624db68195060225f482d0a7d0d0956635985574e8f045ae679443a58191bd59844b12319371730c1345055e6740f05fc3ffe10c4b9a450952f9f2958d6871ab1bf7f2c224619a7626cb6f4b16fe30058d069342206abdccf956dae154c4cce377acbfb96dd1be623faf8f59638fc270598e28a44547901e0b388289aa58dd6a8f75625902680e1c5ee72c2a89c08f72ac7ef1bf1d08095b09d9f839f91fb31b25cbad7648630ec55a3ac2b2b6d356da54ab982e31b6d5dce2ce610ca6ba67e3d381fcf43e0d5e74b60e75c08d1890fd642e810d1989a010b3779c6ec06220270bd9872cc84f881036bfaeeda598e00076b03410ef54ca80156b2c8e2d74962ad0621a31df82e02eddec33cc40c4d2f5b0210fefbaef148c3c5bea49a926c8f8437b49762ac32ec4dee35ca8abdf0a2b7ebcd789e7b4724c68080b41f71b96a79f2f9c4df41a147b2b9a5d967ea421d5d678c6fe7b0038d04b73172de7763802ddc5e324b64ede0b8a1a533eb3d861c5127f3d35aadd3213df9e560eba87f16c16727f0563578ffd340 (by decide +kernel))
         (checked 191406 781 0x22a4c1528cf83c39aea7713fb218b96697bcda00bc6df40a34e9075dda85dcd59157162c72c95ad60c87cbdfe35d727757003536f9bf7ad05785184f3197d7df52a802bf3c91bde9a86f5c58ce8fe450524b8a640ef99eefdc5aafec9e9408a6a9ddd1161c62e91d4eab97978cb3d8809d00b43a053e922e7c0a820ed0cd0ca2d8f2c540a2cd8436867ded414c763a6a38a4c52bda40404f4df19564ba6c4fb30d8ae1a7ee169609dbecf76d1fd9c74ae097d18d93a7688a70145d9703911a1fcebde8e41c1b54829c6744f0d9250306c285df34ccef9baea0c80545c0a106c0fde547552dc66641a55c6d8d8897ca630f489ff2396f485bf54f5a8a21cad95882d04e21b65282c134e4bbca4b7cbf4fc40ab5a5aabf5cd9a53cac9372ec4812d5d6bd652abb406eca6e26efd548293b45927ca029a74030c43109b79f7da0313e503bfee607792b619ddbd4c1ba2ccd46f779da9c3c318669d918651da5e03cb9081ff463fecbfb0fddf848121e65afb07a9fc0c8ba448cd9438ab65eb21504c0b9c24338ecc092bb3051d101fb53b3e1aaaa73990f705e50f3c5694b0a4819a606cd03442ba7d725b780f2b4fa889100e37159de81a5897d121b69c06f653d7023d796617ae892c9e34964329883cc7ce36b3f7858575634ea788f983403df1571887e447b4d3eaae2ab5420730c7247facd2cafe94cfdd748485a0390d94030261e677991ba0f9cb6a1cc8ef16acd982cf75fc2b6d2f15c493f59477db959fd6975bc3ec2ac4c11b3177d81795e0cd63a3c5ca6 (by decide +kernel)))
        (merge
         (checked 192187 781 0x1081250429f08e9c0296c8eedcd2d80edd685f536c97a8790c7853929e670f3b869708fdb3f121b0f6ac594504ba15bb16a5ca16fe7ed14abdbc37fec0bf51585912ea2917ed595354c90147ec75c2561cecbb5f98fc9b1dc1b65f8ee7410999fdad7c4f327de7c0da90a4938f15add85b6bc417923e9628aeac56cfb662cb26c9c308d460faa0847f6589cac722201936d74f5450ce426cf21d7222ee5c93d49ae7c3f4eb25183e25a0db7395cbbc8e337bb1ec47e0c698795a6da65587bb7d2e977dec30a403ede1df0307504ac20a7cf5deb8c568a628389af5d61487b69f169e034c2b4fe4ea61bbe11ede812bb8778a5c4792b82f731ff71e5981fa92351a0691cb4b9b0001f20a32de4b68df1c3f8234f38b99e8524fd32e0e4595660f0ac97c0bbef56c99dc28f70aa6d5e59dcbe13a192675921de2acdfc09b71988bd5d2e61a4cd62ff8c844ae1d6e924d10ac0a0b0b8c76f67f088caf8138bcbc16b99acc5b4a7f9b3bb1a30f1e2a77f1fc0af0a07425b40eb670eb5e963ef8e24e1caa12064019edb6f1859e36a4195556d0c0318b28d1b79f39a9af7f7a8aa325e04fd83c158178aedd1ebbecaaca477120f814a3a4a32c1c6bd97f497ebba9d6e9f4040bb2d65c983a71020f4948e0392ae7aebd2b8ac69b06185c013fe7cb224473d32429cce77fe968c542bcb08e01795dda82b1e93d30698595973be094a0183f8fe74e7e2eb6df9af0ae81a47247235be3ab39e60d367cf04caddd279e99fd58c8e1256a8c64e0cf8cd07e201d0de0f28c88d33e7b489ca8efccb8a07dda78aaf7983d2fce (by decide +kernel))
         (checked 192968 782 0xb40f9e1ab0dd34047aa4f98ed9ef7d0845a702a44c12ca779b06cad66119da7f7163107bb456f13bf68e71165c522f37fb62b97c6a0ad7941999738f72b9e4d5d5d06a2961bcf8381750f3c2915d1df436579ed22e2849c76c1f47a0c0d95ed91c13164385ab174a6578148c40ce47502ed01eba44e28a78fdfbd0a1d3b3423081de1994f231ec4188ed4d6c7c0fa01ad4e425908ceecf4b38b9d3bd6338bad83321b1f7bbe05e9943999015f992f80f309f8f58d57d1cb8cf9a81bfef48ae2007962739298dbd123ed4ea726310fbadbd82fa371358f0b6709f35415bfc6f3785fb2144057785ee3945539e2447286e6438a5bba890ef6652f2afa9c7fb505670fe7efb83e80564abaf659726a711c74cb0de4744b297413ac7ab9b27a4c1d220debcac8f8be75793f560a00444a977bafd5a56850221e9fe3921b76dec1a21b7e37d78098ba984875f2d910690153644d993b0cb6090253378c1832536f4136b70618cff4015bc5895021f2d48f8dc5d8908af2414b897138613c041e759ad801cdf1922cc41302861e03335dcdd47d5ac3743410aaee7fa94b613533b0c7da595b4711701acf536c1306fca4da76c291a07493afbf32ace82e4185b2912137c9257e123395d3844ba973fe49492432241d1a6670369b0f8deab3ac377fcb3c42d88724fbe208872f514b86b3c9d274da712c51d8a1e286315ee9b39e9890e7e28ca5d725ad7372309d91897992f7b57fe5abd73ec13ed139aacc7e9840b191c6e85c9f179eb7aac30741bb182bdd59b0ab60a896513367a20c8ea3c58f580f7f561f315dd (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 193750 781 0x69ad97ce46b992a7957b37444863d02acc7f02f7b24c334e3cfb6d6f4abf0fb68fea38cdee7aaf4f4f31e0c39dc90826950c70ff1ec4dde4905807b759202f6655399496dbadd6182188fef78255910b9c0dcdefb25dfd34bf6d1f0bcdde4102cb657fdf690618cc4ee4f4dd7f9b4534f67b30802ce0222f1c8af539d3fcf1472b6c69219745643d01e68960e95796c7f6a8645cba472a1abcfa628def81c533514f4d68ebeba88d48b9641699dc658e8d95204912a4fde64370663f8a6938f48d222cbe450faad98ecae6d93cf65c93f1cbeef76e9a19a3869c9f2e35c1cbcc41cc38576e00e9291a7a1547312eed51f184ae06e4d0286ae18f1eb5255a66af16701b6972f936320de3adae2bf762391f008088540d1e831a87c5bd7eae9154222a84c3bafdbeb3fd026aee0bb7eea23d41db939d8595d940e1bf973f21905c6678bb4babbcb46005930066343e4e4a5da77d52cefb9d20a6746534e240b340abd29cf48c6d87c7a6e4570a5710fd59ce02cb12fae292bd6a24760e0b276f5f05910fdc07ed3bed126639c965b88fbcf72212c22d772f947382df2b25bfb6195010b8b335643bb4690906f9bac1d99cf543827001820a5a870fa75756b18774c86784b7af94c521c9bf610d2a9b6e889cc14d7c3cb326a773abc786d3b77371e70db984048104bebf6973aa6dd280cef86be8989a71d5f3b8a4d2dd9222c486bff0042d998f1674f2fd2336b89006e52193b3e33a656252efcf80313f73d9cd0c9bfc96a10b0ee215c312d38baae7b405d85c5a34ec8b1ddfa30ecbf359980818b9dc13c952c63b2050 (by decide +kernel))
         (checked 194531 781 0x7af0daf1571f835a6bac357261c3bbfe0f84e90570c6a0ac220416f6ffe1bb5d24220ff037abbfe13f6fe52bb49cbf12b14e1e4fad37ff31793e02a58d3021d66a08d49ba2f7030c8420183976a406b6aff9b4d5e3de4619c9b4eaf0bd2e9c0979bae33110badc3f9f0c759be2b9176e078cde8e756fe306829e240d2e1d9119d0c8f041a61414bf4c94cdf52f78374f30254750f15413bf8e66524aa7870b21f36d74b8e56fecd61fe8a52155a437bdb7edc9d587a6690ac2d22f2da031530e6762b828afc53684a4808863303d62832fd7e3620f1bbc3e2f65b594decd59aba00f6c16370e70cfe09855e5faef4534da5be32a14ae0423da48c29898dba448b95cf4f116e1d4d3bb252e4659fc36066372f9cdbecb5c3a9a1f5ba4cfb3a588ace5231c225528d2d9103bbcf82857bb9368b7bdaa840cad7b656685ee3fac3b78349244d09a5aab8f73a40e4b0ab40734bd32b7230c4724756f1455538271b9ed1a8307ca6afa4d5a9d40d8984720870b009fdd5e24245aa4364de9a2b3601e95ee57963d0afd3ba1bf1ee36539daf8ab5a8e2d00397de727b47327c8f2e777026c1122e359fccf05bcde79b1a9fd82face7d5d4c666ce625cdee7b2b13f7671412446399e28476261fae2d5b97fb17c91f4cced62a9bb10ea7979177eb2510a5ecd1e586b2476a53c2698d598246c8f5f35e2a69704c6a483461677b3c4f441491e6705a1d1440fd3933ad917382eb89a519ee4b0cd8dfa5a3ac57a3371a3eb4eb9adbb560615a97465a932c1bca5c756993d4055745b6f94267ae204b3152042b664a686d4569631a8c86c90330a5 (by decide +kernel)))
        (merge
         (checked 195312 781 0x1a47ae8ae8cf1db3ca26452540ee7be7ff085a1698c1a299788fa6b791073f270fa66fbac02072f63295d81cb491bb5a279684f42928e0dd0b37076aa48f37c47ec0d9f1117437263051e31086b3f39479944dbd6812511c38b8c811d29dd5f00b142df5ab8a9d425a35b4dda1f9a9acd577ded719d50bea5023e3e9eae832a9007f7af1abcd29d6d56c2091d8400ec4997dc96c51614a781e3909ec447d5b6ff396f5dc24f073cb57cc652623beb2feb12e10bf1fccef7d1906082a08ec158f0bc71a333a4a433714d45777628ad45d26d5f55dcfc85cafc3445c2a8d39c5cda5d15ce664d56bba1426cd7cc626026eb782f9a9d7e1487e6d39d51834819917acd5fd6242456e484b30325cb6f15377a5989b1edc06eb7f922292b87d63a813cec552e1acde83d1c7bd64aabf4109aab8bafd04d39d22534331e68bd05fae6de0f0dd9a5b0e960549a12f727601fb315f15e2e5536fb9ee1605147edac1a95cc8d077941ac33b89aa2f987d468df3c19b2765f071c6a15c844340ca2cabc563b933e36382231b12973bb8d167a7e816cec1188d90ac56f0df366095ef385eed9fd91cf85cae1be0662102fb7ab54877bd97e660cbb4deb4560734fd7fc7733d60ae892bcc4eca6c0b8715e9b69cfaed082aa0ec2c49b919eedcca53b7c90dd48a84b966e65a3942ae66858340430c231d41baa3b34fd735fb3d8475f95833e30a11fa6ba38d7e3bdce047ba9aa77b0a364d092a86eacd00389a1f2536005b3838676eed7b65655f82af874b547c503add8cc95f88d70b76818f89e8076f42 (by decide +kernel))
         (checked 196093 782 0xbbfbd52dda0ca7641113ee2ea46406b5c6f043c89e67f9c849f51d2cae25a6d131777fe8e0b85872cb3441636f039ed25da1bd026e18b9626908c0e6b8d0822df7eae7647543d7a4f364e96782834f2066be71aab832c2055cb355efe0d4264aa394639adb45dc4cd41f580197f967d36a46766a5b5cef05da1878b65fa47ae39487435eec09a736d6935e3c3ace867d0212f98fd7ad573df926539427805b223a9a50523a24b4da793004c0ccc6370edaba69485509475a6800c1bcb538ea8137b5e87dbc9aae5ada50e4a0c3b3c7c92742da3208cbe928b404b91d704ee90d1379d836c865e2b8ba55171d2fcaa6122d2fdc689fd3895c31d79a1c883048cbde6b3320b434f01337a28c37b0026692e39b3bff08fa1c5d4feb35d8e8aec3305d9a38106dc96be3d3b65a99f7310fed07a4f6b2fd4e59ec5063270a084fa836d3b5508b0f94d29afa84b0ec36ae744b8f9114bce4fbea4c8d0a98bc40af2ff3e8a77551a7cc3b876f1dbbc8b6eae28998dcf795bdbe176580d3e368ef2a05fd3e77e6c1e50be2a31463a02d93f450c7e8b5713402a763224d9a465593f5cf8b6caed8b78e00fd98e5a74dbb750d7582c8e5899759721fdaad4df641d7c2adce170b66e1b24b7401007cffddbf82d10de0145579fdb6028a4cdb977c560a064844a4c30bf18f60e54d221eeee0ca6db9c3ae892f35e3ce0044529b09a5650015117abf4669fcc826e70cc16e4eff7b134a20403bd137794f3ecb3291f8b066926ee02def513387db24936d4de7bc51fa7159b6f99d689ebb23ad (by decide +kernel))))
       (merge
        (merge
         (checked 196875 781 0x1b14819e146566bc6c126723c3927f96e2fdf54ba5d0772fe6c7cccac4bbf079d244fbc22ceed6932a993e6183ef06cc064567f158f13e7b3388f965a7b0e6468367b241314ca20c448c68e23256744dd034c4ae3021bd0b80ab76471c7e143572c1cf358f94d0e162a09cc255d8b042a1b127e1ba412e6f030ed72092856ed5934807848e4eaf5158705fac54940ed3907ca14ad6bd766db15dc07377b1917cd7b684c4aa3daef8dc49dc48ebd1bdef27022be2adfa920646aa8d12cc937db6798138544d89a1ec2636c3de361e45b3ab4bb5241e2b1e4d2d434ee230bf80bec46de1ac292ab6447177fab36eaacf23195946eabfc5c34fb80f069c1d8cd24791a3f565818a5b03e8a98061964173ffb30fe22b6c6f0c9642edee5c17f5d26cd6f56dad2dca7464d3828461492521291e1561fc1b3ec46d11261cc022cb1bd2c6aeeb2252e294361b3935db0c9841fbda4c486b256e126ba9f35e550264b6aaf7eab977432cc52b6de8be35388f05dc3e3ace383edcb6842d09cde095b7c2061dc49940edd40cb376b995c1f1cca7541457de0a2d3d8340b7debc96b04d9cfd99e9b595d109db651ae03690f428531ddaaedae104ae5e1d1777474a020b4cb4bdc199b1cd0b3bfb81595ac9cffd4e7f6152b8fb6ccc0c87c13b401b3fcad7b30525089fa6a8fbb56523b262591c89931ad4fd8398dd0019e5330c75ab24dbd205c04a5266925ab5a9fbaab0ee87d2b0e28fe0b446ea7e39c5715fb9cd5a1136e1e7e86ca4318af27b9f1a1b4500a1879ac9d9ac9089604955fb6b01c858ce65ff60ce7746e2dfa8f33 (by decide +kernel))
         (checked 197656 782 0x2643a9d795b4d79d59e1bd6291b15d72ebbcb18ae4afe0cbcbdf24be9377dd8855ac37c63da8a7e1436c0582797452f5c3dfd03c79e934802a8bdf4771e58000d6ef5e7f8c2c99011f977226c418166ffd8f06ba6bf42b90e44a6bfa2f625d6ff9bf2967e41dbba9dd3e3c66c06e8e2becac004c9acbcc63df4c7aa746e29344ba918d1b1ea48ab08169186eaa7f7249e342489ba8380ad1963202445d0f5f7fa6190f4daed85b865b37e7f0204085bff9d0409ebcc35067bce7ed1c194f1602221d0e35db8dc55d7578ae5bdf019d1f756c0a423ab074f38871d941aa2ad1c6639d6a4c877d1a69f67ff67185222ca4df492e11edb5bc80fc0315dd314834261a13e13caaa7ddaefb16e2f9fce066009f0272352ba62f99ec5e89afa582b4a2887ec89f536e41e2042620f81ceecdc4173ad2b45d1992ab8f412d5c95b5fba408ed08c7d13accd95fd5ef1deaa2e8193eff84db448a1ea361747109eeadef8d198e549aaac2abea48877c6b9f3445da2cad54ec6b5dee3fd369ae3c8231c2dc4e97807b156029a2232661cdf8afa2f2b89b5618c243d0539f6b98cadf1dd6aa8d3282dbcc67a97d5c9b1fbed8bebc8010abc8d372da02b0c7a6513cffb9172f06c481f7b7ab45e80ecafa3af30532d71b6b0d88eb7d938306a11fb9ffcaaddbd2de3cb623e9cb5c4cbbd969fe43d3ab8483290a5b6c746d45d0ba654617e9e69c0d07184be65911cb74c46e72a3f22de82c5865a1119ed4d4558d5054c8dd6a7545299dfd13c2ff5ab69a7b95ae10ff1676594412184a5d5edac36d91f3f388cca3c6cfb3 (by decide +kernel)))
        (merge
         (checked 198438 781 0x371c7c742a7fa2af5e699f29cea36e6eb112691858b2a137ce81877d260db1e2d16b0e5b57543670ee30873f4173c7b62e69699afac5b30fb092b36efba7b972eb7ab75e38a1cd339a3e880cbd3718f1b3358c5cc98bf872bee26b3bffff1bf6d8f7b2e553925b722a91311d5e20566063f5819c6073c6a3aacb21fca282a7f857e750c0763b0c25c1532b92405a46f6231eb905122042f80f8742033f3d0bc5bce28264e02b29863997654b70e697fd0251c0ab01486f03054c86fe1794f0a05ee9b9eefae2525415cf5993d36bc5241bb59402448c1b63435232d216d24f873fadf3d44701a7fb4304003d2f0844ce672a37cb0639bbf806aaac3120be8a363e1e5f217a481106ad68536b4038c8cbaa5db5c6227c50a1fcc46a76f2848837fc1ddc72f07b197a1941f8f239b9de15e6f4266f6c6066b24bf106e8ec3154ee98def319bda3527402b55f0bb30372f0e4862e151cfe827806012e364a7698e65cf1ea9427032c09ab2579a57732e2328a9cf166d4aaff54603a9129026b0868405bc0d8dae323e82ec91d9c8bb4a968e9eb113d0b9a86cb9dbe5dcee26ff44e93ce73d310662c0be3558e3d56d243f7f578cd504374afa2fb4235c31d24213e150bef9ee1c648055f11989f981c29ccc84e1b4f0f4fdf2d86d218983e557c9766bb21986976b7399d5406059b6c3f97ea46096170664c59aa0c25f116dc94a82e4e2bd9de7eac149163952226c95764a557116c48357afa9d6d2acfd01e93513e7bd74c3ed74d6029940c63ebe3a62f581a17e6d5e4244f83d7480a6a20f88860cffce217cae735893b38e08c1852a35d3eceaff6f73bc513178e (by decide +kernel))
         (checked 199219 782 0x187b45de9bf761dd2affd563d6683dbe1414e3ee31f7467344f040372d35738faa943fc37626d6f1980e46ba4160ceb7103a0aeb6be209c04f925cc998c6b406daf42c85ac388037323423dbd9df231d6a6825893d293756015d0abfd6d85b72795a10cfc322c0e5b551b7104a8f124d1af7546de4f92a4de2a8f4a7bd51c67efd50da19002c531b87b81e230acfcce5b224d3653a560eb21405a86d55111ead6e6995082e47397535c601b7ee8a9cb39b76d1e17ada7312b960f65259e1147d76e6d86dcc06b72ef5447dea3e856276eb2742c963f086c29d1975d51f56e89a5d79539394ef1f89cc78e146eafc56435390301e5d99f2a6dd70194765121be72501647056ef7b04bf169266cb83079662fed8be1602d77ddfb58c9b07628f5ddc2fa916d111bf49a54caf2795ee396aca86fe0d8c7f694b0e487cf035fe1019f843b5a3a5530453cf7d025789d47749e57a54f394ee3e60593b5f23571be9ded00d7fc53b8e1307fb9fd329e79f4a2837a755323a017624929f1f59f3480087192448e11e2780a6f0a32826003565e1b5fd9d905e51d67c4c1bd06c9283139ccb7de4f3295af5c596c8863a9ae1fd926fbdb8692afa4452a79b35ebc8d29516fcfa58568c46fb8907b81c44ae466eb77284049ee037a4abbbabc47e08dbe628bc104602030b97661541573b9056831427a55dc097e013527815dd540d205e0558893ca6156a18d875895660095d041c2adfbcdba9ac333946b83705f0f930bb6bcc2420126cfb3dc2bf12c932153bd61d8beb4521eec30ad2d705e630d479a76a64f88e46d8 (by decide +kernel))))))))))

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
lemma cases26 {a b c : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hbound : 3*a^2 ≤ 4*26) (hd : a*c = 26+b^2) :
    (a=1 ∧ b=0 ∧ c=26) ∨ (a=2 ∧ b=0 ∧ c=13) ∨
    (a=3 ∧ b=1 ∧ c=9) ∨ (a=5 ∧ b=2 ∧ c=6) := by
  have ha' : a ≤ 5 := by nlinarith
  have hb' : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hd ⊢ <;> omega

def Forms26 (n : ℕ) :=
  (∃ u v : ℤ, (n:ℤ)=2*u^2+13*v^2) ∨ (∃ u v : ℤ, (n:ℤ)=5*u^2+4*u*v+6*v^2)

lemma ofRoot26 {n : ℕ} (hn : 0 < n) (h : IsSquare (-26 : ZMod n))
    (hs : (n:ZMod 8)=5 ∨ (n:ZMod 8)=7) : Forms26 n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 26) hn (by decide) (by simpa)
  rw [castForm he 8] at hs
  rcases cases26 ha hb hab hac hbound hd with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hc : ∀ i j : ZMod 8, let z := 1*i^2+2*0*i*j+26*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exact .inl ⟨u,v,by rw [he];ring⟩
  · have hc : ∀ i j : ZMod 8, let z := 3*i^2+2*1*i*j+9*j^2
                              ¬(z=5 ∨ z=7) := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · exact .inr ⟨u,v,by rw [he];ring⟩

lemma root26Prime {p : ℕ} [Fact p.Prime] (hp : p % 8 = 7)
    (h₁₃ : ¬IsSquare (p : ZMod 13)) : IsSquare (-26 : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hs : legendreSym p (-2) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ht : legendreSym p 13 = -1 := by
    have hq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 13) (q := p) (by decide) hp2)
    have hr := (legendreSym.eq_neg_one_iff' p (a := 13)).mpr (mt hq.mpr h₁₃)
    simpa using hr
  by_contra h
  have h' := (legendreSym.eq_neg_one_iff p (a := -2*13)).mpr (by norm_num; exact h)
  rw [legendreSym.mul, hs, ht] at h'
  norm_num at h'


lemma signed26 {n : ℕ} (h : Forms26 n) :
    ∃ x y z w t : ℤ, (n:ℤ)=x^2+y^2+z^2+w^2 ∧ x*y+2*z*w=t^2 := by
  rcases h with ⟨u,v,he⟩|⟨u,v,he⟩
  · exact ⟨u+2*v,u-2*v,2*v,v,u,by rw [he];ring,by ring⟩
  · exact ⟨2*u,-v,u+2*v,v,2*v,by rw [he];ring,by ring⟩

def Sector26 (n : ℕ) :=
  (∃ u v : ℤ, (n:ℤ)=2*u^2+13*v^2 ∧ u^2 < 4*v^2) ∨
    (∃ u v : ℤ, (n:ℤ)=5*u^2+4*u*v+6*v^2 ∧ 0 < u*v)

lemma sectorOfFailure {n : ℕ} (h : Forms26 n) (hf : ¬ Good n) : Sector26 n := by
  rcases h with ⟨u,v,he⟩|⟨u,v,he⟩
  · refine .inl ⟨u,v,he,?_⟩
    by_contra! hi
    exact hf (ofInt (u+2*v) (u-2*v) (2*v) v u (by nlinarith) (by rw [he];ring) (by ring))
  · refine .inr ⟨u,v,he,?_⟩
    by_contra! hi
    exact hf (ofInt (2*u) (-v) (u+2*v) v (2*v) (by nlinarith) (by rw [he];ring) (by ring))

lemma primeSector {p : ℕ} (hp : p.Prime) (h₈ : p % 8 = 7)
    (h₁₃ : ¬IsSquare (p : ZMod 13)) (hf : ¬ Good p) : Sector26 p := by
  have : Fact p.Prime := ⟨hp⟩
  exact sectorOfFailure (ofRoot26 hp.pos (root26Prime h₈ h₁₃)
    (.inr (by rw [← ZMod.natCast_mod p 8,h₈]; rfl))) hf

lemma tripleFirst {n : ℕ} {u v : ℤ} (h : (n:ℤ)=2*u^2+13*v^2) :
    Good (n*3) := by
  refine ofInt (6*|v|) (|u|+|v|) (|u|+|v|) (2*|u|-|v|) (2*|u|+2*|v|)
    (by positivity) ?_ (by ring)
  push_cast
  rw [h]
  ring_nf
  simp [sq_abs,add_comm]

lemma nineSecond {n : ℕ} {u v : ℤ} (h : (n:ℤ)=5*u^2+4*u*v+6*v^2)
    (hpos : 0 < u*v) : Good (n*9) := by
  refine ofInt (2*u+3*v) (6*u) (u+6*v) (2*u+3*v) (4*u+6*v)
    (by nlinarith [sq_nonneg u]) ?_ (by ring)
  push_cast
  rw [h]
  ring

lemma threeSecond {n : ℕ} {u v : ℤ} (h : (n:ℤ)=5*u^2+4*u*v+6*v^2)
    (hpos : 0 < u*v) (hle : u^2 ≤ 9*v^2) : Good (n*3) := by
  have hs : u^2 ≤ 3*(u*v) := by
    by_contra! hh
    nlinarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg u),
      mul_pos (show 0 < u^2-3*(u*v) by linarith) (show 0 < u^2+3*(u*v) by nlinarith)]
  refine ofInt (3*u+3*v) (3*v-u) (2*u) u (u+3*v)
    (by nlinarith [sq_nonneg v]) ?_ (by ring)
  push_cast
  rw [h]
  ring


lemma bound26 {n m : ℕ} (hm : LeastMultiplier n m) (hf : ¬Good n)
    (h : Forms26 n) : m ≤ 9 ∧ (m ≤ 3 ∨ ∃ u v : ℤ,
      (n:ℤ)=5*u^2+4*u*v+6*v^2 ∧ 0 < u*v ∧ 9*v^2 < u^2) := by
  rcases sectorOfFailure h hf with ⟨u,v,he,_⟩|⟨u,v,he,hp⟩
  · have hle := hm.least _ (by decide : 0 < 3) (tripleFirst he)
    exact ⟨by omega,Or.inl hle⟩
  refine ⟨hm.least _ (by decide) (nineSecond he hp),?_⟩
  rcases le_or_gt (u^2) (9*v^2) with hle|hle
  · exact .inl (hm.least _ (by decide) (threeSecond he hp hle))
  exact .inr ⟨u,v,he,hp,hle⟩

lemma primeBound26 {p m : ℕ} (hp : p.Prime) (h₈ : p % 8 = 7)
    (h₁₃ : ¬IsSquare (p : ZMod 13)) (hm : LeastMultiplier p m) (hf : ¬Good p) : m ≤ 9 := by
  have : Fact p.Prime := ⟨hp⟩
  exact (bound26 hm hf (ofRoot26 hp.pos (root26Prime h₈ h₁₃)
    (.inr (by rw [← ZMod.natCast_mod p 8,h₈]; rfl)))).1

lemma firstMultiple {n N : ℤ} (h : n ∣ N) (hl : 0 < N) (hu : N < 2*n) : N = n := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < n := by omega
  have h₁ := pos_of_mul_pos_right (show 0 < n*k by omega) hp.le
  have h₂ : k < 2 := lt_of_mul_lt_mul_left (by rw [← hk]; linarith) hp.le
  rw [show k=1 by omega,mul_one] at hk
  exact hk

lemma onlyZero {n Q : ℤ} (h : n ∣ Q) (hl : -n < Q) (hu : Q < n) : Q = 0 := by
  have hd := dvd_add (dvd_refl n) h
  have he := firstMultiple hd (by omega) (by omega)
  omega

lemma normBound {n x y z w : ℤ} (h : n ∣ x^2+y^2+z^2+w^2)
    (hp : 0 < x^2+y^2+z^2+w^2) (hx : 2*x^2<n) (hy : 2*y^2<n) (hz : 2*z^2<n)
    (hw : 2*w^2<n) : n = x^2+y^2+z^2+w^2 :=
  (firstMultiple h hp (by linarith)).symm


lemma strictUpper {n x y z w : ℤ} (hn : n=x^2+y^2+z^2+w^2)
    (hz : 2*z^2<n) : x*y+2*z*w<n := by
  by_cases hy : y=0
  · subst y
    by_cases hx : x=0
    · subst x
      have hne : z ≠ w := by intro h; rw [h] at hn hz; linarith
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    nlinarith [sq_pos_of_ne_zero hx,sq_nonneg (z-w)]
  nlinarith [sq_pos_of_ne_zero hy,sq_nonneg x,sq_nonneg (x-y),sq_nonneg (z-w)]

lemma crossBound {n x y z w t : ℤ} (hn : n=x^2+y^2+z^2+w^2)
    (h : n ∣ x*y+2*z*w-t^2) (hz : 2*z^2<n) (ht : t^2<n)
    (hx : 0 ≤ x*y) (hw : 0 ≤ z*w ∨ t^2 < y^2) : x*y+2*z*w = t^2 := by
  apply sub_eq_zero.mp
  apply onlyZero h
  · rcases hw with h₁|h₁
    · linarith
    nlinarith [sq_nonneg x, sq_nonneg (z+w)]
  · linarith [strictUpper hn hz,sq_nonneg t]

def ShortVector (n : ℕ) : Prop :=
  ∃ x y z w t : ℤ, 0 ≤ x*y ∧ (0 ≤ z*w ∨ t^2 < y^2) ∧
    0 < x^2+y^2+z^2+w^2 ∧ 2*x^2<n ∧ 2*y^2<n ∧ 2*z^2<n ∧ 2*w^2<n ∧ t^2<n ∧
    (n:ℤ) ∣ x^2+y^2+z^2+w^2 ∧ (n:ℤ) ∣ x*y+2*z*w-t^2

lemma ofShortVector {n : ℕ} (h : ShortVector n) : Good n := by
  obtain ⟨x,y,z,w,t,hx,hw,hp,h₁,h₂,h₃,h₄,ht,hn,hq⟩ := h
  have he := normBound hn hp h₁ h₂ h₃ h₄
  exact ofInt x y z w t hx he (crossBound he hq h₃ ht hx hw)

def ZeroCross (n : ℕ) : Prop :=
  ∃ x y z w : ℤ, 0 ≤ x*y ∧ (n:ℤ)=x^2+y^2+z^2+w^2 ∧ x*y+2*z*w=0

lemma ofZeroCross {n : ℕ} (h : ZeroCross n) : Good n := by
  obtain ⟨x,y,z,w,hxy,hn,hc⟩ := h
  exact ofInt x y z w 0 hxy hn (by simpa using hc)

lemma double130 {n : ℕ} (hn : 0 < n) (h : IsSquare (-130 : ZMod n))
    (hs : (n:ZMod 8)=7) (h₅ : (n : ZMod 5)=1 ∨ (n : ZMod 5)=4) : ZeroCross (n*2) := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 130) hn (by decide) (by simpa)
  have cases := middleForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rw [castForm he 8] at hs
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hc : ∀ i j : ZMod 8, 1*i^2+2*0*i*j+130*j^2 ≠ 7 := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · have hc : ∀ i j : ZMod 8, 2*i^2+2*0*i*j+65*j^2 ≠ 7 := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · refine ⟨3*|u|,4*|v|,|u|,-(6*|v|),by positivity,?_,by ring⟩
    push_cast
    rw [he]
    ring_nf
    simp [sq_abs]
  · have hc : ∀ i j : ZMod 5, let z := 10*i^2+2*0*i*j+13*j^2
                              ¬(z=1 ∨ z=4) := by decide +kernel
    rw [castForm he 5] at h₅
    push_cast at h₅
    exact (hc u v h₅).elim


lemma double85 {n : ℕ} (hn : 0 < n) (h : IsSquare (-85 : ZMod n))
    (hs : (n:ZMod 8)=7) (h₅ : (n : ZMod 5)=1 ∨ (n : ZMod 5)=4) : ZeroCross (n*2) := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 85) hn (by decide) (by simpa)
  have cases := middleForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  rw [castForm he 8] at hs
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hc : ∀ i j : ZMod 8, 1*i^2+2*0*i*j+85*j^2 ≠ 7 := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · have hc : ∀ i j : ZMod 5, let z := 2*i^2+2*1*i*j+43*j^2
                              ¬(z=1 ∨ z=4) := by decide +kernel
    rw [castForm he 5] at h₅
    push_cast at h₅
    exact (hc u v h₅).elim
  · have hc : ∀ i j : ZMod 8, 5*i^2+2*0*i*j+17*j^2 ≠ 7 := by decide +kernel
    push_cast at hs
    exact (hc u v hs).elim
  · refine ⟨|2*u+v|,4*|v|,2*|2*u+v|,-|v|,by positivity,?_,by ring⟩
    push_cast
    rw [he]
    ring_nf
    simp only [sq_abs]
    ring

lemma minusPrime {q p : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p%4=3) (hq : q%4=1)
    (h : ¬IsSquare (p : ZMod q)) : IsSquare (-(q : ZMod p)) := by
  have ht : legendreSym p q = -1 := by
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := p) hq (by omega)
    exact (legendreSym.eq_neg_one_iff' p (a := q)).mpr (mt hr.mpr h)
  have hs : legendreSym p (-1) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    push_cast
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  by_contra hf
  have ha := (legendreSym.eq_neg_one_iff p (a := -1*q)).mpr (by simpa)
  rw [legendreSym.mul,hs,ht] at ha
  norm_num at ha


lemma doublePrime {p : ℕ} (hp : p.Prime) (hr : p%40=31 ∨ p%40=39)
    (hq : ¬IsSquare (p : ZMod 13) ∨ ¬IsSquare (p : ZMod 17)) : ZeroCross (p*2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hr₈ : (p:ZMod 8) = 7 := by
    rw [← ZMod.natCast_mod p 8,show p%8=7 by omega];rfl
  have hr₅ : (p:ZMod 5) = 1 ∨ (p:ZMod 5) = 4 := by
    rw [← ZMod.natCast_mod p 5]
    rcases (show p%5=1 ∨ p%5=4 by omega) with h|h <;> rw [h] <;> norm_num
  have hs : IsSquare (5:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 5) (q := p) (by decide) (by omega)
    have ht : IsSquare (p:ZMod 5) := by
      rcases hr₅ with h|h
      · exact ⟨1,by rw [h]; norm_num⟩
      · exact ⟨2,by rw [h]; norm_num⟩
    simpa using he.mp ht
  rcases hq with h|h
  · have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have ht : IsSquare (2:ZMod p) :=
      (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
    apply double130 hp.pos _ hr₈ hr₅
    convert (ht.mul hs).mul (minusPrime (by omega) (by decide) h) using 1
    · rfl
    norm_num
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    apply double85 hp.pos _ hr₈ hr₅
    convert hs.mul (minusPrime (by omega) (by decide) h) using 1
    · rfl
    norm_num

lemma shortForm {D : ℤ} (hD : 0 < D) (a b c : ℤ) (ha : 0 < a)
    (hd : a*c = D+b^2) :
    ∃ u v m : ℤ, 0 < m ∧ 3*m^2 ≤ 4*D ∧ m = a*u^2+2*b*u*v+c*v^2 := by
  obtain ⟨k,hk,hk'⟩ := center a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  have h₁ : a*s = D+r^2 := by unfold s r; linear_combination hd
  rcases lt_or_ge s a with hsa|has
  · have hs : 0 < s := pos_of_mul_pos_right (by rw [h₁]; positivity : 0 < a*s) ha.le
    obtain ⟨u,v,m,hp,hb,he⟩ := shortForm hD s r a hs (by rw [mul_comm, h₁])
    refine ⟨v-k*u,u,m,hp,hb,?_⟩
    rw [he]
    unfold s r
    ring
  refine ⟨1,0,a,ha,?_,by ring⟩
  change -a ≤ 2*r at hk
  change 2*r ≤ a at hk'
  nlinarith [mul_nonneg (show 0 ≤ a+2*r by omega) (show 0 ≤ a-2*r by omega)]
termination_by a.toNat
decreasing_by omega


lemma shortLattice {p : ℕ} {A D : ℤ} (hp : 0 < p) (ha : 0 < A) (hd : 0 < D)
    (hr : ∃ r : ZMod p, (A:ZMod p)*r^2+D=0) :
    ∃ x y m : ℤ, 0 < m ∧ 3*m^2 ≤ 4*(A*D) ∧ (p:ℤ)*m = A*x^2+D*y^2 := by
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨r,hr⟩ := hr
  have hc : (p:ℤ) ∣ A*(r.val:ℤ)^2+D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hr
  obtain ⟨c,hc⟩ := hc
  obtain ⟨u,v,m,hm,hb,he⟩ := shortForm (mul_pos ha hd)
    (A*p) (A*r.val) c (by positivity) (by linear_combination -A*hc)
  refine ⟨p*u+r.val*v,v,m,hm,hb,?_⟩
  rw [he]
  linear_combination -v^2*hc

lemma rootAD {p : ℕ} [Fact p.Prime] {A D : ℕ}
    (ha : 0 < A) (hl : A < p) (hs : IsSquare (A : ZMod p)) (ht : IsSquare (-(D : ZMod p))) :
    ∃ r : ZMod p, (A:ZMod p)*r^2+D=0 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_mul,ZMod.natCast_eq_zero_iff] at hx
    exact Nat.not_dvd_of_pos_of_lt ha hl hx
  refine ⟨y/x,?_⟩
  rw [hx,div_pow,sq y,← hy,← sq]
  field_simp
  ring


def Adjacent (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a^2+b^2 ∧ 8*(a^2+b^2) ≤ 5*p ∧ a^2+4*b^2 < p ∧
    IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p) ∧ ¬IsSquare ((↑(a^2+4*b^2 : ℕ)) : ZMod p)

lemma noAxis {p a b : ℕ} (h : ¬IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p)) :
    0 < a ∧ 0 < b := by
  constructor
  · by_contra! hh
    apply h
    refine ⟨b,?_⟩
    simp [show a=0 by omega,sq]
  · by_contra! hh
    apply h
    refine ⟨a,?_⟩
    simp [show b=0 by omega,sq]

lemma adjacentEven {p a b : ℕ} (ha : 2*a^2<p) (hb : 2*(2*b)^2<p)
    (hn : ¬IsSquare ((↑(a^2+(2*b)^2 : ℕ)) : ZMod p))
    (ih : ∀ u v : ℕ, u^2+v^2 < a^2+(2*b)^2 → 2*u^2<p → 2*v^2<p →
      ¬IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p) → Adjacent p) : Adjacent p := by
  obtain ⟨h₁,h₂⟩ := noAxis hn
  by_cases hs : IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p)
  · refine ⟨a,b,by positivity,by nlinarith,by nlinarith,hs,?_⟩
    rwa [show 4*b^2=(2*b)^2 by ring]
  exact ih a b (by nlinarith) ha (by nlinarith) hs

lemma halfPair {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    ∃ u v : ℕ, a^2+b^2=2*(u^2+v^2) := by
  obtain ⟨u,hu⟩ : ∃ u : ℕ, 2*u=a+b := ⟨(a+b)/2,by omega⟩
  rcases le_total a b with h|h
  · obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+a=b := ⟨(b-a)/2,by omega⟩
    exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+b=a := ⟨(a-b)/2,by omega⟩
  exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩


lemma adjacentOfPair {p : ℕ} (h₂ : IsSquare (2 : ZMod p))
    (a b : ℕ) (ha : 2*a^2<p) (hb : 2*b^2<p)
    (hn : ¬IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p)) : Adjacent p := by
  induction hsize : a^2+b^2 using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    have hstep : ∀ u v : ℕ, u^2+v^2 < k → 2*u^2<p → 2*v^2<p →
        ¬IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p) → Adjacent p :=
      fun u v h₁ h₂ h₃ h₄ => ih _ h₁ u v h₂ h₃ h₄ rfl
    rw [← hsize] at hstep
    by_cases hb' : 2 ∣ b
    · obtain ⟨s,rfl⟩ := hb'
      exact adjacentEven ha hb hn hstep
    by_cases ha' : 2 ∣ a
    · obtain ⟨s,rfl⟩ := ha'
      rw [add_comm ((2*s)^2)] at hn hstep
      exact adjacentEven hb ha hn hstep
    obtain ⟨u,v,he⟩ := halfPair (show a%2=1 by omega) (show b%2=1 by omega)
    have h₀ := (noAxis hn).1
    refine hstep u v (by nlinarith) (by nlinarith) (by nlinarith) ?_
    intro h
    apply hn
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    exact h₂.mul h

lemma zeroVector {n a b : ℕ} {x y : ℤ}
    (he : (n:ℤ) = (↑(a^2+b^2 : ℕ):ℤ)*x^2+(↑(a^2+4*b^2 : ℕ):ℤ)*y^2) :
    ZeroCross n := by
  refine ⟨(a:ℤ)*|x|,2*b*|y|,(b:ℤ)*|x|,-((a:ℤ)*|y|),by positivity,?_,by ring⟩
  rw [he]
  push_cast
  ring_nf
  simp only [sq_abs]

namespace Fractions
open Finset
variable {p R : ℕ} [Fact p.Prime]
lemma upperLinear (hs : ¬IsSquare (-1 : ZMod p)) (h₂ : (2 : ZMod p) ≠ 0)
    (hR : 2*R^2 < p) (g : ↥(pairs R) → ZMod p)
    (hg : ∀ v, (g v)^2 = 1 + (ratio p v.val)^2) :
    4*#(pairs R) ≤ p := by
  let f : (↥(pairs R) × Bool × Bool) → ZMod p :=
    fun a => sgn a.2.1 (g a.1) + sgn a.2.2 (ratio p a.1.val)
  have hi : Function.Injective f := by
    rintro ⟨x,b,c⟩ ⟨y,d,e⟩ he
    have aux (v : ↥(pairs R)) (i j : Bool) :
        sgn i (g v) ^ 2 = 1 + sgn j (ratio p v.val) ^ 2 := by
      rw [sgn_sq,sgn_sq,hg]
    obtain ⟨h₁,h₂'⟩ := pointUnique h₂ (aux x b c) (aux y d e) he
    have hs' := congrArg (fun z : ZMod p => z^2) h₂'
    simp only [sgn_sq] at hs'
    have hx := squareInjective hR x y hs'
    subst y
    have hx' : g x ≠ 0 := by
      intro h
      have ht := hg x
      rw [h,zero_pow (by decide : 2 ≠ 0)] at ht
      exact hs ⟨ratio p x.val,by linear_combination ht⟩
    have hbd := signInj h₂ hx' h₁
    have hce := signInj h₂ (ratioNe hR x) h₂'
    rw [hbd,hce]
  have hc := Fintype.card_le_of_injective _ hi
  rw [ZMod.card,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe] at hc
  omega

lemma smallNonsquare (h₄ : p%4=3) (hp : 200000 < p) :
    ∃ a b : ℕ, 2*a^2<p ∧ 2*b^2<p ∧ ¬IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p) := by
  have hs : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using nd (p := p) (a:=2) (by omega) (by omega)
  have hR : 2*(p/2).sqrt^2 < p := by rw [sq]; have := Nat.sqrt_le (p/2); omega
  by_contra! hf
  have hsq (v : ↥(pairs (p/2).sqrt)) : ∃ u : ZMod p, u^2=1 + (ratio p v.val)^2 := by
    obtain ⟨⟨_,h₁⟩,⟨hb,h₂⟩,_⟩ := info v
    have ha' := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₁ 2)).trans_lt hR
    have hb' := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h₂ 2)).trans_lt hR
    obtain ⟨t,ht⟩ := hf _ _ ha' hb'
    have h₀ : (v.val.2:ZMod p) ≠ 0 := nd hb (by nlinarith)
    refine ⟨t/(v.val.2:ZMod p),?_⟩
    unfold ratio
    push_cast at ht
    field_simp
    linear_combination -ht
  choose g hg using hsq
  exact (not_le.mpr (many hp)) (upperLinear hs h₂ hR g hg)

end Fractions


lemma zeroOfAdjacent {p : ℕ} [Fact p.Prime] (h₄ : p%4=3) (h : Adjacent p) :
    ∃ m : ℕ, 0 < m ∧ 6*m^2 < 5*p^2 ∧ ZeroCross (p*m) := by
  obtain ⟨a,b,ha,hb,hd,hs,ht⟩ := h
  let A := a^2+b^2
  let D := a^2+4*b^2
  have ha' : A ≤ D := by unfold A D; omega
  have hp := (Fact.out : p.Prime).pos
  have hd' : 0 < D := lt_of_lt_of_le ha ha'
  have hns : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hr := rootAD ha (ha'.trans_lt hd) hs ((Fractions.sqSign hns _).resolve_left ht)
  obtain ⟨x,y,m,hm,hbs,hms⟩ := shortLattice (A := A) (D := D) hp
    (by exact_mod_cast ha) (by exact_mod_cast hd') (by push_cast; simpa [A,D] using hr)
  refine ⟨m.toNat,by omega,?_,zeroVector (x:=x) (y:=y) (a:=a) (b:=b) ?_⟩
  · have h₁ : 8*A*D < 5*p*p :=
      lt_of_le_of_lt (Nat.mul_le_mul_right D hb) (Nat.mul_lt_mul_of_pos_left hd (by positivity))
    have h₂ : 6*m.toNat^2 ≤ 8*A*D := by
      have he : 6*m^2 ≤ 8*(A:ℤ)*D := by linarith
      have h₃ : 6*(m.toNat:ℤ)^2 ≤ 8*(A:ℤ)*D := by rwa [Int.toNat_of_nonneg hm.le]
      exact_mod_cast h₃
    nlinarith
  · rw [Nat.cast_mul,Int.toNat_of_nonneg hm.le]
    exact hms

theorem primeZeroMultiple {p : ℕ} (hp : p.Prime) (h₈ : p%8=7) (hl : 200000 < p) :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ ZeroCross (p*m) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ha,hb,hn⟩ := Fractions.smallNonsquare (by omega) hl
  have h₂ : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr h₈)
  obtain ⟨m,hm,hb,hc⟩ := zeroOfAdjacent (by omega : p%4=3)
    (adjacentOfPair h₂ a b ha hb hn)
  exact ⟨m,hm,by nlinarith,hc⟩

def EisensteinSlice (n : ℕ) : Prop :=
  ∃ a b x y : ℕ, n = a^2+a*b+b^2 ∧ a*b=x^2+y^2

lemma ofEisenstein {n : ℕ} (h : EisensteinSlice n) : Good n := by
  obtain ⟨a,b,x,y,hn,h⟩ := h
  have he : (a:ℤ)*b=x^2+y^2 := by exact_mod_cast h
  refine ofInt a b x y ((x:ℤ)+y) (by positivity) ?_ ?_
  · rw [hn]
    push_cast
    linear_combination he
  · linear_combination he

lemma ofEisensteinRoot {n a b : ℕ} (h : n=a^2+a*b+b^2)
    (hr : IsSquare (-1:ZMod (a*b))) : Good n := by
  obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hr
  exact ofEisenstein ⟨a,b,x,y,h,he⟩


lemma ofEisensteinProduct {n a b x y z w : ℕ} (h : n=a^2+a*b+b^2)
    (ha : a=x^2+y^2) (hb : b=z^2+w^2) : Good n := by
  obtain ⟨r,s,he⟩ := Nat.sq_add_sq_mul ha hb
  exact ofEisenstein ⟨a,b,r,s,h,he⟩

def SixSlice (n : ℕ) : Prop :=
  ∃ u v l t : ℤ, (n:ℤ)=u^2+6*v^2 ∧ l^2+4*t^2=u^2+8*v^2 ∧ u^2 ≤ l^2

lemma ofSixSlice {n : ℕ} (h : SixSlice n) : Good n := by
  obtain ⟨u,v,l,t,hn,he,hl⟩ := h
  have hd : 2 ∣ l-u := by
    have hr := congrArg (fun x : ℤ => (x : ZMod 2)) he
    push_cast at hr
    have hh : ∀ i j a b : ZMod 2, i^2 + 4*a^2 = j^2 + 8*b^2 → i=j := by decide
    have heq := (ZMod.intCast_eq_intCast_iff l u 2).mp (hh _ _ _ _ hr)
    norm_num [Int.modEq_iff_dvd] at heq
    omega
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ : ∃ y : ℤ,l+u=2*y := ⟨x+u,by omega⟩
  have hx' : l=x+y := by omega
  have hy' : u=y-x := by omega
  rw [hx',hy'] at he hl
  rw [hy'] at hn
  refine ofInt x y (t+v) (t-v) t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination 2*hn - he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination he


def NegativeSixSlice (n : ℕ) : Prop :=
  ∃ s r m l : ℤ, (n:ℤ)=6*s^2-r^2 ∧ m^2+2*l^2=16*s^2-5*r^2 ∧
    4 ∣ m+r ∧ 4 ∣ r-m+2*l ∧ 4 ∣ r-m-2*l ∧ 4*l^2 ≤ (r-m)^2

lemma ofNegativeSixSlice {n : ℕ} (h : NegativeSixSlice n) : Good n := by
  obtain ⟨s,r,m,l,hn,he,⟨d,hd⟩,⟨x,hx⟩,⟨y,hy⟩,hl⟩ := h
  have hr : r=x+y+2*d := by omega
  have hm : m=2*d-(x+y) := by omega
  have hℓ : l=x-y := by omega
  rw [hr,hm,hℓ] at he hl
  rw [hr] at hn
  refine ofInt x y (s+d) (s-d) (x+y+d) (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 4*hn - he
  · apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
    linear_combination -he

namespace Pell

lemma nonsquare {d a b : ℤ} (hd : ¬IsSquare d) (hb : b ≠ 0) :
    a^2 ≠ d*b^2 := by
  intro he
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(a:ℚ)/b,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast hb))]
  exact_mod_cast he.symm

def Q (a b : ℤ) := a^2-6*b^2

lemma nonzero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : Q a b ≠ 0 := by
  unfold Q
  by_cases hb : b=0
  · have ha := h.resolve_right (not_not.mpr hb)
    simpa [hb] using pow_ne_zero 2 ha
  apply sub_ne_zero.mpr
  exact nonsquare (by decide +kernel) hb

lemma move {a b m : ℤ} (hm : 0 < m) (ha : |2*a| ≤ m) (hb : |2*b| ≤ m)
    (h : m^2 ≤ 6*b^2-a^2) : |(|a|+m)^2-6*b^2| < m^2 := by
  have ha' : 2*|a| ≤ m := by simpa [abs_mul] using ha
  have hl : 4*b^2 ≤ m^2 := by
    have hh := abs_le.mp hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]
  rw [abs_lt]
  constructor
  · nlinarith [sq_nonneg a,abs_nonneg a,sq_abs a]
  · by_contra! ht
    have h' : 2*|a|=m := by
      by_contra! hn
      nlinarith [sq_abs a,mul_pos hm (sub_pos.mpr (lt_of_le_of_ne ha' hn))]
    have he : 24*b^2=5*m^2 := by nlinarith [sq_abs a]
    exact nonsquare (d:=30) (a:=12*b) (b:=m) (by decide +kernel) hm.ne'
      (by linear_combination 6*he)


lemma centered (x m : ℤ) (hm : 0 < m) :
    ∃ a : ℤ, a ≡ x [ZMOD m] ∧ |2*a| ≤ m := by
  obtain ⟨k,h₁,h₂⟩ := center m x hm
  exact ⟨x-m*k,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩,abs_le.mpr ⟨h₁,h₂⟩⟩

lemma reduceQ (x y m : ℤ) (hm : 0 < m) :
    ∃ a b : ℤ, a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] ∧ |Q a b| < m^2 := by
  obtain ⟨a,ha,ha'⟩ := centered x m hm
  obtain ⟨b,hb,hb'⟩ := centered y m hm
  by_cases h : m^2 ≤ 6*b^2-a^2
  · have hh := move hm ha' hb' h
    rcases le_total 0 a with hz|hz
    · rw [abs_of_nonneg hz] at hh
      exact ⟨a+m,b,(show a+m ≡ a [ZMOD m] from
        Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩).trans ha,hb,hh⟩
    rw [abs_of_nonpos hz,show (-a+m)^2=(a-m)^2 by ring] at hh
    exact ⟨a-m,b,(show a-m ≡ a [ZMOD m] from
      Int.modEq_iff_dvd.mpr ⟨1,by ring⟩).trans ha,hb,hh⟩
  have hl := abs_le.mp ha'
  refine ⟨a,b,ha,hb,abs_lt.mpr ?_⟩
  unfold Q
  constructor
  · linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hl.2),sq_nonneg b]


lemma smaller {m : ℕ} {x y : ℤ} (hm : 0 < m) (hd : (m:ℤ) ∣ Q x y)
    (hn : ¬ ((m:ℤ) ∣ x ∧ (m:ℤ) ∣ y)) :
    ∃ a b : ℤ, ∃ k : ℕ, a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] ∧
      0 < k ∧ k < m ∧ (Q a b).natAbs=m*k := by
  obtain ⟨a,b,ha,hb,hl⟩ := reduceQ x y m (by omega)
  have he : Q a b ≡ Q x y [ZMOD m] :=
    (ha.pow 2).sub ((hb.pow 2).mul_left 6)
  have hd' : (m:ℤ) ∣ Q a b := by
    simpa using dvd_sub hd (Int.modEq_iff_dvd.mp he)
  obtain ⟨s,hs⟩ := hd'
  have hp : Q a b ≠ 0 := by
    apply nonzero
    by_contra! hh
    apply hn
    exact ⟨by simpa [hh.1] using Int.modEq_iff_dvd.mp ha,
      by simpa [hh.2] using Int.modEq_iff_dvd.mp hb⟩
  refine ⟨a,b,s.natAbs,ha,hb,?_,?_,?_⟩
  · rw [hs] at hp
    exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hp)
  · rw [hs,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),sq] at hl
    have := lt_of_mul_lt_mul_left hl (Int.natCast_nonneg _)
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  · rw [hs,Int.natAbs_mul,Int.natAbs_natCast]

lemma product {p m k : ℕ} {x y a b : ℤ} (hm : 0 < m)
    (h : (Q x y).natAbs=p*m) (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m])
    (h' : (Q a b).natAbs=m*k) :
    ∃ u v : ℤ, (Q u v).natAbs=p*k := by
  have hd : (m:ℤ) ∣ Q x y := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast,h]
    exact dvd_mul_left m p
  have h₁ : x*a-6*y*b ≡ Q x y [ZMOD m] :=
    (ha.mul_left x).sub (hb.mul_left (6*y)) |>.trans (by unfold Q; ring_nf; exact Int.ModEq.refl _)
  have h₂ : x*b-y*a ≡ 0 [ZMOD m] :=
    (hb.mul_left x).sub (ha.mul_left y) |>.trans (by rw [mul_comm x,sub_self])
  obtain ⟨u,hu⟩ := (show (m:ℤ) ∣ x*a-6*y*b by simpa using dvd_sub hd (Int.modEq_iff_dvd.mp h₁))
  obtain ⟨v,hv⟩ := (show (m:ℤ) ∣ x*b-y*a by simpa using Int.modEq_iff_dvd.mp h₂.symm)
  have he : Q x y*Q a b=(m:ℤ)^2*Q u v := by
    unfold Q
    linear_combination (x*a-6*y*b+m*u)*hu - 6*(x*b-y*a+m*v)*hv
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,h,h'] at he'
  refine ⟨u,v,?_⟩
  exact mul_left_cancel₀ (show m^2 ≠ 0 by positivity) (he'.symm.trans (by ring))



lemma descent {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hl : m < p)
    (x y : ℤ) (he : (Q x y).natAbs=p*m) : ∃ u v : ℤ, (Q u v).natAbs=p := by
  by_cases h : m=1
  · exact ⟨x,y,by simpa [h] using he⟩
  have hd : (m:ℤ) ∣ Q x y := Int.natCast_dvd.mpr (by rw [he]; exact dvd_mul_left _ _)
  have hn : ¬ ((m:ℤ) ∣ x ∧ (m:ℤ) ∣ y) := by
    rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    have hq : (↑(m*m):ℤ) ∣ Q x y := by
      refine ⟨Q r s,?_⟩
      rw [hr,hs,Nat.cast_mul]
      unfold Q
      ring
    rw [Int.natCast_dvd,he] at hq
    have hmp : m ∣ p := (mul_dvd_mul_iff_right hm.ne').mp hq
    rcases (Nat.dvd_prime hp).mp hmp with h₁|h₁ <;> omega
  obtain ⟨a,b,k,ha,hb,hk,hk',hf⟩ := smaller hm hd hn
  obtain ⟨u,v,hu⟩ := product hm he ha hb hf
  exact descent hp hk (hk'.trans hl) u v hu
termination_by m


lemma ofRoot {p : ℕ} (hp : p.Prime) (hr : IsSquare (6:ZMod p)) :
    ∃ x y : ℤ, (Q x y).natAbs=p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  have hd : (p:ℤ) ∣ Q r.val 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold Q
    push_cast
    rw [ZMod.natCast_zmod_val,sq,← hr]
    ring
  have hn : ¬ ((p:ℤ) ∣ (r.val:ℤ) ∧ (p:ℤ) ∣ 1) := by
    intro h
    exact hp.not_dvd_one (by exact_mod_cast h.2)
  obtain ⟨a,b,k,_,_,hk,hl,he⟩ := smaller hp.pos hd hn
  exact descent hp hk hl a b he

lemma bounded {p : ℕ} (hp : 0 < p) (x y : ℤ) (h : (p:ℤ)=6*y^2-x^2) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 := by
  have h₁ : (p:ℤ)=6*|y|^2-|x|^2 := by simpa [sq_abs] using h
  have h₂ : (0:ℤ) < p := by exact_mod_cast hp
  have hy : 0 < |y| := by
    have hh := abs_nonneg y
    by_contra! hf
    have : |y|=0 := by omega
    rw [this] at h₁
    nlinarith [sq_nonneg |x|]
  by_cases hl : |x| ≤ 2*|y|
  · exact ⟨|x|,|y|,abs_nonneg _,hy,hl,h₁⟩
  have hb : 2*|x| < 5*|y| := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*|x|+5*|y| by positivity)]
  exact bounded hp (5*|x|-12*|y|) (5*|y|-2*|x|) (by rw [h₁]; ring)
termination_by y.natAbs
decreasing_by
  have hi : abs (5*|y|-2*|x|) < |y| := abs_lt.mpr (by constructor <;> omega)
  exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hi)


lemma negativePrimary {p : ℕ} (hp : p.Prime) (h : p%24=23) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
  have h₃ : IsSquare (3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hn : ¬IsSquare (p : ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=2 by omega]
      have hx : ∀ r : ZMod 3, (2:ZMod 3) ≠ r*r := by decide
      rintro ⟨x,hx'⟩
      exact hx x (by simpa using hx')
    simpa using he.mpr hn
  obtain ⟨x,y,hxy⟩ := ofRoot hp (by simpa using (show IsSquare (6:ZMod p) from
      (by convert h₂.mul h₃ using 1 <;> first | rfl | norm_num)))
  apply bounded hp.pos x y
  unfold Q at hxy
  have hh : x^2-6*y^2 ≠ (p:ℤ) := by
    intro h'
    have he := congrArg (fun z : ℤ => (z:ZMod 3)) h'
    push_cast at he
    rw [← ZMod.natCast_mod p 3,show p%3=2 by omega] at he
    have hn : ∀ a b : ZMod 3, a^2-6*b^2 ≠ (↑(2:ℕ):ZMod 3) := by decide
    exact hn _ _ he
  omega


lemma positivePrimary {p : ℕ} (hp : p.Prime) (h : p%24=7) :
    ∃ u v : ℤ, (p:ℤ)=u^2+6*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
  have h₃ : IsSquare (-3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hs : IsSquare (p:ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=1 by omega]
      exact ⟨1,by simp⟩
    have hn := (legendreSym.eq_neg_one_iff' p (a:=3)).mpr (mt he.mp (not_not.mpr hs))
    have ht : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      push_cast
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    by_contra hh
    have hne := (legendreSym.eq_neg_one_iff p (a:= -1*(↑(3:ℕ)))).mpr (by simpa using hh)
    rw [legendreSym.mul,ht,hn] at hne
    norm_num at hne
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=6)
    hp.pos (by decide) (by convert h₂.mul h₃ using 1 <;> first | rfl | norm_num)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [he]; ring⟩
  have hmod := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hmod
  rw [← ZMod.natCast_mod p 8,show p%8=7 by omega] at hmod
  have hn : ∀ i j : ZMod 8, (↑(7:ℕ):ZMod 8) ≠ 2*i^2+2*0*i*j+3*j^2 := by decide +kernel
  exact (hn u v hmod).elim

end Pell
lemma eisensteinPrimary {p : ℕ} (hp : p.Prime) (h : p%24=7) :
    ∃ x y : ℕ, p=x^2+x*y+y^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₃ : IsSquare (-3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hs : IsSquare (p:ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=1 by omega]
      exact ⟨1,by simp⟩
    have hn := (legendreSym.eq_neg_one_iff' p (a:=3)).mpr (mt he.mp (not_not.mpr hs))
    have ht : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      push_cast
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    by_contra hh
    have hne := (legendreSym.eq_neg_one_iff p (a:= -1*(↑(3:ℕ)))).mpr (by simpa using hh)
    rw [legendreSym.mul,ht,hn] at hne
    norm_num at hne
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=3)
    hp.pos (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=3) ∨ (a=2 ∧ b=1 ∧ c=2) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h₁ : (p:ℤ)=|u|^2+3*|v|^2 := by rw [sq_abs,sq_abs,he];ring
    have h₂ : p=u.natAbs^2+3*v.natAbs^2 := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h₁
      exact_mod_cast h₁
    rcases le_total v.natAbs u.natAbs with hs|hs
    · refine ⟨u.natAbs-v.natAbs,2*v.natAbs,?_⟩
      zify [hs] at h₂ ⊢
      linear_combination h₂
    · refine ⟨v.natAbs-u.natAbs,v.natAbs+u.natAbs,?_⟩
      zify [hs] at h₂ ⊢
      linear_combination h₂
  have hdiv : (2:ℤ) ∣ p := ⟨u^2+u*v+v^2,by rw [he];ring⟩
  omega


lemma eisensteinObstruction {p : ℕ} (hp : p.Prime) (h : p%24=7) (hf : ¬Good p) :
    ∃ x y q : ℕ, p=x^2+x*y+y^2 ∧ q.Prime ∧ q%4=3 ∧ q^2 ≤ p ∧ q ∣ x*y ∧
      ¬Even (padicValNat q (x*y)) ∧ ¬IsSquare (q:ZMod p) := by
  obtain ⟨x,y,he⟩ := eisensteinPrimary hp h
  have hns : ¬ ∃ a b : ℕ, x*y=a^2+b^2 := by
    rintro ⟨a,b,ha⟩
    exact hf (ofEisenstein ⟨x,y,a,b,he,ha⟩)
  rw [Nat.eq_sq_add_sq_iff] at hns
  push Not at hns
  obtain ⟨q,hq,hr,hv⟩ := hns
  obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hq
  have hh : q^2 ≤ p ∧ IsSquare (p:ZMod q) := by
    rcases hpr.dvd_mul.mp hd with hx|hy
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)) hx
      have hx' : (x:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hx
      exact ⟨by nlinarith,⟨y,by rw [he]; push_cast; simp [hx',sq]⟩⟩
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)) hy
      have hy' : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hy
      exact ⟨by nlinarith,⟨x,by rw [he]; push_cast; simp [hy',sq]⟩⟩
  refine ⟨x,y,q,he,hpr,hr,hh.1,hd,hv,?_⟩
  have hne' : p ≠ q := by have := hpr.two_le; nlinarith [hh.1]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hpr⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p%4=3) hr hne']
  exact not_not.mpr hh.2

lemma rootTwoRep {n : ℕ} (hn : 0 < n) (h : IsSquare (-2 : ZMod n)) :
    ∃ x y : ℤ, (n:ℤ)=x^2+2*y^2 := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 2) hn (by decide) (by simpa)
  have : a = 1 := by nlinarith
  subst a
  have : b = 0 := by omega
  subst b
  have : c = 2 := by norm_num at hd; exact hd
  subst c
  exact ⟨u,v,by rw [he];ring⟩

lemma oddH {n H : ℕ} {s r : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (H:ℤ)=16*s^2-5*r^2) : r%2=1 ∧ H%8=3 := by
  have hs : (n:ZMod 2)=1 := by rw [← ZMod.natCast_mod n 2,show n%2=1 by omega]; rfl
  have ht := congrArg (fun z : ℤ => (z:ZMod 2)) hn
  push_cast at ht
  rw [hs] at ht
  have h₁ : r%2 = 1 := by
    by_contra! h
    have hr : (r:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)
    rw [hr,show (6:ZMod 2)=0 by decide] at ht
    simp at ht
  refine ⟨h₁,?_⟩
  have hr : r^2%8=1 := by
    rw [sq,Int.mul_emod]
    have : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  omega


lemma oddPairH {H : ℕ} {m l : ℤ} (he : (H:ℤ)=m^2+2*l^2) (hh : H%8=3) :
    m%2=1 ∧ l%2=1 := by
  have haux (u : ℤ) : (u%2=0 ∧ u^2%4=0) ∨ (u%2=1 ∧ u^2%4=1) := by
    rw [sq,Int.mul_emod]
    have : u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> norm_num <;> omega
  have hm := haux m
  have hl := haux l
  omega

lemma minusNormSign {r s m l : ℤ} (he : m^2+2*l^2=16*s^2-5*r^2)
    (hb : 3*s^2 ≤ r^2) : 4*l^2 ≤ (r-m)^2 := by
  nlinarith [sq_nonneg (r-3*m)]

lemma ofMinusNormRoot {n H : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (H:ℤ)=16*s^2-5*r^2) (hb : 3*s^2 ≤ r^2) (h : IsSquare (-2 : ZMod H)) :
    Good n := by
  obtain ⟨hr,hH⟩ := oddH hp hn he
  obtain ⟨m,l,hm⟩ := rootTwoRep (by omega : 0 < H) h
  obtain ⟨hmo,hlo⟩ := oddPairH hm hH
  apply ofNegativeSixSlice
  by_cases hs : 4 ∣ m+r
  · exact ⟨s,r,m,l,hn,hm.symm.trans he,hs,by omega,by omega,minusNormSign (hm.symm.trans he) hb⟩
  have hh : (-m)^2+2*l^2=16*s^2-5*r^2 := by rw [neg_sq,← hm,he]
  exact ⟨s,r,-m,l,hn,hh,by omega,by omega,by omega,minusNormSign hh hb⟩

lemma ofMinusNormPrime {n H : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (H:ℤ)=16*s^2-5*r^2) (hb : 3*s^2 ≤ r^2) (h : H.Prime) :
    Good n := by
  have : Fact H.Prime := ⟨h⟩
  have h₃ := (oddH hp hn he).2
  exact ofMinusNormRoot hp hn he hb ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (.inr h₃))

def PrimeRestriction (p m : ℕ) : Prop :=
  ((¬IsSquare (p : ZMod 13) ∨ ¬IsSquare (p : ZMod 17)) → m=2) ∧
  (∃ r : ℕ, 0 < r ∧ r < p ∧ ZeroCross (p*r)) ∧
  ((p%24=7 ∧ (∃ u v : ℤ, (p:ℤ)=u^2+6*v^2) ∧
    ∃ x y q : ℕ, p=x^2+x*y+y^2 ∧ q.Prime ∧ q%4=3 ∧ q^2 ≤ p ∧ q ∣ x*y ∧
      ¬Even (padicValNat q (x*y)) ∧ ¬IsSquare (q:ZMod p)) ∨
   (p%24=23 ∧ ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 ∧
      ∀ H : ℕ, (H:ℤ)=16*s^2-5*r^2 → 3*s^2 ≤ r^2 → ¬IsSquare (-2 : ZMod H)))

lemma primeRestrictionOfFailure {p m : ℕ} (hm : MinimalFailure p m) (hp : p.Prime) :
    PrimeRestriction p m := by
  have hr := hm.residual.prime_case hp
  have h₈ : p%8=7 := by omega
  refine ⟨?_,primeZeroMultiple hp h₈ hm.large,?_⟩
  · intro h
    have ht := hm.least.least 2 (by decide) (ofZeroCross (doublePrime hp hr h))
    have hl := hm.nontrivial
    omega
  have hd : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  rcases (show p%24=7 ∨ p%24=23 by omega) with h|h
  · exact .inl ⟨h,Pell.positivePrimary hp h,eisensteinObstruction hp h hm.failure⟩
  obtain ⟨r,s,hr,hs,hb,hp'⟩ := Pell.negativePrimary hp h
  exact .inr ⟨h,r,s,hr,hs,hb,hp',fun _ he hs' hh =>
    hm.failure (ofMinusNormRoot h₈ hp' he hs' hh)⟩

def MissingSlices (n : ℕ) :=
  ¬ShortVector n ∧ ¬EisensteinSlice n ∧ ¬SixSlice n ∧ ¬NegativeSixSlice n

lemma missingOfFailure {n : ℕ} (hn : ¬ Good n) : MissingSlices n :=
  ⟨mt ofShortVector hn,mt ofEisenstein hn,mt ofSixSlice hn,mt ofNegativeSixSlice hn⟩
lemma smallGood (n : ℕ) (hn : n ≤ 200000) : Good n := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree n
  by_cases hb : b=0
  · subst b
    exact ofInt 0 0 0 0 0 (by simp) (by simp) (by simp)
  have hle : a ≤ 200000 :=
    (Nat.le_mul_of_pos_left a (show 0 < b^2 by positivity)).trans hn
  apply scale
  by_contra hf
  have hr := residualOfFailure ha hf
  exact hf (filtered a (Nat.zero_le _) (by omega) (passesOf hle ha hr.negOne hr.negTwo))

lemma multiplierBound {n m : ℕ} (hn : 1 < n) (hm : LeastMultiplier n m) : 4*m < 3*n :=
  leastRatio smallGood hn hm

def AngleRestriction (n : ℕ) :=
  (n.Prime → ¬IsSquare (n : ZMod 13) → Sector26 n) ∧
    (IsSquare (-26 : ZMod n) → (n:ZMod 8)=5 ∨ (n:ZMod 8)=7 → Sector26 n)

lemma angleOfFailure {n : ℕ} (h : Residual n) (hn : 0 < n) (hf : ¬ Good n) :
    AngleRestriction n := by
  refine ⟨fun hp => ?_,fun hq hr => sectorOfFailure (ofRoot26 hn hq hr) hf⟩
  have hh := h.prime_case hp
  exact fun hq => primeSector hp (by omega) hq hf

lemma remainingCase (h : ∀ n m : ℕ, MinimalFailure n m → AngleRestriction n →
    (n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9) → ¬ShortVector n → BinaryFamily n)
    (n : ℕ) : Good n := by
  by_contra hn
  obtain ⟨k,m,hk⟩ := minimalFailure smallGood ⟨n,hn⟩
  have ha := angleOfFailure hk.residual (by have := hk.large; omega) hk.failure
  apply hk.failure
  refine ofFamily (h k m hk ha ?_ (mt ofShortVector hk.failure))
  intro hp h₁₃
  have hr := hk.residual.prime_case hp
  exact primeBound26 hp (by omega) h₁₃ hk.least hk.failure
structure Frame where
  a : ℤ
  s : ℤ
  d : ℤ
  t : ℤ

namespace Frame

def F (p : Frame) := p.a^2+6*p.s^2-2*p.d^2-2*p.t^2
def C (p : Frame) := p.a^2+4*p.s^2+4*p.d^2
def B (p u : Frame) := p.a*u.a+4*p.s*u.s+4*p.d*u.d
def line (p u : Frame) (k : ℤ) :=
  Frame.mk (p.a*k+u.a) (p.s*k+u.s) (p.d*k+u.d) (p.t*k+u.t)
def scale (p : Frame) (e : ℤ) := Frame.mk (e*p.a) (e*p.s) (e*p.d) (e*p.t)

lemma ofFrame {n : ℕ} {p : Frame} {l : ℤ} (hn : p.F=n)
    (he : p.C+l^2=2*n) (hs : l^2 ≤ p.a^2) : Good n := by
  unfold F at hn
  unfold C at he
  have hd : 2 ∣ p.a-l := by
    have h := congrArg (fun v : ℤ => (v : ZMod 2)) he
    push_cast at h
    have ha : ∀ x y z w n : ZMod 2, x^2+4*y^2+4*z^2+w^2=2*n → x=w := by decide
    have hh := (ZMod.intCast_eq_intCast_iff p.a l 2).mp (ha _ _ _ _ _ h)
    norm_num [Int.modEq_iff_dvd] at hh
    omega
  obtain ⟨y,hy⟩ := hd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, p.a+l=2*x := ⟨y+l,by omega⟩
  have h₁ : p.a=x+y := by omega
  have h₂ : l=x-y := by omega
  rw [h₁,h₂] at he hs
  rw [h₁] at hn
  refine ofInt x y (p.s+p.d) (p.s-p.d) p.t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 2*hn - he

def posF (p : Frame) := p.a^2-2*p.s^2+6*p.d^2+2*p.t^2

lemma ofPositiveFrame {n : ℕ} {p : Frame} {l : ℤ} (hn : p.posF=n)
    (he : p.C+l^2=2*n) (hs : p.a^2 ≤ l^2) : Good n := by
  unfold posF at hn
  unfold C at he
  have hd : 2 ∣ p.a-l := by
    have h := congrArg (fun v : ℤ => (v : ZMod 2)) he
    push_cast at h
    have ha : ∀ x y z w n : ZMod 2, x^2+4*y^2+4*z^2+w^2=2*n → x=w := by decide
    have hh := (ZMod.intCast_eq_intCast_iff p.a l 2).mp (ha _ _ _ _ _ h)
    norm_num [Int.modEq_iff_dvd] at hh
    omega
  obtain ⟨y,hy⟩ := hd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, p.a+l=2*x := ⟨y+l,by omega⟩
  have h₁ : p.a=x+y := by omega
  have h₂ : l=x-y := by omega
  rw [h₁,h₂] at he hs
  rw [h₁] at hn
  refine ofInt x (-y) (p.s+p.d) (p.s-p.d) p.t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination he - 2*hn


end Frame
end FourSquareRefinement

namespace FourSquareRefinement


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

end Point
end FourSquareRefinement
namespace FourSquareRefinement.Frame

def Ready (n : ℕ) (p : Frame) (pos : Bool) : Prop :=
  ∃ a t z w l : ℤ, p.a=2*a ∧ p.t=2*t ∧ p.s=z+w ∧ p.d=z-w ∧
    p.C+4*l^2=8*(n:ℤ) ∧ (if pos then a^2 ≤ l^2 else l^2 ≤ a^2)

lemma readyParity {n : ℕ} {a z w l : ℤ}
    (h : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ)) : 2 ∣ a-l := by
  have he := congrArg (fun x : ℤ => (x:ZMod 2)) h
  push_cast at he
  have hz : ∀ a z w l u : ZMod 2, a^2+2*z^2+2*w^2+l^2=2*u → a=l := by decide
  exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hz _ _ _ _ _ he)).symm

lemma ofReadyMinus {n : ℕ} {p : Frame} (hb : p.F=4*(n:ℤ))
    (hr : Ready n p false) : Good n := by
  obtain ⟨a,t,z,w,l,ha,ht,hs,hd,hc,hl⟩ := hr
  change l^2 ≤ a^2 at hl
  simp only [C,F,ha,hs,hd,ht] at hb hc
  have hn : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hc
  obtain ⟨y,hy⟩ := readyParity hn
  have he : a = l+2*y := by omega
  rw [he] at hb hn hl
  exact ofInt (l+y) y z w t (by nlinarith) (by linarith) (by linarith)

lemma ofReadyPlus {n : ℕ} {p : Frame} (hb : p.posF=4*(n:ℤ))
    (hr : Ready n p true) : Good n := by
  obtain ⟨a,t,z,w,l,ha,ht,hs,hd,hc,hl⟩ := hr
  change a^2 ≤ l^2 at hl
  simp only [C,posF,ha,hs,hd,ht] at hb hc
  have hn : a^2+2*z^2+2*w^2+l^2=2*(n:ℤ) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination hc
  obtain ⟨y,hy⟩ := readyParity hn
  have he : a = l+2*y := by omega
  rw [he] at hb hn hl
  exact ofInt (-y) (l+y) z w t (by nlinarith) (by linarith) (by linarith)

lemma readyOfGood {n : ℕ} (hg : Good n) :
    (∃ p : Frame, p.posF=4*(n:ℤ) ∧ Ready n p true) ∧
    (∃ p : Frame, p.F=4*(n:ℤ) ∧ Ready n p false) := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := hg
  rw [← sq] at ht
  constructor
  · refine ⟨⟨2*((y:ℤ)-x),z+w,z-w,2*t⟩,?_,(y:ℤ)-x,t,z,w,x+y,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [posF]; linear_combination -4*hn - 8*ht
    · simp only [C]; linear_combination -8*hn
    · simp only [if_true]; nlinarith [show (0:ℤ) ≤ x*(y:ℤ) by positivity]
  · refine ⟨⟨2*((x:ℤ)+y),z+w,z-w,2*t⟩,?_,(x:ℤ)+y,t,z,w,(x:ℤ)-y,rfl,rfl,rfl,rfl,?_,?_⟩
    · simp only [F]; linear_combination -4*hn + 8*ht
    · simp only [C]; linear_combination -8*hn
    · change ((x:ℤ)-y)^2 ≤ ((x:ℤ)+y)^2
      nlinarith [show (0:ℤ) ≤ x*(y:ℤ) by positivity]

end FourSquareRefinement.Frame
namespace FourSquareRefinement

structure Spin where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Spin

def H (f : Spin) : ℤ := 2*f.a^2+f.b^2+2*f.c^2+f.d^2
def dot (f g : Spin) : ℤ := 2*f.a*g.a+f.b*g.b+2*f.c*g.c+f.d*g.d
def omegaPair (f g : Spin) : ℤ := f.a*g.b-f.b*g.a+f.c*g.d-f.d*g.c
def addMul (f g : Spin) (u v : ℤ) :=
  Spin.mk (u*f.a+v*g.a) (u*f.b+v*g.b) (u*f.c+v*g.c) (u*f.d+v*g.d)

def X (f g : Spin) : ℤ := f.b*g.c-f.c*g.b
def Y (f g : Spin) : ℤ := f.a*g.d-f.d*g.a
def Z (f g : Spin) : ℤ := f.c*g.a-f.a*g.c
def W (f g : Spin) : ℤ := f.b*g.d-f.d*g.b
def T (f g : Spin) : ℤ := f.c*g.d-f.d*g.c

def Produces (f g : Spin) (p : Point) : Prop :=
  f.omegaPair g=0 ∧ f.X g=p.x ∧ f.Y g=p.y ∧ f.Z g=p.z ∧ f.W g=2*p.w ∧ f.T g=p.t

lemma cone {f g : Spin} {p : Point} (h : f.Produces g p) : p.Q=0 := by
  obtain ⟨h,hx,hy,hz,hw,ht⟩ := h
  unfold Point.Q
  rw [← hx,← hy,← hz,mul_right_comm 2,← hw,← ht]
  simp only [omegaPair,X,Y,Z,W,T] at *
  linear_combination -(f.c*g.d-f.d*g.c)*h

lemma splitPair (x y : ℤ) :
    ∃ m a b u v : ℤ, x=m*a ∧ y=m*b ∧ u*a+v*b=1 := by
  rcases Nat.eq_zero_or_pos (x.gcd y) with h|h
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨0,1,0,1,0,by decide⟩
  obtain ⟨a,b,hab,hx,hy⟩ := Int.exists_gcd_one h
  obtain ⟨u,v,huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  exact ⟨x.gcd y,a,b,u,v,hx.trans (mul_comm _ _),hy.trans (mul_comm _ _),huv⟩

lemma splitTriple (x y z : ℤ) :
    ∃ m a b c u v w : ℤ, x=m*a ∧ y=m*b ∧ z=m*c ∧ u*a+v*b+w*c=1 := by
  obtain ⟨d,a,b,u,v,hx,hy,he⟩ := splitPair x y
  obtain ⟨m,j,c,i,w,hd,hz,hc⟩ := splitPair d z
  refine ⟨m,j*a,j*b,c,i*u,i*v,w,by rw [hx,hd,mul_assoc],by rw [hy,hd,mul_assoc],hz,?_⟩
  linear_combination i*j*he+hc

lemma decompose (p : Point) (hp : p.Q=0) : ∃ f g : Spin, f.Produces g p := by
  obtain ⟨m,x,z,t,A,B,C,hx,hz,ht,h⟩ := splitTriple p.x p.z p.t
  by_cases hm : m=0
  · exact ⟨⟨p.y,2*p.w,0,0⟩,⟨0,0,0,1⟩,by
      simp [Produces,omegaPair,X,Y,Z,W,T,hx,hz,ht,hm]⟩
  have he : x*p.y+2*z*p.w=t*p.t := by
    apply mul_left_cancel₀ hm
    unfold Point.Q at hp
    linear_combination hp - p.y*hx - 2*p.w*hz + p.t*ht
  refine ⟨⟨-z,x,0,-t⟩,⟨A*p.t+C*p.y,B*p.t+2*C*p.w,m,2*A*p.w-B*p.y⟩,?_⟩
  simp only [Produces,omegaPair,X,Y,Z,W,T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination -p.t*h - C*he - ht
  · linear_combination -hx
  · linear_combination p.y*h - A*he
  · linear_combination -hz
  · linear_combination 2*p.w*h - B*he
  · linear_combination -ht

end Spin
end FourSquareRefinement










namespace FourSquareRefinement.Spin
lemma pointOfGood {n : ℕ} (h : Good n) :
    ∃ p : Point, p.Q=0 ∧ 0 ≤ p.x*p.y ∧ p.N=n := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := h
  rw [← sq] at ht
  exact ⟨⟨x,y,z,w,t⟩,sub_eq_zero.mpr ht,show (0:ℤ) ≤ x*(y:ℤ) by positivity,hn.symm⟩

lemma ofPoint {n : ℕ} {p : Point} (hq : p.Q=0) (hs : 0 ≤ p.x*p.y) (hn : p.N=n) :
    Good n := ofInt p.x p.y p.z p.w p.t hs hn.symm (sub_eq_zero.mp hq)

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Seven

lemma centerSigned (a b : ℤ) (ha : a≠0) :
    ∃ k : ℤ, -|a| ≤ 2*(b-a*k) ∧ 2*(b-a*k) ≤ |a| := by
  obtain ⟨k,hk,hk'⟩ := center |a| b (abs_pos.mpr ha)
  rcases le_total 0 a with h|h
  · exact ⟨k,by rw [abs_of_nonneg h] at *; exact ⟨hk,hk'⟩⟩
  · exact ⟨-k,by rw [abs_of_nonpos h] at *; rw [mul_neg]; simp only [neg_mul] at *; exact ⟨hk,hk'⟩⟩

lemma pellReduce (a b c u v : ℤ) (ha : a≠0) (hd : a*c=b^2-2) :
    ∃ x y : ℤ, a*u^2+2*b*u*v+c*v^2 = 2*x^2-y^2 := by
  obtain ⟨k,hk,hk'⟩ := centerSigned a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  have hs : a*s = r^2-2 := by unfold r s; linear_combination hd
  have ht : a*u^2+2*b*u*v+c*v^2 = a*(u+k*v)^2+2*r*(u+k*v)*v+s*v^2 := by
    unfold r s
    ring
  rw [ht]
  change -|a| ≤ 2*r at hk
  change 2*r ≤ |a| at hk'
  by_cases h : |a|=1
  · have hr : r=0 := by omega
    rw [hr] at hs ⊢
    rcases abs_eq_abs.mp (show |a|=|(1:ℤ)| by simpa using h) with ha'|ha'
    · have he : s= -2 := by rw [ha'] at hs; linarith
      exact ⟨u+k*v+v,u+k*v+2*v,by rw [ha',he]; ring⟩
    · have he : s=2 := by rw [ha'] at hs; linarith
      exact ⟨v,u+k*v,by rw [ha',he]; ring⟩
  have h₁ : 2 ≤ |a| := by have := abs_pos.mpr ha; omega
  have h₂ : 4*r^2 ≤ |a|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
  have hs' : s≠0 := by
    intro hz
    rw [hz] at hs
    rcases lt_or_ge r (-1) with hh|hh
    · nlinarith
    rcases lt_or_ge 1 r with hh|hh <;> nlinarith
  have hl : |s| < |a| := by
    apply lt_of_mul_lt_mul_left _ (abs_nonneg a)
    rw [← abs_mul,hs,abs_lt]
    constructor <;> nlinarith [sq_nonneg r]
  obtain ⟨x,y,he⟩ := pellReduce s r a v (u+k*v) hs' (by rw [mul_comm,hs])
  exact ⟨x,y,by rw [← he]; ring⟩
termination_by a.natAbs
decreasing_by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hl
  omega

lemma pellTwo {n : ℕ} (hn : 0<n) (hr : IsSquare (2:ZMod n)) :
    ∃ x y : ℤ, 0 < x ∧ (n:ℤ)=2*x^2-y^2 := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := hr
  have hd : (n:ℤ) ∣ (r.val:ℤ)^2-2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,sq,← hr,sub_self]
  obtain ⟨c,hc⟩ := hd
  obtain ⟨x,y,he⟩ := pellReduce n r.val c 1 0 (by omega) hc.symm
  simp only [one_pow,mul_one,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at he
  have hx : x≠0 := by
    intro hz
    rw [hz] at he
    nlinarith [show 0 < (n:ℤ) by omega,sq_nonneg y]
  exact ⟨|x|,y,abs_pos.mpr hx,by rwa [sq_abs]⟩

end FourSquareRefinement.Seven
namespace FourSquareRefinement.Seven

lemma factor {m : ℕ} (h : ¬IsSquare (m:ZMod 7)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬IsSquare (q:ZMod 7) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : 1 < m := by
      by_contra! hl
      interval_cases m <;> apply h
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    have hp := Nat.minFac_prime hm.ne'
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    by_cases he : IsSquare (m.minFac:ZMod 7)
    · have hl : k < m := by nlinarith [hp.two_le]
      have hn : ¬IsSquare (k:ZMod 7) := by
        intro h'
        apply h
        have hmk := he.mul h'
        rw [hk,Nat.cast_mul]
        exact hmk
      obtain ⟨q,hq,hq',hns⟩ := ih k hl hn
      exact ⟨q,hq,dvd_trans hq' (by rw [hk]; exact dvd_mul_left _ _),hns⟩
    exact ⟨_,hp,Nat.minFac_dvd m,he⟩

lemma reciprocity {q : ℕ} [Fact q.Prime] (ho : q≠2) (h₇ : q≠7) :
    IsSquare (-7:ZMod q) ↔ IsSquare (q:ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : q.Prime := Fact.out
  have hne : (7:ZMod q)≠0 := by
    intro h
    have hd : q ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q).mp (by simpa)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with he|he
    · exact hp.ne_one he
    · exact h₇ he
  have hodd := hp.eq_two_or_odd.resolve_left ho
  rcases (show q%4=1 ∨ q%4=3 by omega) with hr|hr
  · have hc := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=7) hr (by decide)
    have hm : IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hrel : IsSquare (-7:ZMod q) ↔ IsSquare (7:ZMod q) := by
      constructor <;> intro h <;> simpa using hm.mul h
    exact hrel.trans (by simpa using hc)
  have hc : IsSquare (q:ZMod 7) ↔ ¬IsSquare (7:ZMod q) := by
    simpa using ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=7) (q:=q)
      (by decide) hr h₇.symm
  rw [hc]
  have hm : ¬IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  constructor
  · intro h h'
    exact hm (by simpa [hne] using h.div h')
  · intro h
    by_contra h'
    have ht := (legendreSym.eq_neg_one_iff q (a:=(7:ℤ))).mpr (by simpa)
    have ht' := (legendreSym.eq_neg_one_iff q (a:=(-7:ℤ))).mpr (by simpa)
    have ht'' := (legendreSym.eq_neg_one_iff q (a:=(-1:ℤ))).mpr (by simpa)
    rw [show (-7:ℤ)= -1*7 by norm_num,legendreSym.mul,ht,ht''] at ht'
    norm_num at ht'

end FourSquareRefinement.Seven
namespace FourSquareRefinement.Seven

lemma inert {q : ℕ} (hq : q.Prime) (hn : ¬IsSquare (q:ZMod 7)) :
    q≠2 ∧ q≠7 ∧ ¬IsSquare (-7:ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h₂ : q≠2 := fun he => hn (by subst q; exact ⟨3,by decide⟩)
  have h₇ : q≠7 := fun he => hn (by subst q; exact ⟨(0:ZMod 7),by rw [ZMod.natCast_self,zero_mul]⟩)
  exact ⟨h₂,h₇,mt (reciprocity h₂ h₇).mp hn⟩

lemma inertDvd {q : ℕ} (hq : q.Prime) (hn : ¬IsSquare (q:ZMod 7)) {b v : ℤ}
    (hd : (q:ℤ) ∣ b^2+7*v^2) : (q:ℤ) ∣ b ∧ (q:ℤ) ∣ v := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv : (v:ZMod q)=0 := by
    by_contra h
    apply (inert hq hn).2.2
    refine ⟨(b:ZMod q)/v,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 h)]
    linear_combination -hd
  rw [hv] at hd
  simp at hd
  exact ⟨hd,hv⟩

def Clean (u t b v : ℤ) :=
  ∀ q : ℕ, q.Prime → ¬IsSquare (q:ZMod 7) →
    (q:ℤ) ∣ u → (q:ℤ) ∣ t → (q:ℤ) ∣ b → (q:ℤ) ∣ v → False

lemma normSquare (u t b v : ℤ) (hu : 0 ≤ u) (he : u*t=b^2+7*v^2) (hc : Clean u t b v) :
    IsSquare (u:ZMod 7) := by
  by_contra h
  have hp : 0 < u := by
    by_contra! he
    have hu0 : u=0 := by omega
    exact h ⟨0,by simp [hu0]⟩
  obtain ⟨q,hq,hd,hn⟩ := factor (m:=u.natAbs) (by rwa [← Int.cast_natCast,
    Int.natAbs_of_nonneg hu])
  have hd' : (q:ℤ) ∣ u := Int.natCast_dvd.mpr hd
  obtain ⟨hb,hv⟩ := inertDvd hq hn (b:=b) (v:=v) (he ▸ dvd_mul_of_dvd_left hd' t)
  have hnt : ¬(q:ℤ) ∣ t := fun ht => hc q hq hn hd' ht hb hv
  obtain ⟨B,hB⟩ := hb
  obtain ⟨V,hV⟩ := hv
  have h₁ : u*t=(q:ℤ)^2*(B^2+7*V^2) := by rw [he,hB,hV]; ring
  have h₂ : (q:ℤ)^2 ∣ u := by
    apply (Nat.prime_iff_prime_int.mp hq).pow_dvd_of_dvd_mul_right
    · exact hnt
    · exact ⟨_,h₁⟩
  obtain ⟨U,hU⟩ := h₂
  have hq' : 2 ≤ (q:ℤ) := by exact_mod_cast hq.two_le
  have hU' : 0 < U := pos_of_mul_pos_right (hU ▸ hp) (sq_nonneg _)
  have hl : U < u := by
    have hq2 : (2:ℤ) ≤ (q:ℤ)^2 := by nlinarith
    nlinarith
  have h₃ : U*t=B^2+7*V^2 := by
    apply mul_left_cancel₀ (show (q:ℤ)^2 ≠ 0 by positivity)
    rw [← h₁,← mul_assoc,← hU]
  have h₄ : Clean U t B V := by
    intro r hr hn' h₁ h₂ h₃ h₄
    apply hc r hr hn' _ h₂
    · rw [hB]; exact dvd_mul_of_dvd_right h₃ _
    · rw [hV]; exact dvd_mul_of_dvd_right h₄ _
    · rw [hU]; exact dvd_mul_of_dvd_right h₁ _
  have hs := normSquare U t B V hU'.le h₃ h₄
  apply h
  rw [hU]
  push_cast
  exact (IsSquare.sq (q:ZMod 7)).mul hs
termination_by u.toNat
decreasing_by omega

end FourSquareRefinement.Seven















































































namespace FourSquareRefinement.Boost


lemma paritySquare (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide

end FourSquareRefinement.Boost






namespace FourSquareRefinement.Path
open Point
def Valid (p : Point) := p.Q=0 ∧ 0 ≤ p.x*p.y ∧ 0 < p.N
def weight (p : Point) := |p.x| + |p.y| + |p.z| + |p.w|
end FourSquareRefinement.Path




namespace FourSquareRefinement.Path
open Point

abbrev Turn := Bool × Bool
abbrev Orient := Turn × Turn × Bool
def turn (s : Turn) (x y : ℤ) : ℤ × ℤ :=
  let p := if s.1 then (y,x) else (x,y)
  if s.2 then (-p.1,-p.2) else p

def rotate (p : Point) (s : Orient) :=
  let a := turn s.1 p.x p.y
  let b := turn s.2.1 p.z p.w
  Point.mk a.1 a.2 b.1 b.2 (if s.2.2 then -p.t else p.t)

lemma rotateTwice (p : Point) (s : Orient) : rotate (rotate p s) s=p := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩,m⟩ := s
  cases p; cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp [rotate,turn]

lemma turnInv (s : Turn) (x y : ℤ) :
    (turn s x y).1*(turn s x y).2=x*y ∧
    (turn s x y).1^2+(turn s x y).2^2=x^2+y^2 ∧
    |(turn s x y).1| + |(turn s x y).2| = |x| + |y| := by
  obtain ⟨i,j⟩ := s
  cases i <;> cases j <;> simp [turn,add_comm,mul_comm]

lemma invariants (p : Point) (s : Orient) :
    (rotate p s).Q=p.Q ∧ (rotate p s).x*(rotate p s).y=p.x*p.y ∧
    (rotate p s).N=p.N ∧ weight (rotate p s)=weight p := by
  obtain ⟨ha,hb,hc⟩ := turnInv s.1 p.x p.y
  obtain ⟨hd,he,hf⟩ := turnInv s.2.1 p.z p.w
  simp only [rotate,Q,N,weight]
  rw [mul_assoc (2:ℤ),ha,hd,hb,hc]
  split <;> simp only [neg_sq,true_and,mul_assoc] <;>
    constructor <;> linarith

lemma rotValid {p : Point} (hp : Valid p) (s : Orient) : Valid (rotate p s) := by
  obtain ⟨h,h',h'',_⟩ := invariants p s
  rwa [Valid,h,h',h'']

def Sorted (p : Point) := 0 ≤ p.x ∧ p.x ≤ p.y ∧ |p.w| ≤ p.z ∧ 0 ≤ p.t

lemma sortFirst {x y : ℤ} (h : 0 ≤ x*y) :
    ∃ s : Turn, 0 ≤ (turn s x y).1 ∧ (turn s x y).1 ≤ (turn s x y).2 := by
  rcases mul_nonneg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · rcases le_total x y with h|h
    · exact ⟨(false,false),hx,h⟩
    exact ⟨(true,false),hy,h⟩
  · rcases le_total x y with h|h
    · exact ⟨(true,true),neg_nonneg.mpr hy,neg_le_neg h⟩
    exact ⟨(false,true),neg_nonneg.mpr hx,neg_le_neg h⟩

lemma sortLast (z w : ℤ) :
    ∃ s : Turn, |(turn s z w).2| ≤ (turn s z w).1 := by
  rcases le_total |w| |z| with h|h
  · rcases le_total 0 z with hz|hz
    · exact ⟨(false,false),by simpa [turn,abs_of_nonneg hz] using h⟩
    exact ⟨(false,true),by simpa [turn,abs_of_nonpos hz] using h⟩
  rcases le_total 0 w with hw|hw
  · exact ⟨(true,false),by simpa [turn,abs_of_nonneg hw] using h⟩
  exact ⟨(true,true),by simpa [turn,abs_of_nonpos hw] using h⟩

lemma sortPoint {p : Point} (hp : Valid p) : ∃ s : Orient, Sorted (rotate p s) := by
  obtain ⟨a,hx,hy⟩ := sortFirst hp.2.1
  obtain ⟨b,hz⟩ := sortLast p.z p.w
  rcases le_total 0 p.t with h|h
  · exact ⟨⟨a,b,false⟩,hx,hy,hz,h⟩
  exact ⟨⟨a,b,true⟩,hx,hy,hz,neg_nonneg.mpr h⟩

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

def seed (k : ℤ) (b : Bool) : Point := if b then ⟨0,k,0,0,0⟩ else ⟨0,0,k,0,0⟩

lemma seedInfo {k : ℤ} (hk : 0 < k) (b : Bool) :
    Valid (seed k b) ∧ (seed k b).N=k^2 ∧ weight (seed k b)=k := by
  cases b <;> simp [Valid,seed,weight,Q,N,abs_of_pos hk,sq_pos_of_pos hk]

end FourSquareRefinement.Path


namespace FourSquareRefinement.Path
open Point

def dilate (k : ℤ) (p : Point) : Point :=
  ⟨k*p.x,k*p.y,k*p.z,k*p.w,k*p.t⟩

lemma rotateDilate (p : Point) (k : ℤ) (s : Orient) :
    rotate (dilate k p) s = dilate k (rotate p s) := by
  obtain ⟨⟨i,j⟩,⟨l,m⟩,n⟩ := s
  cases i <;> cases j <;> cases l <;> cases m <;> cases n <;>
    simp [rotate,dilate,turn]

end FourSquareRefinement.Path








namespace FourSquareRefinement.Path
open Point

inductive Kind | a | b | c
  deriving DecidableEq

instance : Fintype Kind := ⟨{.a,.b,.c},by intro i; cases i <;> simp⟩

def shear (p : Point) (j : ℤ) : Kind → Point
  | .a => ⟨p.x,p.y-2*j*p.t+j^2*p.x,p.z,p.w,p.t-j*p.x⟩
  | .b => ⟨p.x,p.y,p.z-2*j*p.t+2*j^2*p.w,p.w,p.t-2*j*p.w⟩
  | .c => ⟨p.x,p.y+2*j*p.w,p.z-j*p.x,p.w,p.t⟩

lemma shearQ (p : Point) (j : ℤ) (i : Kind) : (shear p j i).Q=p.Q := by
  cases i <;> simp only [shear,Q] <;> ring

lemma undo (p : Point) (j : ℤ) (i : Kind) : shear (shear p j i) (-j) i=p := by
  cases p; cases i <;> simp only [shear] <;> congr 1 <;> ring

lemma shearScale (p : Point) (j k : ℤ) (i : Kind) :
    shear (dilate k p) j i=dilate k (shear p j i) := by
  cases i <;> simp only [shear,dilate] <;> congr 1 <;> ring

lemma null {p : Point} (hq : p.Q=0) (hn : p.N≤0) : p=⟨0,0,0,0,0⟩ := by
  obtain ⟨x,y,z,w,t⟩ := p
  simp only [Q,N] at hq hn
  have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have hy : y=0 := by nlinarith [sq_nonneg z,sq_nonneg w]
  have hw : w=0 := by nlinarith
  have ht : t=0 := by rw [hx,hw] at hq; nlinarith
  have hz : z=0 := by nlinarith
  simp [hx,hy,hz,hw,ht]

lemma rounded {x : ℤ} (hx : x≠0) (t : ℤ) : ∃ j : ℤ, 4*(t-j*x)^2 ≤ x^2 := by
  rcases lt_or_gt_of_ne hx with h|h
  · obtain ⟨j,hl,hr⟩ := center (-x) t (by omega)
    exact ⟨-j,by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]⟩
  obtain ⟨j,hl,hr⟩ := center x t h
  exact ⟨j,by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]⟩

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

inductive Letter
  | pose (s : Orient)
  | glide (j : ℤ) (i : Kind)
  deriving DecidableEq

def act (p : Point) : Letter → Point
  | .pose s => rotate p s
  | .glide j i => shear p j i

def energy : Letter → ℤ
  | .pose _ => 0
  | .glide j _ => j^2

def reverse : Letter → Letter
  | .pose s => .pose s
  | .glide j i => .glide (-j) i

lemma undoAct (p : Point) (a : Letter) : act (act p a) (reverse a)=p := by
  cases a with
  | pose s => exact rotateTwice p s
  | glide j i => exact undo p j i

lemma actQ (p : Point) (a : Letter) : (act p a).Q=p.Q := by
  cases a with
  | pose s => exact (invariants p s).1
  | glide j i => exact shearQ p j i

lemma actScale (p : Point) (k : ℤ) (a : Letter) :
    act (dilate k p) a=dilate k (act p a) := by
  cases a with
  | pose s => exact rotateDilate p k s
  | glide j i => exact shearScale p j k i

def travel (p : Point) (l : List Letter) := l.foldl act p

def Walk (R : ℤ) (m : ℕ) (p q : Point) :=
  ∃ l : List Letter, l.length ≤ m ∧ (∀ a ∈ l, energy a ≤ 4*R) ∧ travel p l=q

variable {R S : ℤ} {m r : ℕ} {p q u : Point}

lemma Walk.mono (h : Walk R m p q) (hs : R ≤ S) (hr : m ≤ r) : Walk S r p q := by
  obtain ⟨l,hl,he,hq⟩ := h
  exact ⟨l,hl.trans hr,fun a ha => (he a ha).trans (by omega),hq⟩

lemma Walk.trans (h : Walk R m p q) (g : Walk R r q u) : Walk R (m+r) p u := by
  obtain ⟨l,hl,he,rfl⟩ := h
  obtain ⟨k,hk,hf,rfl⟩ := g
  refine ⟨l++k,by rw [List.length_append]; omega,?_,by simp [travel]⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (he a) (hf a)

lemma pose (p : Point) (s : Orient) (h : 0 ≤ R) : Walk R 1 p (rotate p s) :=
  ⟨[.pose s],le_rfl,by simpa [energy] using (show 0 ≤ 4*R by omega),rfl⟩

lemma glide (p : Point) (j : ℤ) (i : Kind) (h : j^2 ≤ 4*R) :
    Walk R 1 p (shear p j i) :=
  ⟨[.glide j i],le_rfl,by simpa [energy],rfl⟩

lemma stay (p : Point) : Walk R m p p :=
  ⟨[],Nat.zero_le _,by simp,rfl⟩

lemma walkUndo (p : Point) (l : List Letter) :
    travel (travel p l) (l.reverse.map reverse)=p := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    simp only [travel,List.foldl_cons,List.reverse_cons,List.map_append,List.foldl_append,
      List.map_singleton,List.foldl_nil]
    exact (congrArg (fun v => act v (reverse a)) (ih (act p a))).trans (undoAct p a)

lemma Walk.symm (h : Walk R m p q) : Walk R m q p := by
  obtain ⟨l,hl,he,rfl⟩ := h
  refine ⟨l.reverse.map reverse,by simpa,?_,walkUndo p l⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have := he b (by simpa using hb)
  cases b <;> simpa [energy,reverse]

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point
variable {R : ℤ} {m : ℕ} {p q : Point}

lemma travelScale (p : Point) (k : ℤ) (l : List Letter) :
    travel (dilate k p) l=dilate k (travel p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    change travel (act (dilate k p) a) l=dilate k (travel (act p a) l)
    rw [actScale,ih]

lemma travelQ (p : Point) (l : List Letter) : (travel p l).Q=p.Q := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact (ih (act p a)).trans (actQ p a)

lemma Walk.multiple (h : Walk R m p q) {k : ℤ} (hp : ∃ v, p=dilate k v) :
    ∃ u, q=dilate k u := by
  obtain ⟨v,rfl⟩ := hp
  obtain ⟨l,_,_,rfl⟩ := h
  exact ⟨_,travelScale v k l⟩

lemma Walk.eqQ (h : Walk R m p q) : q.Q=p.Q := by
  obtain ⟨l,_,_,rfl⟩ := h
  exact travelQ p l

lemma Walk.valid (h : Walk R m p q) (hp : Valid p) (hq : 0 ≤ q.x*q.y) : Valid q := by
  have hq' := h.eqQ.trans hp.1
  refine ⟨hq',hq,?_⟩
  by_contra! hf
  have ht : ∃ v, q=dilate 0 v := ⟨q,by rw [null hq' hf]; simp [dilate]⟩
  obtain ⟨u,hu⟩ := h.symm.multiple ht
  have := hp.2.2
  rw [hu] at this
  simp [N,dilate] at this

lemma param {x j t : ℤ} (hx : x≠0) (ht : t^2 ≤ R) (hu : (t-j*x)^2 ≤ R) :
    j^2 ≤ 4*R := by
  have h : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hx; omega
  nlinarith only [ht,hu,sq_nonneg (2*t-j*x),mul_le_mul_of_nonneg_left h (sq_nonneg j)]

lemma tBound (hp : p.Q=0) : p.t^2 ≤ p.N := by
  unfold Q at hp
  unfold N
  nlinarith only [hp,sq_nonneg (p.x-p.y),sq_nonneg (p.z-p.w),sq_nonneg p.x,sq_nonneg p.y]

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point
variable {l m Z W T : ℤ}

lemma ceilingPair (hw : 0 < W) (hm : W ≤ m) :
    ∃ j : ℤ, 0 < j ∧ m ≤ 2*j*W ∧ 2*j*W ≤ 2*m := by
  rcases le_or_gt m (2*W) with h|h
  · exact ⟨1,by decide,by linarith,by linarith⟩
  let j := m/(2*W)+1
  have h₀ := Int.emod_nonneg m (by omega : 2*W≠0)
  have h₁ := Int.emod_lt_of_pos m (by omega : 0<2*W)
  have h₂ := Int.emod_add_mul_ediv m (2*W)
  exact ⟨j,by unfold j; have := Int.ediv_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ 2*W); omega,
    by unfold j; linarith,by unfold j; linarith⟩

lemma repairSorted (hl : 0<l) (hm : l ≤ m) (hw : 0 < W) (hz : W ≤ Z)
    (he : 2*Z*W=T^2+l*m) (ht : 4*T^2 ≤ m^2) :
    ∃ q, Walk (Point.mk l (-m) Z W T).N 1 ⟨l,-m,Z,W,T⟩ q ∧
      0 ≤ q.x*q.y ∧ q.N ≤ (Point.mk l (-m) Z W T).N := by
  have hmw : W ≤ m := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hz hw.le,mul_le_mul_of_nonneg_right hm (hl.le.trans hm)]
  obtain ⟨j,hj,h₁,h₂⟩ := ceilingPair hw hmw
  have hj' : j ≤ m := by nlinarith
  have hu : j*l ≤ 2*Z := by
    apply le_of_mul_le_mul_left _ hw
    nlinarith only [he,sq_nonneg T,mul_le_mul_of_nonneg_left h₂ hl.le]
  have hsmall : (Z-j*l)^2 ≤ Z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu (mul_pos hj hl).le]
  have hsm : (-m+2*j*W)^2 ≤ m^2 := by nlinarith
  refine ⟨_,glide _ j .c ?_,?_,?_⟩
  · simp only [N,neg_sq]
    nlinarith [sq_nonneg Z,sq_nonneg W,sq_nonneg l]
  · exact mul_nonneg hl.le (by simp only [shear]; linarith)
  · simp only [shear,N,neg_sq]
    linarith

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

lemma repairOrient {p : Point} (hx : 0 < p.x) (hy : p.y < 0) (ht : 4*p.t^2 ≤ p.x^2) :
    ∃ s : Orient, let u := rotate p s
      0 < u.x ∧ u.x ≤ -u.y ∧ |u.w| ≤ u.z ∧ 4*u.t^2 ≤ (-u.y)^2 := by
  obtain ⟨b,hb⟩ := sortLast p.z p.w
  rcases le_total p.x (-p.y) with h|h
  · refine ⟨⟨(false,false),b,false⟩,hx,h,hb,?_⟩
    change 4*p.t^2 ≤ (-p.y)^2
    nlinarith
  refine ⟨⟨(true,true),b,false⟩,neg_pos.mpr hy,?_,hb,?_⟩ <;> simp [rotate,turn] <;> omega

lemma repair {p : Point} (hq : p.Q=0) (hx : 0 < p.x) (ht : 4*p.t^2 ≤ p.x^2) :
    ∃ q, Walk p.N 2 p q ∧ 0 ≤ q.x*q.y ∧ q.N ≤ p.N := by
  rcases le_or_gt 0 p.y with hy|hy
  · exact ⟨p,stay p,mul_nonneg hx.le hy,le_rfl⟩
  obtain ⟨s,hs⟩ := repairOrient hx hy ht
  have hn : 0 ≤ p.N := by unfold N; positivity
  let u := rotate p s
  have hu : u.Q=0 := (invariants p s).1.trans hq
  have hp : u.N=p.N := (invariants p s).2.2.1
  obtain ⟨hl,hm,hz,ht'⟩ := hs
  change 0 < u.x at hl
  change u.x ≤ -u.y at hm
  change |u.w| ≤ u.z at hz
  have hW : 0 < u.w := by
    unfold Q at hu
    by_contra! hf
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ((abs_nonneg _).trans hz) hf,
      mul_neg_of_pos_of_neg hl (show u.y<0 by omega)]
  have he : 2*u.z*u.w=u.t^2+u.x*(-u.y) := by unfold Q at hu; linarith
  have hs' := repairSorted hl hm hW ((le_abs_self _).trans hz) he ht'
  rw [neg_neg,show Point.mk u.x u.y u.z u.w u.t=u from rfl,hp] at hs'
  obtain ⟨q,hw,h₁,h₂⟩ := hs'
  exact ⟨q,(pose p s hn).trans hw,h₁,h₂⟩

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

variable {x y z w t : ℤ}

lemma planeBound (hq : x*y+2*z*w=t^2) (hx : 0<x) (ht : 4*t^2 ≤ x^2)
    (hd : 4*(x*z-2*w*y)^2 ≤ (x^2+4*w^2)^2) :
    16*(y^2+z^2) ≤ 5*x^2+16*w^2 := by
  let P := x^2+4*w^2
  have h₁ : (4*t^2)*(4*t^2) ≤ x^2*P :=
    mul_le_mul ht (by unfold P; nlinarith) (by positivity) (sq_nonneg _)
  have he : P*(y^2+z^2)=t^2*t^2+(x*z-2*w*y)^2 := by
    rw [← hq]
    unfold P
    ring
  apply le_of_mul_le_mul_left _ (show 0 < P by unfold P; positivity)
  unfold P at *
  linear_combination 16*he+h₁+4*hd

lemma project (hq : x*y+2*z*w=t^2) (hx : 0<x) (ht : 4*t^2 ≤ x^2) :
    ∃ h : ℤ, 16*((y+2*h*w)^2+(z-h*x)^2) ≤ 5*x^2+16*w^2 := by
  obtain ⟨h,hh⟩ := rounded (show x^2+4*w^2≠0 by positivity) (x*z-2*w*y)
  refine ⟨h,planeBound (by linear_combination hq) hx ht ?_⟩
  linear_combination hh

lemma projected (hq : x*y+2*z*w=t^2) (hx : 0<x) (hy : x ≤ y) (hw : |w| ≤ y)
    (hz : |w| ≤ z) :
    ∃ j h : ℤ, let p := Point.mk x y z w t
      let q := shear (shear p j .a) h .c
      4*q.t^2 ≤ x^2 ∧ 6*q.N ≤ 5*p.N := by
  obtain ⟨j,hj⟩ := rounded hx.ne' t
  obtain ⟨h,hh⟩ := project (y:=y-2*j*t+j^2*x) (z:=z) (w:=w)
    (by linear_combination hq) hx hj
  have h₁ : x^2 ≤ y^2 := by gcongr
  have h₂ : w^2 ≤ y^2 := by rw [← sq_abs]; gcongr
  have h₃ : w^2 ≤ z^2 := by rw [← sq_abs]; gcongr
  refine ⟨j,h,hj,?_⟩
  simp only [shear,N]
  linarith only [hh,h₁,h₂,h₃,sq_nonneg y]

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

def Drop (p : Point) :=
  ∃ q, Walk p.N 4 p q ∧ 0 ≤ q.x*q.y ∧ 6*q.N ≤ 5*p.N

lemma squares (p : Point) :
    p.x^2 ≤ p.N ∧ p.y^2 ≤ p.N ∧ p.z^2 ≤ p.N ∧ p.w^2 ≤ p.N ∧ 0 ≤ p.N := by
  simp only [N]
  have := sq_nonneg p.x
  have := sq_nonneg p.y
  have := sq_nonneg p.z
  have := sq_nonneg p.w
  exact ⟨by linarith,by linarith,by linarith,by linarith,by positivity⟩

lemma dropLarge {p : Point} (hq : p.Q=0) (hx : 0 < p.x) (hy : p.x ≤ p.y)
    (hw : |p.w| ≤ p.y) (hz : |p.w| ≤ p.z) : Drop p := by
  obtain ⟨j,h,ht,hn⟩ := projected (z:=p.z) (w:=p.w) (t:=p.t) (sub_eq_zero.mp hq) hx hy hw hz
  let q := shear (shear p j .a) h .c
  change 4*q.t^2 ≤ p.x^2 at ht
  change 6*q.N ≤ 5*p.N at hn
  have hN : q.N ≤ p.N := by have := (squares p).2.2.2.2; omega
  have h₁ := (squares p).1
  have hj : j^2 ≤ 4*p.N :=
    param hx.ne' (tBound hq) (show (p.t-j*p.x)^2 ≤ p.N by
      change 4*(p.t-j*p.x)^2 ≤ p.x^2 at ht; nlinarith)
  have hh : h^2 ≤ 4*p.N := param (j:=h) hx.ne' (squares p).2.2.1 ((squares q).2.2.1.trans hN)
  have hq' : q.Q=0 := by unfold q; rw [shearQ,shearQ,hq]
  obtain ⟨u,hu,hs,hl⟩ := repair hq' hx ht
  have hw₁ : Walk p.N 2 p q := (glide p j .a hj).trans (glide _ h .c hh)
  exact ⟨u,hw₁.trans (hu.mono hN le_rfl),hs,by omega⟩

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

lemma roundB {p : Point} (hq : p.Q=0) (hw : p.w≠0) (hp : 0 ≤ p.x*p.y)
    (hsmall : p.x*p.y ≤ p.w^2) :
    ∃ j : ℤ, j^2 ≤ 4*p.N ∧ 4*(shear p j .b).z^2 ≤ p.w^2 := by
  obtain ⟨j,hj⟩ := rounded (show 2*p.w≠0 by omega) p.t
  have ht : (p.t-j*(2*p.w))^2 ≤ p.w^2 := by linarith
  refine ⟨j,param (by omega : 2*p.w≠0) (tBound hq) (ht.trans (squares p).2.2.2.1),?_⟩
  have he : 2*(shear p j .b).z*p.w=(p.t-j*(2*p.w))^2-p.x*p.y := by
    simp only [shear]
    unfold Q at hq
    linear_combination hq
  have h₁ : -p.w^2 ≤ 2*(shear p j .b).z*p.w := by rw [he]; nlinarith
  have h₂ : 2*(shear p j .b).z*p.w ≤ p.w^2 := by rw [he]; linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hw)
  linear_combination mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)

lemma dropSmall {p : Point} (hq : p.Q=0) (hx : 0 ≤ p.x) (hy : p.x ≤ p.y)
    (hw : p.y ≤ |p.w|) (hz : |p.w| ≤ p.z) (hne : p.w≠0) : Drop p := by
  have h₁ : p.x^2 ≤ p.y^2 := by gcongr
  have h₂ : p.y^2 ≤ p.w^2 := by rw [← sq_abs p.w]; gcongr; omega
  have h₃ : p.w^2 ≤ p.z^2 := by rw [← sq_abs p.w]; gcongr
  have hxy := mul_nonneg hx (hx.trans hy)
  obtain ⟨j,hj,h⟩ := roundB hq hne hxy (by nlinarith)
  exact ⟨_,(glide p j .b hj).mono le_rfl (by decide),hxy,by
    simp only [shear,N] at h ⊢
    linarith only [h,h₁,h₂,h₃,sq_nonneg p.w]⟩

lemma dropZeroX {y z w t : ℤ} (hq : (Point.mk 0 y z w t).Q=0)
    (hw : |w| ≤ y) (hz : |w| ≤ z) (hne : w≠0) : Drop ⟨0,y,z,w,t⟩ := by
  let p := Point.mk 0 y z w t
  obtain ⟨j,hj,h⟩ := roundB hq hne (by simp) (by simp [sq_nonneg])
  have h₁ : w^2 ≤ y^2 := by rw [← sq_abs]; gcongr
  have h₂ : w^2 ≤ z^2 := by rw [← sq_abs]; gcongr
  obtain ⟨k,hk⟩ := rounded (by omega : 2*w≠0) y
  have h₃ : (y-k*(2*w))^2 ≤ w^2 := by linarith
  have hu : (-k)^2 ≤ 4*p.N := by
    rw [neg_sq]
    exact param (by omega : 2*w≠0) (squares p).2.1 (h₃.trans (squares p).2.2.2.1)
  refine ⟨_,((glide p j .b hj).trans (glide _ (-k) .c hu)).mono le_rfl (by decide),?_,?_⟩
  · simp [p,shear]
  simp only [p,shear,N,mul_zero,sub_zero] at h ⊢
  linarith only [h,h₁,h₂,h₃,sq_nonneg w]

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

lemma dropBoth {y z t : ℤ} (hy : 0 < y) (hz : 0 < z) : Drop ⟨0,y,z,0,t⟩ := by
  let p := Point.mk 0 y z 0 t
  rcases le_or_gt (y^2) (2*z^2) with h|h
  · obtain ⟨j,hj⟩ := rounded hy.ne' z
    have hj' : j^2 ≤ 4*p.N :=
      param hy.ne' (squares p).2.2.1 (show (z-j*y)^2 ≤ p.N by simp only [p,N]; nlinarith)
    have h₁ := pose p ((true,false),(false,false),false) (squares p).2.2.2.2
    refine ⟨_,(h₁.trans (glide _ j .c hj')).mono le_rfl (by decide),?_,?_⟩
    · simp [p,rotate,turn,shear]
    simp only [p,rotate,turn,shear,N]
    norm_num
    linarith
  obtain ⟨j,hj⟩ := rounded (by omega : 2*z≠0) y
  have hj' : (-j)^2 ≤ 4*p.N := by
    rw [neg_sq]
    exact param (by omega : 2*z≠0) (squares p).2.1
      (show (y-j*(2*z))^2 ≤ p.N by simp only [p,N]; nlinarith)
  have h₁ := pose p ((false,false),(true,false),false) (squares p).2.2.2.2
  refine ⟨_,(h₁.trans (glide _ (-j) .c hj')).mono le_rfl (by decide),?_,?_⟩
  · simp [p,rotate,turn,shear]
  simp [p,rotate,turn,shear,N]
  linarith [sq_nonneg z]

lemma dropSorted {p : Point} (hp : Valid p) (ho : Sorted p) :
    (∃ k : ℤ, ∃ b : Bool, 0 < k ∧ p=seed k b) ∨ Drop p := by
  rcases p with ⟨x,y,z,w,t⟩
  obtain ⟨hx,hy,hz,ht⟩ := ho
  change 0 ≤ x at hx
  change x ≤ y at hy
  change |w| ≤ z at hz
  obtain ⟨hq,_,hn⟩ := hp
  by_cases hw : w≠0
  · rcases le_total y |w| with h|h
    · exact .inr (dropSmall hq hx hy h hz hw)
    rcases eq_or_lt_of_le hx with he|he
    · subst x; exact .inr (dropZeroX hq h hz hw)
    exact .inr (dropLarge hq he hy h hz)
  simp only [ne_eq,not_not] at hw
  subst w
  rcases eq_or_lt_of_le hx with he|he
  · subst x
    simp only [Q,N,abs_zero] at hq hn hz
    have ht : t=0 := by nlinarith
    subst t
    rcases eq_or_lt_of_le hy with h|h
    · subst y
      exact .inl ⟨z,false,by nlinarith,rfl⟩
    rcases eq_or_lt_of_le hz with h'|h'
    · subst z
      exact .inl ⟨y,true,h,rfl⟩
    exact .inr (dropBoth h h')
  exact .inr (dropLarge hq he hy (by simpa using hx.trans hy) hz)

end FourSquareRefinement.Path
namespace FourSquareRefinement.Path
open Point

inductive Grow (k : ℤ) : ℕ → Point → Prop
  | start (b : Bool) (s : Orient) : Grow k 0 (rotate (seed k b) s)
  | next {p q : Point} {j : ℕ} (h : Grow k j p) (hw : Walk q.N 5 p q)
      (hs : 0 ≤ q.x*q.y) (hn : 6*p.N ≤ 5*q.N) : Grow k (j+1) q

theorem grow {p : Point} (hp : Valid p) : ∃ k j, 0 < k ∧ Grow k j p := by
  obtain ⟨s,hs⟩ := sortPoint hp
  rcases dropSorted (rotValid hp s) hs with ⟨k,b,hk,he⟩|⟨q,hq,hm,hn⟩
  · exact ⟨k,0,hk,by simpa only [← he,rotateTwice] using Grow.start (k:=k) b s⟩
  rw [(invariants p s).2.2.1] at hq hn
  have ht : Walk p.N 5 p q := (pose p s hp.2.2.le).trans hq
  obtain ⟨k,j,hk,h⟩ := grow (ht.valid hp hm)
  exact ⟨k,j+1,hk,h.next ht.symm hp.2.1 hn⟩
termination_by p.N.toNat
decreasing_by
  rw [(invariants p s).2.2.1] at hn
  have := hp.2.2
  omega

lemma Grow.valid {p : Point} {j : ℕ} {k : ℤ} (h : Grow k j p) (hk : 0<k) :
    Valid p ∧ 6^j*k^2 ≤ 5^j*p.N ∧ ∃ q, p=dilate k q := by
  induction h with
  | start b s =>
    obtain ⟨hv,hn,_⟩ := seedInfo hk b
    exact ⟨rotValid hv s,by rw [(invariants _ _).2.2.1,hn]; simp,
      ⟨rotate (seed 1 b) s,by rw [← rotateDilate]; cases b <;> simp [seed,dilate]⟩⟩
  | @next p q j h hw hs hn ih =>
    obtain ⟨hp,hi,hk'⟩ := ih
    refine ⟨hw.valid hp hs,?_,hw.multiple hk'⟩
    rw [pow_succ,pow_succ]
    linear_combination 6*hi+(5:ℤ)^j*hn

lemma unitFactor {n : ℕ} {k : ℤ} {p : Point} (hk : 0 < k) (hs : Squarefree n)
    (hn : p.N=n) (hm : ∃ q, p=dilate k q) : k=1 := by
  obtain ⟨q,rfl⟩ := hm
  have hd : k.natAbs*k.natAbs ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← sq,Int.natAbs_sq,← hn]
    exact ⟨q.N,by simp only [dilate,N]; ring⟩
  have := Nat.isUnit_iff.mp (hs _ hd)
  omega

theorem fastIff {n : ℕ} (hs : Squarefree n) :
    Good n ↔ ∃ (j : ℕ) (p : Point), Grow 1 j p ∧ p.N=n ∧ 6^j ≤ 5^j*n := by
  constructor
  · intro hg
    obtain ⟨p,hq,hxy,hn⟩ := Spin.pointOfGood hg
    have := hs.ne_zero
    obtain ⟨k,j,hk,h⟩ := grow (p:=p) ⟨hq,hxy,by omega⟩
    obtain ⟨_,hd,hm⟩ := h.valid hk
    have := unitFactor hk hs hn hm
    subst k
    refine ⟨j,p,h,hn,?_⟩
    rw [hn,one_pow,mul_one] at hd
    exact_mod_cast hd
  rintro ⟨j,p,h,hn,_⟩
  have hv := (h.valid (by decide)).1
  exact Spin.ofPoint hv.1 hv.2.1 hn

end FourSquareRefinement.Path
namespace FourSquareRefinement.Blade

structure Six where
  u : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  j : ℤ
  v : ℤ

def rel (s : Six) := s.u*s.v-s.p*s.j+s.q*s.r

def wedge (f g : Spin) : Six :=
  ⟨f.a*g.b-f.b*g.a, f.a*g.c-f.c*g.a, f.a*g.d-f.d*g.a,
   f.b*g.c-f.c*g.b, f.b*g.d-f.d*g.b, f.c*g.d-f.d*g.c⟩

lemma pivot {s : Six} (h : rel s=0) :
    ∃ m i j k a b c : ℤ, s.u=m*i ∧ s.p=m*j ∧ s.q=m*k ∧
      a*i+b*j+c*k=1 ∧ i*s.v-j*s.j+k*s.r=0 := by
  obtain ⟨m,i,j,k,a,b,c,hi,hj,hk,hh⟩ := Spin.splitTriple s.u s.p s.q
  by_cases hm : m=0
  · obtain ⟨g,x,y,u,v,hx,hy,he⟩ := Spin.splitPair s.j s.v
    exact ⟨0,x,y,0,u,v,0,by simp [hi,hm],by simp [hj,hm],by simp [hk,hm],
      by simpa using he,by rw [hx,hy]; ring⟩
  refine ⟨m,i,j,k,a,b,c,hi,hj,hk,hh,?_⟩
  apply mul_left_cancel₀ hm
  unfold rel at h
  rw [hi,hj,hk] at h
  linear_combination h

lemma pair {s : Six} (h : rel s=0) : ∃ f g, wedge f g=s := by
  obtain ⟨m,i,j,k,a,b,c,hi,hj,hk,hh,ht⟩ := pivot h
  refine ⟨⟨0,i,j,k⟩,⟨-m,-b*s.r-c*s.j,a*s.r-c*s.v,a*s.j+b*s.v⟩,?_⟩
  suffices he : wedge ⟨0,i,j,k⟩ ⟨-m,-b*s.r-c*s.j,a*s.r-c*s.v,a*s.j+b*s.v⟩ =
      ⟨s.u,s.p,s.q,s.r,s.j,s.v⟩ from he
  simp only [wedge,Six.mk.injEq]
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  · linear_combination s.r*hh-c*ht
  · linear_combination s.j*hh+b*ht
  · linear_combination s.v*hh-a*ht

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def wt (f : Spin) := f.a^2+6*f.b^2+f.c^2+6*f.d^2
def dot (f g : Spin) := f.a*g.a+6*f.b*g.b+f.c*g.c+6*f.d*g.d
def area (s : Six) := 6*s.u^2+s.p^2+6*s.q^2+6*s.r^2+36*s.j^2+6*s.v^2

lemma gram (f g : Spin) : wt f * wt g - dot f g ^ 2 = area (wedge f g) := by
  simp only [wt,dot,area,wedge]
  ring

lemma gramPos {s : Six} (hs : 0 < area s) {f g : Spin} (h : wedge f g=s) :
    0 < wt f := by
  have hh := gram f g
  rw [h] at hh
  exact pos_of_mul_pos_left (show 0 < wt f * wt g by nlinarith) (by unfold wt; positivity)

lemma twist (f g : Spin) (k : ℤ) : wedge (f.addMul g k (-1)) f=wedge f g := by
  simp only [wedge,Spin.addMul]
  congr 1 <;> ring

lemma normTwist (f g : Spin) (k : ℤ) :
    wt f * wt (f.addMul g k (-1)) =
      (dot f g-wt f*k)^2+wt f * wt g-dot f g^2 := by
  simp only [wt,dot,Spin.addMul]
  ring

lemma reduce {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f g, wedge f g=s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s := by
  classical
  have hex : ∃ n : ℕ, ∃ f g, wedge f g=s ∧ wt f=n := by
    obtain ⟨f,g,h⟩ := pair hr
    exact ⟨_,f,g,h,(Int.toNat_of_nonneg (gramPos hs h).le).symm⟩
  obtain ⟨f,g,h,he⟩ := Nat.find_spec hex
  have hp := gramPos hs h
  obtain ⟨k,hl,hu⟩ := center (wt f) (dot f g) hp
  let v := f.addMul g k (-1)
  have hv : wedge v f=s := (twist f g k).trans h
  have hv' : wt v=(wt v).toNat := (Int.toNat_of_nonneg (gramPos hs hv).le).symm
  have hmin : wt f ≤ wt v := by
    rw [he,hv']
    exact_mod_cast Nat.find_min' hex ⟨v,f,hv,hv'⟩
  refine ⟨f,g,h,hp,?_⟩
  have hm := mul_le_mul_of_nonneg_left hmin hp.le
  unfold v at hm
  rw [normTwist] at hm
  rw [← h,← gram]
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def Inc (f : Spin) (s : Six) :=
  s.u*f.c=s.p*f.b-s.r*f.a ∧ s.u*f.d=s.q*f.b-s.j*f.a ∧
  s.v*f.a=s.q*f.c-s.p*f.d ∧ s.v*f.b=s.j*f.c-s.r*f.d

lemma inc (f g : Spin) : Inc f (wedge f g) := by
  simp only [Inc,wedge]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma necessary {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f, Inc f s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s := by
  obtain ⟨f,g,rfl,hf,hb⟩ := reduce hs hr
  exact ⟨f,inc f g,hf,hb⟩

lemma sufficient {f : Spin} {s : Six} (h : Inc f s) (hf : 0 < wt f) : rel s=0 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have ha : rel s*f.a=0 := by unfold rel; linear_combination s.u*h3+s.q*h1-s.p*h2
  have hb : rel s*f.b=0 := by unfold rel; linear_combination s.u*h4+s.j*h1-s.r*h2
  have hc : rel s*f.c=0 := by unfold rel; linear_combination s.v*h1+s.p*h4-s.r*h3
  have hd : rel s*f.d=0 := by unfold rel; linear_combination s.v*h2+s.q*h4-s.j*h3
  by_contra hn
  have ha' := (mul_eq_zero.mp ha).resolve_left hn
  have hb' := (mul_eq_zero.mp hb).resolve_left hn
  have hc' := (mul_eq_zero.mp hc).resolve_left hn
  have hd' := (mul_eq_zero.mp hd).resolve_left hn
  simp [wt,ha',hb',hc',hd'] at hf

structure Grid where
  A : ℤ
  E : ℤ
  U : ℤ
  V : ℤ

def coords (δ r s : ℤ) (p : Grid) : Six :=
  ⟨p.U,δ*(p.E-s),r-p.A,-p.A-r,-p.E-s,-p.V⟩

lemma coordsRel (δ r s : ℤ) (p : Grid) :
    rel (coords δ r s p)=p.A^2+δ*p.E^2-p.U*p.V-(r^2+δ*s^2) := by
  simp only [rel,coords]
  ring

lemma coordsArea {δ : ℤ} (h : δ^2=36) (r s : ℤ) (p : Grid) :
    area (coords δ r s p)=6*(p.U^2+p.V^2+2*p.A^2+2*r^2+12*p.E^2+12*s^2) := by
  simp only [area,coords]
  linear_combination (p.E-s)^2*h

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
open FourSquareRefinement.Frame

def plus (p : Frame) : Grid := ⟨p.a,p.d,p.s-p.t,2*(p.s+p.t)⟩
def minus (p : Frame) : Grid := ⟨p.d-p.t,p.s,p.a-p.d-p.t,p.a+p.d+p.t⟩

variable {n : ℕ} {r s : ℤ} {p : Frame}

lemma plusRel (hn : (n:ℤ)=r^2+6*s^2) :
    rel (coords 6 (2*r) (2*s) (plus p))=0 ↔ p.posF=4*(n:ℤ) := by
  rw [coordsRel]
  simp only [plus,posF,hn]
  constructor <;> intro h <;> linarith

lemma minusRel (hn : (n:ℤ)=6*s^2-r^2) :
    rel (coords (-6) (2*r) (2*s) (minus p))=0 ↔ p.F=4*(n:ℤ) := by
  rw [coordsRel]
  simp only [minus,F,hn]
  constructor <;> intro h <;> linarith

lemma readyCost {b : Bool} (hr : Ready n p b) : p.a^2+4*p.s^2+4*p.d^2 ≤ 8*(n:ℤ) := by
  obtain ⟨a,t,z,w,l,_,_,_,_,h,_⟩ := hr
  unfold C at h
  nlinarith

lemma plusArea (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2)
    (hp : p.posF=4*(n:ℤ)) (hr : Ready n p true) :
    0 < area (coords 6 (2*r) (2*s) (plus p)) ∧
      area (coords 6 (2*r) (2*s) (plus p)) ≤ 336*(n:ℤ) := by
  have hcost := readyCost hr
  rw [coordsArea (by decide)]
  simp only [plus]
  unfold posF at hp
  constructor
  · have : (0:ℤ)<n := by omega
    nlinarith only [hn,this,sq_nonneg (p.s-p.t),sq_nonneg (p.s+p.t),sq_nonneg p.a,
      sq_nonneg p.d]
  nlinarith only [hcost,hp,hn,sq_nonneg (p.s-p.t),sq_nonneg p.a,sq_nonneg p.d]

lemma minusArea (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2)
    (hb : r^2 ≤ 4*s^2) (hp : p.F=4*(n:ℤ)) (hr : Ready n p false) :
    0 < area (coords (-6) (2*r) (2*s) (minus p)) ∧
      area (coords (-6) (2*r) (2*s) (minus p)) ≤ 576*(n:ℤ) := by
  have hcost := readyCost hr
  rw [coordsArea (by decide)]
  simp only [minus]
  unfold F at hp
  constructor
  · have : (0:ℤ)<n := by omega
    nlinarith only [hn,this,sq_nonneg (p.a-p.d-p.t),sq_nonneg (p.a+p.d+p.t),
      sq_nonneg (p.d-p.t),sq_nonneg p.s,sq_nonneg r]
  nlinarith only [hcost,hp,hn,hb,sq_nonneg p.a,sq_nonneg p.s,sq_nonneg p.d]

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
open FourSquareRefinement.Frame
variable {n : ℕ} {r s : ℤ}

def signs (b : Bool) : ℤ := if b then 6 else -6
def grid (b : Bool) (p : Frame) : Grid := if b then plus p else minus p
def test (b : Bool) (r s : ℤ) (f : Spin) (p : Frame) :=
  Inc f (coords (signs b) (2*r) (2*s) (grid b p))
def cap (b : Bool) : ℤ := if b then 448 else 768
def FromLine (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ f : Spin, 0 < wt f ∧ wt f^2 ≤ cap b*n ∧
    ∃ p, test b r s f p ∧ Ready n p b

theorem plusIff (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ FromLine n true r s := by
  constructor
  · intro hg
    obtain ⟨p,hp,hr⟩ := (readyOfGood hg).1
    obtain ⟨hs,ha⟩ := plusArea hpos hn hp hr
    obtain ⟨f,hf,hb,hw⟩ := necessary hs ((plusRel hn).mpr hp)
    exact ⟨f,hb,by simp only [cap,if_true]; linarith,p,hf,hr⟩
  rintro ⟨f,hp,_,p,hf,hr⟩
  exact ofReadyPlus ((plusRel hn).mp (sufficient hf hp)) hr

theorem minusIff (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ FromLine n false r s := by
  constructor
  · intro hg
    obtain ⟨p,hp,hr⟩ := (readyOfGood hg).2
    obtain ⟨hs,ha⟩ := minusArea hpos hn hb hp hr
    obtain ⟨f,hf,hb,hw⟩ := necessary hs ((minusRel hn).mpr hp)
    exact ⟨f,hb,by simp [cap]; linarith,p,hf,hr⟩
  rintro ⟨f,hp,_,p,hf,hr⟩
  exact ofReadyMinus ((minusRel hn).mp (sufficient hf hp)) hr

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def axis (δ : ℤ) (f : Spin) : Grid :=
  ⟨f.a*f.c-δ*f.b*f.d,f.a*f.d+f.b*f.c,f.a^2+δ*f.b^2,f.c^2+δ*f.d^2⟩

lemma axisInc (δ : ℤ) (f : Spin) : Inc f (coords δ 0 0 (axis δ f)) := by
  simp only [Inc,coords,axis]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma axisNZ {f : Spin} (hf : 0<wt f) (b : Bool) :
    (axis (signs b) f).U≠0 ∨ (axis (signs b) f).V≠0 := by
  have h (x y : ℤ) (he : x^2+signs b*y^2=0) : x=0 ∧ y=0 := by
    by_cases hy : y=0
    · exact ⟨by rw [hy] at he; nlinarith,hy⟩
    cases b
    · exact (Pell.nonsquare (d:=6) (a:=x) (by decide +kernel) hy (by
        norm_num [signs] at he; linarith)).elim
    · norm_num [signs] at he
      nlinarith [sq_pos_of_ne_zero hy]
  by_contra! hn
  obtain ⟨ha,hb⟩ := h f.a f.b hn.1
  obtain ⟨hc,hd⟩ := h f.c f.d hn.2
  simp [wt,ha,hb,hc,hd] at hf

def times (q : Grid) (k : ℤ) : Grid := ⟨k*q.A,k*q.E,k*q.U,k*q.V⟩

lemma propU {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).U=times (axis δ f) q.U := by
  simp only [Inc,coords,sub_zero,zero_sub] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [times,axis,Grid.mk.injEq]
  refine ⟨?_,?_,mul_comm _ _,?_⟩
  · linear_combination -f.a*h1+δ*f.b*h2
  · linear_combination -f.b*h1-f.a*h2
  · linear_combination -f.a*h3-δ*f.b*h4-f.c*h1-δ*f.d*h2

lemma propV {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).V=times (axis δ f) q.V := by
  have hu := congrArg Grid.V (propU h)
  simp only [Inc,coords,sub_zero,zero_sub] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [times,axis,Grid.mk.injEq] at hu ⊢
  refine ⟨?_,?_,by linarith,mul_comm _ _⟩
  · linear_combination f.c*h3-δ*f.d*h4
  · linear_combination f.d*h3+f.c*h4

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def frame (p : Spin) : Frame := ⟨2*p.a,p.b+p.c,p.b-p.c,2*p.d⟩
def row (b : Bool) (p : Spin) := grid b (frame p)
def mul (p : Spin) (k : ℤ) : Spin := ⟨k*p.a,k*p.b,k*p.c,k*p.d⟩

def raw (b : Bool) (q : Grid) : Spin :=
  if b then
    ⟨4*q.A,2*q.U+q.V+4*q.E,2*q.U+q.V-4*q.E,q.V-2*q.U⟩
  else
    ⟨2*(q.U+q.V),4*q.E+q.V-q.U+2*q.A,4*q.E-q.V+q.U-2*q.A,q.V-q.U-2*q.A⟩

lemma rowRaw (b : Bool) (q : Grid) : row b (raw b q)=times q 8 := by
  cases b <;> simp [row,grid,frame,plus,minus,raw,times] <;> ring_nf <;> simp

lemma rawRow (b : Bool) (p : Spin) : raw b (row b p)=mul p 8 := by
  cases b <;> simp [row,grid,frame,plus,minus,raw,mul] <;> ring_nf <;> simp

lemma mulTimes (b : Bool) (q : Grid) (k : ℤ) : raw b (times q k)=mul (raw b q) k := by
  cases b <;> simp [raw,times,mul] <;> ring_nf <;> simp

def On (b : Bool) (r s : ℤ) (f p : Spin) :=
  Inc f (coords (signs b) (2*r) (2*s) (row b p))

lemma onRaw {b : Bool} {f : Spin} {q : Grid} (h : Inc f (coords (signs b) 0 0 q)) :
    On b 0 0 f (raw b q) := by
  rw [On,rowRaw]
  simp only [Inc,coords,times] at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma scaleEq {b : Bool} {f p : Spin} {k : ℤ} (hk : k≠0) :
    On b 0 0 f (mul p k) ↔ On b 0 0 f p := by
  have h : row b (mul p k)=times (row b p) k := by
    cases b <;> simp [row,grid,frame,plus,minus,mul,times] <;> ring_nf <;> simp
  unfold On
  rw [h]
  simp only [Inc,coords,times]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hk
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨by linear_combination k*h1,by linear_combination k*h2,
    by linear_combination k*h3,by linear_combination k*h4⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {b : Bool} {f p d : Spin}

def Primitive (d : Spin) := ∃ x y z w : ℤ, x*d.a+y*d.b+z*d.c+w*d.d=1
def Dir (b : Bool) (f d : Spin) :=
  Primitive d ∧ ∃ e : ℤ, e≠0 ∧ raw b (axis (signs b) f)=mul d e

lemma splitFour (p : Spin) : ∃ d : Spin, Primitive d ∧ ∃ e, p=mul d e := by
  obtain ⟨m,i,j,k,u,v,w,ha,hb,hc,h⟩ := Spin.splitTriple p.a p.b p.c
  obtain ⟨e,l,r,x,y,hl,hr,he⟩ := Spin.splitPair m p.d
  refine ⟨⟨l*i,l*j,l*k,r⟩,⟨x*u,x*v,x*w,y,?_⟩,e,?_⟩
  · dsimp only
    linear_combination x*l*h+he
  · cases p
    simp only [mul,Spin.mk.injEq] at *
    exact ⟨by rw [ha,hl]; ring,by rw [hb,hl]; ring,by rw [hc,hl]; ring,hr⟩

lemma direction (b : Bool) (hf : 0 < wt f) : ∃ d, Dir b f d := by
  obtain ⟨d,hd,e,he⟩ := splitFour (raw b (axis (signs b) f))
  refine ⟨d,hd,e,?_,he⟩
  rintro rfl
  have hh := rowRaw b (axis (signs b) f)
  have hz : row b (mul d 0)=Grid.mk 0 0 0 0 := by
    cases b <;> simp [row,grid,frame,mul,plus,minus]
  rw [he,hz] at hh
  simp only [times,Grid.mk.injEq] at hh
  rcases axisNZ hf b with h|h <;> omega

lemma Dir.hom (hd : Dir b f d) : On b 0 0 f d := by
  obtain ⟨_,e,he,h⟩ := hd
  exact (scaleEq he).mp (by rw [← h]; exact onRaw (axisInc _ _))

lemma proportional (hf : 0<wt f) (h : On b 0 0 f p) :
    ∃ a c : ℤ, a≠0 ∧ mul p a=mul (raw b (axis (signs b) f)) c := by
  let q := row b p
  have hi : Inc f (coords (signs b) 0 0 q) := by simpa [On,q] using h
  let l := axis (signs b) f
  have hex : ∃ x y : ℤ, x≠0 ∧ times q x=times l y := by
    rcases axisNZ hf b with h|h
    · exact ⟨_,_,h,propU hi⟩
    exact ⟨_,_,h,propV hi⟩
  obtain ⟨x,y,hx,he⟩ := hex
  have hu := congrArg (raw b) he
  unfold q at hu
  rw [mulTimes,mulTimes,rawRow] at hu
  exact ⟨x*8,y,mul_ne_zero hx (by decide),by
    rw [show mul p (x*8)=mul (mul p 8) x by simp [mul,mul_assoc]]; exact hu⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

variable {b : Bool} {f p q d : Spin} {r s : ℤ}

lemma multiple (hf : 0 < wt f) (hd : Dir b f d) (hp : On b 0 0 f p) :
    ∃ k, p=mul d k := by
  obtain ⟨a,c,ha,h⟩ := proportional hf hp
  obtain ⟨⟨x,y,z,w,he⟩,e,_,hu⟩ := hd
  rw [hu] at h
  simp only [mul,Spin.mk.injEq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  let k := x*p.a+y*p.b+z*p.c+w*p.d
  have hk : a*k=c*e := by
    unfold k
    linear_combination x*h1+y*h2+z*h3+w*h4+c*e*he
  refine ⟨k,?_⟩
  have hh : mul p a=mul (mul d k) a := by
    simp only [mul,Spin.mk.injEq]
    exact ⟨by linear_combination h1-d.a*hk,by linear_combination h2-d.b*hk,
      by linear_combination h3-d.c*hk,by linear_combination h4-d.d*hk⟩
  cases p
  simpa [mul,ha] using hh

def step (p d : Spin) (k : ℤ) := p.addMul d 1 k

lemma stepRow (b : Bool) (p d : Spin) (k : ℤ) :
    row b (step p d k)=
      ⟨(row b p).A+k*(row b d).A,(row b p).E+k*(row b d).E,
       (row b p).U+k*(row b d).U,(row b p).V+k*(row b d).V⟩ := by
  cases b <;> simp [row,grid,frame,minus,plus,step,Spin.addMul] <;> ring_nf <;> simp

lemma On.stepOn (hp : On b r s f p) (hd : On b 0 0 f d) (k : ℤ) :
    On b r s f (step p d k) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hd
  exact ⟨by linear_combination h1+k*g1,by linear_combination h2+k*g2,
    by linear_combination h3+k*g3,by linear_combination h4+k*g4⟩

lemma On.subOn (hp : On b r s f p) (hq : On b r s f q) :
    On b 0 0 f (step q p (-1)) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hq
  exact ⟨by linear_combination g1-h1,by linear_combination g2-h2,
    by linear_combination g3-h3,by linear_combination g4-h4⟩

lemma param (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    On b r s f q ↔ ∃ k, q=step p d k := by
  constructor
  · intro hq
    obtain ⟨k,hk⟩ := multiple hf hd (hp.subOn hq)
    refine ⟨k,?_⟩
    cases q
    simp only [step,Spin.addMul,mul,Spin.mk.injEq] at *
    exact ⟨by linarith [hk.1],by linarith [hk.2.1],
      by linarith [hk.2.2.1],by linarith [hk.2.2.2]⟩
  rintro ⟨k,rfl⟩
  exact hp.stepOn hd.hom k

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def cost (p : Spin) := p.a^2+2*p.b^2+2*p.c^2
def inner (p d : Spin) := p.a*d.a+2*p.b*d.b+2*p.c*d.c

variable {b : Bool} {f d p : Spin} {n : ℕ} {r s : ℤ}

lemma Dir.pos (hd : Dir b f d) (hf : 0 < wt f) : 0 < cost d := by
  by_contra! h
  unfold cost at h
  have ha : d.a=0 := by nlinarith [sq_nonneg d.b,sq_nonneg d.c]
  have hb : d.b=0 := by nlinarith [sq_nonneg d.c]
  have hc : d.c=0 := by nlinarith
  have he := sufficient hd.hom hf
  have hu : d.d=0 := by
    rw [coordsRel] at he
    cases b <;> norm_num [signs,row,grid,frame,plus,minus,ha,hb,hc] at he <;> nlinarith
  obtain ⟨x,y,z,w,hp⟩ := hd.1
  simp [ha,hb,hc,hu] at hp

lemma costStep (p d : Spin) (k : ℤ) :
    cost (step p d k)=cost p+2*k*inner p d+cost d*k^2 := by
  simp only [cost,step,Spin.addMul,inner]
  ring

lemma innerStep (p d : Spin) (k : ℤ) :
    inner (step p d k) d=inner p d+k*cost d := by
  simp only [cost,step,Spin.addMul,inner]
  ring

def Reduced (p d : Spin) := 2*|inner p d| ≤ cost d

lemma centered (hd : Dir b f d) (hf : 0 < wt f) (hp : On b r s f p) :
    ∃ q, On b r s f q ∧ Reduced q d ∧ cost q ≤ cost p := by
  obtain ⟨k,hl,hu⟩ := center (cost d) (inner p d) (hd.pos hf)
  refine ⟨step p d (-k),hp.stepOn hd.hom _,?_,?_⟩
  · rw [Reduced,innerStep,neg_mul,mul_comm k,← sub_eq_add_neg]
    rw [← abs_of_nonneg (by decide : (0:ℤ)≤2),← abs_mul,abs_le]
    exact ⟨hl,hu⟩
  rw [costStep]
  rcases lt_trichotomy k 0 with h|h|h
  · nlinarith only [mul_le_mul_of_nonpos_left hu h.le,
      mul_nonneg (hd.pos hf).le (show 0 ≤ k^2+k by nlinarith [show k≤-1 by omega])]
  · simp [h]
  nlinarith only [mul_le_mul_of_nonneg_left hl h.le,
    mul_nonneg (hd.pos hf).le (show 0 ≤ k^2-k by nlinarith [show 1≤k by omega])]

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def sector (b : Bool) (A l : ℤ) := if b then A^2 ≤ l^2 else l^2 ≤ A^2
def hit (n : ℕ) (b : Bool) (q : Spin) :=
  ∃ l : ℤ, cost q+l^2=2*(n:ℤ) ∧ sector b q.a l
def target (n : ℕ) (p d : Spin) := cost d*(2*(n:ℤ)-cost p)+inner p d^2
def ellipse (n : ℕ) (b : Bool) (p d : Spin) :=
  ∃ M l : ℤ, M^2+cost d*l^2=target n p d ∧ cost d ∣ M-inner p d ∧
    sector b (cost d*p.a+(M-inner p d)*d.a) (cost d*l)

variable {n : ℕ} {p d : Spin} {b : Bool} {k l : ℤ}

lemma squareTest (hd : 0 < cost d) :
    cost (step p d k)+l^2=2*(n:ℤ) ↔
    (inner p d+cost d*k)^2+cost d*l^2=target n p d := by
  rw [costStep,target]
  constructor
  · intro h; linear_combination cost d*h
  intro h
  apply mul_left_cancel₀ hd.ne'
  linear_combination h

lemma sectorScale (b : Bool) (x y : ℤ) {c : ℤ} (hc : 0 < c) :
    sector b (c*x) (c*y) ↔ sector b x y := by
  cases b <;> simp only [sector,Bool.false_eq_true,if_false,if_true,mul_pow,
    mul_le_mul_iff_right₀ (sq_pos_of_pos hc)]

lemma ellipseIff (hd : 0 < cost d) :
    ellipse n b p d ↔ ∃ k, hit n b (step p d k) := by
  constructor
  · rintro ⟨M,l,he,⟨k,hk⟩,hs⟩
    refine ⟨k,l,(squareTest hd).mpr (by rw [← show M=inner p d+cost d*k by linarith,he]),?_⟩
    rw [hk,show cost d*p.a+cost d*k*d.a=cost d*(step p d k).a by
      simp [step,Spin.addMul]; ring,sectorScale _ _ _ hd] at hs
    exact hs
  rintro ⟨k,l,he,hs⟩
  refine ⟨inner p d+cost d*k,l,(squareTest hd).mp he,⟨k,by ring⟩,?_⟩
  rw [show cost d*p.a+(inner p d+cost d*k-inner p d)*d.a=cost d*(step p d k).a by
    simp [step,Spin.addMul]; ring,sectorScale _ _ _ hd]
  exact hs

lemma hitReady (h : hit n b p) : Frame.Ready n (frame p) b := by
  obtain ⟨l,he,hs⟩ := h
  refine ⟨p.a,p.d,p.b,p.c,l,rfl,rfl,rfl,rfl,?_,hs⟩
  simp only [Frame.C,frame]
  unfold cost at he
  linear_combination 4*he

lemma fromReady {q : Frame} (h : Frame.Ready n q b) :
    ∃ p, q=frame p ∧ hit n b p := by
  obtain ⟨a,t,z,w,l,ha,ht,hz,hw,he,hs⟩ := h
  refine ⟨⟨a,z,w,t⟩,?_,l,?_,hs⟩
  · cases q
    simp only [frame,Frame.mk.injEq] at *
    exact ⟨ha,hz,hw,ht⟩
  simp only [Frame.C,ha,hz,hw] at he
  simp only [cost]
  linarith

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def Complements (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ f : Spin, 0 < wt f ∧ wt f^2 ≤ cap b*n ∧ ∃ p d : Spin,
    Dir b f d ∧ On b r s f p ∧ Reduced p d ∧ cost p ≤ 2*(n:ℤ) ∧ ellipse n b p d

variable {n : ℕ} {b : Bool} {r s : ℤ} {p d f : Spin}

lemma ellipseFixed (hf : 0 < wt f) (hd : Dir b f d) (hp : On b r s f p) :
    ellipse n b p d ↔ ∃ q, test b r s f q ∧ Frame.Ready n q b := by
  rw [ellipseIff (hd.pos hf)]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨frame (step p d k),hp.stepOn hd.hom k,hitReady hk⟩
  rintro ⟨q,hq,h⟩
  obtain ⟨v,rfl,hv⟩ := fromReady h
  obtain ⟨k,rfl⟩ := (param hf hd hp).mp (show On b r s f v from hq)
  exact ⟨k,hv⟩

lemma complementIff : FromLine n b r s ↔ Complements n b r s := by
  constructor
  · rintro ⟨f,hf,hw,q,hq,hr⟩
    obtain ⟨d,hd⟩ := direction b hf
    obtain ⟨v,rfl,hv⟩ := fromReady hr
    obtain ⟨p,hp,hm,hl⟩ := centered hd hf (show On b r s f v from hq)
    refine ⟨f,hf,hw,p,d,hd,hp,hm,hl.trans ?_,(ellipseFixed hf hd hp).mpr ⟨_,hq,hr⟩⟩
    obtain ⟨l,he,_⟩ := hv
    nlinarith
  rintro ⟨f,hf,hw,p,d,hd,hp,_,_,he⟩
  exact ⟨f,hf,hw,(ellipseFixed hf hd hp).mp he⟩

theorem positive (hpos : 0<n) (hn : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ Complements n true r s := (plusIff hpos hn).trans complementIff

theorem negative (hpos : 0<n) (hn : (n:ℤ)=6*s^2-r^2) (hb : r^2 ≤ 4*s^2) :
    Good n ↔ Complements n false r s := (minusIff hpos hn hb).trans complementIff

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Triple

lemma thirdFour {a b H : ℤ} (he : 4*H=a^2+3*b^2) : ∃ x y : ℤ, H=x^2+3*y^2 := by
  have ha := Boost.paritySquare a
  have hb := Boost.paritySquare b
  have lift (A : ℤ) (hA : 4*H=A^2+3*b^2) (h : 4 ∣ A-b) :
      ∃ x y : ℤ, H=x^2+3*y^2 := by
    obtain ⟨y,hy⟩ := h
    have he' : A=b+4*y := by omega
    rw [he'] at hA
    exact ⟨b+y,y,by linarith⟩
  by_cases h : 2 ∣ a
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ : 2 ∣ b := by omega
    rw [hx,hy] at he
    exact ⟨x,y,by linarith⟩
  by_cases h' : 4 ∣ a-b
  · exact lift _ he h'
  exact lift (-a) (by rwa [neg_sq]) (by omega)

lemma shrinkNorm {A B i j H d m : ℤ} (h : A^2+d*B^2=m^2*H) :
    let L := i^2+d*j^2
    let R := A*i+d*B*j
    ((L-H)*A+2*(m*H-R)*i)^2+d*((L-H)*B+2*(m*H-R)*j)^2 =
      (m*(H+L)-2*R)^2*H := by
  dsimp only
  linear_combination (i^2+d*j^2-H)^2*h

lemma edgeFour {A B i j H m : ℤ} (h : A^2+3*B^2=m^2*H) (hm : 0 < m)
    (hA : 4*(A-m*i)^2=m^2) (hB : 4*(B-m*j)^2=m^2) :
    ∃ x y : ℤ, H=x^2+3*y^2 := by
  have aux (C t : ℤ) (hc : 4*(C-m*t)^2=m^2) : m ∣ 2*C := by
    have hh : (2*(C-m*t))^2=m^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨2*t+1,by linarith⟩
    exact ⟨2*t-1,by linarith⟩
  obtain ⟨a,ha⟩ := aux _ _ hA
  obtain ⟨b,hb⟩ := aux _ _ hB
  apply thirdFour (a:=a) (b:=b)
  apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
  linear_combination (2*A+m*a)*ha+3*(2*B+m*b)*hb-4*h

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple

lemma descend {A B H d m : ℤ} (h : A^2+d*B^2=m^2*H) (hm : 0 < m)
    (hd : d=1 ∨ d=3) : ∃ x y : ℤ, H=x^2+d*y^2 := by
  obtain ⟨i,hi⟩ := Path.rounded hm.ne' A
  obtain ⟨j,hj⟩ := Path.rounded hm.ne' B
  rw [mul_comm i m] at hi
  rw [mul_comm j m] at hj
  let k := m*(H+(i^2+d*j^2))-2*(A*i+d*B*j)
  have he : m*k=(A-m*i)^2+d*(B-m*j)^2 := by
    unfold k
    linear_combination -h
  have hk : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [he]
    have : 0 ≤ d := by omega
    positivity
  rcases eq_or_lt_of_le hk with hz|hz
  · rw [← hz,mul_zero] at he
    have ha : A=m*i := by rcases hd with rfl|rfl <;> nlinarith [sq_nonneg (B-m*j)]
    have hb : B=m*j := by rcases hd with rfl|rfl <;> nlinarith [sq_nonneg (A-m*i)]
    refine ⟨i,j,?_⟩
    apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
    rw [ha,hb] at h
    linear_combination -h
  rcases lt_or_ge k m with hlt|hlt
  · exact descend (shrinkNorm (i:=i) (j:=j) h) hz hd
  rcases hd with rfl|rfl
  · nlinarith
  exact edgeFour (i:=i) (j:=j) h hm (by nlinarith) (by nlinarith)
termination_by m.toNat
decreasing_by
  change k.toNat < m.toNat
  omega

lemma convertNorm {U V H X Y d : ℤ} (h : H=U^2-3*V^2) (h' : H=X^2+d*Y^2) :
    (U*X-H)^2+3*d*(V*Y)^2=(U-X)^2*H := by
  linear_combination d*Y^2*h-(U^2-H)*h'

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple

def aux (r s : ℤ) := 4*s^2-3*(r-s)^2

lemma clear {A B H d m : ℤ} (h : A^2+d*B^2=m^2*H) (hm : m≠0)
    (hd : d=1 ∨ d=3) : ∃ x y : ℤ, H=x^2+d*y^2 :=
  descend (m:=|m|) (A:=A) (B:=B) (by rwa [sq_abs]) (abs_pos.mpr hm) hd

theorem sameForms {U V H : ℤ} (h : H=U^2-3*V^2) :
    (∃ A B : ℤ, H=A^2+3*B^2) ↔ (∃ x y : ℤ, H=x^2+y^2) := by
  constructor
  · rintro ⟨A,B,hA⟩
    by_cases he : U=A
    · subst A
      exact ⟨U,0,by nlinarith [sq_nonneg V,sq_nonneg B]⟩
    have he' : (U*A-H)^2+1*(3*V*B)^2=(U-A)^2*H := by
      linear_combination convertNorm h hA
    simpa using clear he' (sub_ne_zero.mpr he) (.inl rfl)
  rintro ⟨x,y,hx⟩
  by_cases he : U=x
  · subst x
    exact ⟨U,0,by nlinarith [sq_nonneg V,sq_nonneg y]⟩
  have he' : (U*x-H)^2+3*(V*y)^2=(U-x)^2*H := by
    linear_combination convertNorm h (d:=1) (Y:=y) (X:=x) (by simpa)
  exact clear he' (sub_ne_zero.mpr he) (.inr rfl)

lemma sameAux (r s : ℤ) :
    (∃ A B : ℤ, aux r s=A^2+3*B^2) ↔ (∃ x y : ℤ, aux r s=x^2+y^2) :=
  sameForms (U:=2*s) (V:=r-s) (by unfold aux; ring)

lemma chooseFirst {r s A B : ℤ} (h : aux r s=A^2+3*B^2) :
    ∃ C : ℤ, aux r s=C^2+3*B^2 ∧ 3 ∣ 2*s-C := by
  have hd : (3:ℤ) ∣ (2*s-A)*(2*s+A) := by
    unfold aux at h
    exact ⟨(r-s)^2+B^2,by linear_combination h⟩
  rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd hd with h₁|h₁
  · exact ⟨A,h,h₁⟩
  exact ⟨-A,by rwa [neg_sq],by rw [sub_neg_eq_add]; exact h₁⟩

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple
variable {r s : ℤ} {n : ℕ}

def Slice (n : ℕ) (r s : ℤ) :=
  ∃ x y w : ℤ, x+y+w=2*s ∧ x^2+y^2+w^2+(2*s-r)^2=n

theorem sliceIff (hn : (n:ℤ)=6*s^2-r^2) :
    Slice n r s ↔ ∃ x y : ℤ, aux r s=x^2+y^2 := by
  rw [← sameAux]
  constructor
  · rintro ⟨x,y,w,h,e⟩
    refine thirdFour (a:=2*x-y-w) (b:=y-w) ?_
    unfold aux
    linear_combination -6*hn-6*e+2*(x+y+w+2*s)*h
  rintro ⟨A,B,h⟩
  obtain ⟨C,hC,⟨k,hk⟩⟩ := chooseFirst h
  have he : C=2*s-3*k := by omega
  rw [he] at hC
  unfold aux at hC
  refine ⟨k+C,k+B,k-B,by omega,?_⟩
  rw [he]
  linarith

lemma ordered {x y w : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (h : x+y+w=2*s) (e : x^2+y^2+w^2+(2*s-r)^2=n) (hx : 0 ≤ x*y) :
    Good n := by
  have hx' : x=2*s-y-w := by omega
  rw [hx'] at e
  exact ofInt x y (2*s-r) w (r-s-w) hx (by rw [hx']; linarith)
    (by rw [hx']; linarith)

lemma ofSlice (hn : (n:ℤ)=6*s^2-r^2) (hs : Slice n r s) : Good n := by
  obtain ⟨x,y,w,h,e⟩ := hs
  rcases le_or_gt 0 (x*y) with hh|hh
  · exact ordered hn h e hh
  rcases le_or_gt 0 (x*w) with hx|hx
  · exact ordered (w:=y) hn (by omega) (by linarith) hx
  have hw : 0 ≤ y*w := by
    rcases mul_neg_iff.mp hh with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases mul_neg_iff.mp hx with ⟨c,d⟩|⟨c,d⟩
    · exact mul_nonneg_of_nonpos_of_nonpos b.le d.le
    · omega
    · omega
    exact mul_nonneg b.le d.le
  exact ordered (w:=x) hn (by omega) (by linarith) hw

theorem ofTwo (hn : (n:ℤ)=6*s^2-r^2) {x y : ℤ} (h : aux r s=x^2+y^2) :
    Good n := ofSlice hn ((sliceIff hn).mpr ⟨x,y,h⟩)

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple

lemma notThree {k : ℕ} (hk : k%4=3) : ¬ ∃ a b : ℕ, k=a^2+b^2 := by
  rintro ⟨a,b,h⟩
  have he := congrArg (fun m : ℕ => (m:ZMod 4)) h
  push_cast at he
  rw [← ZMod.natCast_mod k 4,hk] at he
  have hh : ∀ x y : ZMod 4, (↑(3:ℕ):ZMod 4) ≠ x^2+y^2 := by decide
  exact hh _ _ he

theorem smallInert {H : ℕ} (h₄ : H%4=1) (h : ¬ ∃ x y : ℕ, H=x^2+y^2) :
    ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q ∣ H ∧ q^2 ≤ H ∧ ¬Even (padicValNat q H) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨q,hq,hr,hv⟩ := h
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq
  rcases le_or_gt (q^2) H with hs|hs
  · exact ⟨q,hp,hr,hd,hs,hv⟩
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_mod,hr] at h₄
  have hk : k%4=3 := by
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h <;>
      rw [h] at h₄ <;> first | exact h | contradiction
  have h := notThree hk
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp',hr',hv'⟩ := h
  obtain ⟨hpr,hpd,hpk⟩ := Nat.mem_primeFactors.mp hp'
  have hlt : k<q := by rw [sq] at hs; exact lt_of_mul_lt_mul_left hs (Nat.zero_le _)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpk) hpd
  have hnd : ¬ p ∣ q := fun h => (Nat.dvd_prime hp).mp h |>.elim hpr.ne_one
    (show p≠q by omega)
  let : Fact p.Prime := ⟨hpr⟩
  refine ⟨p,hpr,hr',dvd_mul_of_dvd_right hpd _,?_,?_⟩
  · rw [sq]
    exact Nat.mul_le_mul (by omega) hle
  simpa [padicValNat.mul hp.ne_zero hpk,padicValNat.eq_zero_of_not_dvd hnd] using hv'

lemma auxMod {n H : ℕ} {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2) (hp : n%8=7)
    (hh : (H:ℤ)=aux r s) : H%8=5 := by
  have h₁ := congrArg (fun z : ℤ => (z:ZMod 8)) hn
  unfold aux at hh
  have h₂ := congrArg (fun z : ℤ => (z:ZMod 8)) hh
  push_cast at h₁ h₂
  rw [← ZMod.natCast_mod n 8,hp] at h₁
  have hall : ∀ x y : ZMod 8, (↑(7:ℕ):ZMod 8)=6*y^2-x^2 →
      4*y^2-3*(x-y)^2=(↑(5:ℕ):ZMod 8) := by decide +kernel
  have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h₂.trans (hall _ _ h₁))
  exact hu

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple

variable {n H q : ℕ} {r s : ℤ}

lemma notBoth (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hq : q.Prime)
    (hr : (r:ZMod q)=0) (ht : (s:ZMod q)=0) : False := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  apply hq.not_isUnit
  apply hs q
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul,hn,hu,hv]
  exact ⟨6*v^2-u^2,by ring⟩

lemma rootThree (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hq : q.Prime)
    (hr : q%4=3) (he : (H:ℤ)=aux r s) (hd : q ∣ H) :
    IsSquare (3:ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  unfold aux at he
  have h := congrArg (fun z : ℤ => (z:ZMod q)) he
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
  have ht : (r:ZMod q)-s ≠ 0 := by
    intro hc
    have h₂ : (2:ZMod q) ≠ 0 := by
      have h₂ : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h₂
    have hh : (2*(s:ZMod q))^2=0 := by rw [hc] at h; linear_combination -h
    have hw := (mul_eq_zero.mp (sq_eq_zero_iff.mp hh)).resolve_left h₂
    exact notBoth hs hn hq ((sub_eq_zero.mp hc).trans hw) hw
  refine ⟨(2*s:ZMod q)/(r-s),?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ ht)]
  linear_combination h

lemma modTwelve (hq : q.Prime) (hr : q%4=3) (h : IsSquare (3:ZMod q)) :
    q=3 ∨ q%12=11 := by
  by_cases he : q=3
  · exact .inl he
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hr (by decide : 3%4=3) he).mp
    (by simpa using h)
  have h1 : q%3≠1 := by
    intro hq'
    apply hu
    rw [← ZMod.natCast_mod q 3,hq']
    exact ⟨1,by simp⟩
  have h0 : q%3≠0 := by
    intro hq'
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hq') with h|h <;> omega
  omega

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Triple
variable {n H : ℕ} {r s : ℤ}

lemma auxBounds (hr : 0 ≤ r) (_hs : 0 < s) (hb : r ≤ 2*s) (hn : (n:ℤ)=6*s^2-r^2) :
    s^2 ≤ aux r s ∧ aux r s ≤ (n:ℤ) := by
  unfold aux
  constructor
  · nlinarith
  nlinarith [sq_nonneg (2*r-3*s)]

theorem obstruction (hsf : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (h₈ : n%8=7)
    (he : (H:ℤ)=aux r s) (hf : ¬Good n) :
    ∃ q : ℕ, q.Prime ∧ (q=3 ∨ q%12=11) ∧ q ∣ H ∧ q^2 ≤ H ∧
      ¬ Even (padicValNat q H) ∧ (q=3 ↔ (3:ℤ) ∣ s) := by
  have h := auxMod hn h₈ he
  have hns : ¬ ∃ x y : ℕ, H=x^2+y^2 := by
    rintro ⟨x,y,h⟩
    apply hf
    apply ofTwo (x:=x) (y:=y) hn
    rw [← he,h]
    push_cast
    rfl
  obtain ⟨q,hq,hr,hd,hb,hv⟩ := smallInert (by omega) hns
  have hq' := modTwelve hq hr (rootThree hsf hn hq hr he hd)
  have h3 : q=3 → (3:ℤ) ∣ s := by
    rintro rfl
    have : (3:ℤ) ∣ s^2 := by
      unfold aux at he
      omega
    exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow this
  by_cases hs : (3:ℤ) ∣ s
  · have hk : ¬ (3:ℤ) ∣ r := fun hh => notBoth hsf hn (by decide : Nat.Prime 3)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs)
    have hval : H%9=6 := by
      have hh : (r-s)^2%3=1 := by
        rw [sq,Int.mul_emod]
        rcases (show (r-s)%3=1 ∨ (r-s)%3=2 by omega) with h|h <;> rw [h] <;> decide
      have hv : (9:ℤ) ∣ s^2 := by simpa using pow_dvd_pow_of_dvd hs 2
      unfold aux at he
      omega
    have hh : 3 ∣ H := by omega
    have h9 : ¬ 3 ∣ H/3 := by omega
    have hb' : 9 ≤ H := by
      have : 3 ≤ q := by omega
      nlinarith
    refine ⟨3,by decide,.inl rfl,hh,by omega,?_,by simp [hs]⟩
    have he' : padicValNat 3 H = 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      calc
        _ = padicValNat 3 (3*(H/3)) := by rw [Nat.mul_div_cancel' hh]
        _ = 1 := by rw [padicValNat.mul (by decide) (by omega),padicValNat.eq_zero_of_not_dvd h9]
                    simp
    rw [he']; decide
  exact ⟨q,hq,hq',hd,hb,hv,h3,fun h => (hs h).elim⟩

end FourSquareRefinement.Triple
namespace FourSquareRefinement.Core

variable {n p : ℕ} {a b d m : ℤ}

lemma factorDiv (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (h : (p:ℤ)^2 ∣ (n:ℤ)*m^2) : (p:ℤ) ∣ m := by
  obtain ⟨k,rfl⟩ := hd
  have hk : ¬p ∣ k := fun ha => hp.not_isUnit (hn p (mul_dvd_mul_left _ ha))
  rw [Nat.cast_mul,sq,mul_assoc] at h
  have hp' := Nat.prime_iff_prime_int.mp hp
  have ht := (mul_dvd_mul_iff_left hp'.ne_zero).mp h
  exact hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd ht).resolve_left (mt Int.natCast_dvd_natCast.mp hk))

lemma oneRoot {a b m : ℤ} (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) : IsSquare ((-d:ℤ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := congrArg (fun z : ℤ => (z:ZMod p)) he
  push_cast at h ⊢
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul] at h
  by_cases hb : (b:ZMod p)=0
  · have ha : (a:ZMod p)=0 := sq_eq_zero_iff.mp (by simpa [hb] using h)
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    rw [hx,hy] at he
    obtain ⟨z,hz⟩ := factorDiv hn hp hd (m:=m) ⟨x^2+d*y^2,by rw [← he]; ring⟩
    have hz' : z≠0 := right_ne_zero_of_mul (hz ▸ hm : (p:ℤ)*z≠0)
    have he' : x^2+d*y^2=(n:ℤ)*z^2 := by
      apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 by have := hp.pos; positivity)
      rw [hz] at he
      linear_combination he
    simpa using oneRoot hn hp hd hz' he'
  refine ⟨(a:ZMod p)/b,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hb)]
  linear_combination -h
termination_by m.natAbs
decreasing_by
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast]
  have := Int.natAbs_pos.mpr hz'
  nlinarith [hp.two_le]

theorem roots (hn : Squarefree n) (hm : m≠0) (he : a^2+d*b^2=(n:ℤ)*m^2) :
    IsSquare ((-d:ℤ):ZMod n) :=
  localRoots hn _ fun _ hp hd => oneRoot hn hp hd hm he

end FourSquareRefinement.Core
namespace FourSquareRefinement.Core
variable {H n : ℕ}

def Eleven (H : ℕ) := ∃ a b : ℤ, a^2+11*b^2=4*H
def Two (H : ℕ) := ∃ x y : ℤ, x^2-2*y^2=H

lemma elevenRoot (hn : n%2=1) (hr : IsSquare (-11 : ZMod n)) : Eleven n := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D:=11) (by omega : 0<n) (by decide) (by simpa)
  have ha' : a ≤ 3 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have h : (a=1 ∧ b=0 ∧ c=11) ∨ (a=2 ∧ b=1 ∧ c=6) ∨ (a=3 ∧ b=1 ∧ c=4) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨2*u,2*v,by rw [he]; ring⟩
  · have : (2:ℤ) ∣ n := ⟨u^2+u*v+3*v^2,by rw [he]; ring⟩
    omega
  exact ⟨u+4*v,u,by rw [he]; ring⟩

lemma twoRoot (hn : 0<n) (hr : IsSquare (2 : ZMod n)) : Two n := by
  obtain ⟨x,y,_,he⟩ := Seven.pellTwo hn hr
  exact ⟨2*x+y,x+y,by rw [he]; ring⟩

lemma extract {a b d m : ℤ} (ho : H%2=1) (hm : m≠0) (he : a^2+d*b^2=(H:ℤ)*m^2) :
    ∃ n g : ℕ, H=g^2*n ∧ n%2=1 ∧ Squarefree n ∧ IsSquare ((-d:ℤ):ZMod n) := by
  obtain ⟨n,g,hg,hs⟩ := Nat.sq_mul_squarefree H
  have hk : n%2=1 := by
    by_contra hf
    have hd : 2 ∣ H := hg.symm ▸ dvd_mul_of_dvd_right (by omega : 2 ∣ n) (g^2)
    omega
  have hg' : 0 < g := by by_contra! hf; rw [show g=0 by omega] at hg; simp at hg; omega
  refine ⟨n,g,hg.symm,hk,hs,roots hs (mul_ne_zero (by positivity : (g:ℤ)≠0) hm) (a:=a) (b:=b) ?_⟩
  rw [he,← hg]
  push_cast
  ring

lemma clearEleven {a b m : ℤ} (ho : H%2=1) (hm : m≠0)
    (he : a^2+11*b^2=(H:ℤ)*m^2) : Eleven H := by
  obtain ⟨n,g,rfl,hn,_,hr⟩ := extract ho hm he
  obtain ⟨x,y,h⟩ := elevenRoot hn (by simpa using hr)
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

lemma clearTwo {a b m : ℤ} (ho : H%2=1) (hm : m≠0)
    (he : a^2-2*b^2=(H:ℤ)*m^2) : Two H := by
  obtain ⟨n,g,rfl,hn,_,hr⟩ := extract (a:=a) (b:=b) (d:=-2) ho hm (by linarith)
  obtain ⟨x,y,h⟩ := twoRoot (by omega : 0<n) (by simpa using hr)
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

end FourSquareRefinement.Core
namespace FourSquareRefinement.Core

variable {H : ℕ} {U s : ℤ}

theorem switch (ho : H%2=1) (h : (H:ℤ)=U^2+22*s^2) : Eleven H ↔ Two H := by
  have hu : U≠0 := by rintro rfl; norm_num at h; omega
  constructor
  · rintro ⟨M,l,he⟩
    obtain ⟨m,hm,hne⟩ : ∃ m : ℤ, m^2+11*l^2=4*H ∧ 2*U-m≠0 := by
      by_cases hm : 2*U-M=0
      · exact ⟨-M,by rwa [neg_sq],by omega⟩
      exact ⟨M,he,hm⟩
    apply clearTwo (a:=U*m-2*H) (b:=11*s*l) ho hne
    linear_combination 11*l^2*h+(U^2-H)*hm
  rintro ⟨X,Y,he⟩
  obtain ⟨x,hx,hne⟩ : ∃ x : ℤ, x^2-2*Y^2=H ∧ U-x≠0 := by
    by_cases hx : U-X=0
    · exact ⟨-X,by rwa [neg_sq],by omega⟩
    exact ⟨X,he,hx⟩
  apply clearEleven (a:=U*x-H) (b:=2*s*Y) ho hne
  linear_combination -2*Y^2*h+(U^2-H)*hx

lemma coreTwo (ho : H%2=1) :
    Two H ↔ ∃ n g : ℕ, H=g^2*n ∧ Squarefree n ∧ IsSquare (2:ZMod n) := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨n,g,hg,_,hn,hr⟩ := extract (a:=x) (b:=y) (d:=-2) ho
      (by decide : (1:ℤ)≠0) (by linarith)
    exact ⟨n,g,hg,hn,by simpa using hr⟩
  rintro ⟨n,g,rfl,hn,hr⟩
  obtain ⟨x,y,h⟩ := twoRoot (Nat.pos_of_ne_zero hn.ne_zero) hr
  exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*h⟩

end FourSquareRefinement.Core
namespace FourSquareRefinement.Core

variable {n H : ℕ} {r s M l : ℤ}

def aux (r s : ℤ) := (2*r+s)^2+22*s^2
def offset (r s : ℤ) := 22*s-2*(2*r+s)

lemma auxSeven (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s) :
    H%8=7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 8)) hn
  unfold aux at he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  rw [← ZMod.natCast_mod n 8,hp] at h
  have hh : ∀ x y : ZMod 8, (↑(7:ℕ):ZMod 8)=x^2+6*y^2 →
      (2*x+y)^2+22*y^2=(↑(7:ℕ):ZMod 8) := by decide +kernel
  have hu : H%8=7 := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h'.trans (hh _ _ h))
  omega

lemma orient (he : M^2+11*l^2=4*aux r s) :
    (11:ℤ) ∣ M-2*(2*r+s) ∨ (11:ℤ) ∣ M+2*(2*r+s) := by
  apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_or_dvd
  exact ⟨8*s^2-l^2,by unfold aux at he; linear_combination he⟩

lemma ofEleven (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hd : (11:ℤ) ∣ M-2*(2*r+s)) (hf : (M+offset r s)^2 ≤ 121*l^2) :
    Good n := by
  obtain ⟨k,hk⟩ := hd
  have hm : M=2*(2*r+s)+11*k := by linarith
  rw [hm] at he hf
  unfold offset at hf
  unfold aux at he
  apply Frame.ofReadyPlus (p:=⟨2*(2*s+k),r+2*k+k,r+2*k-k,2*(k-s)⟩)
  · simp only [Frame.posF]
    linear_combination -4*hn
  refine ⟨2*s+k,k-s,r+2*k,k,l,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Frame.C]; linarith
  change (2*s+k)^2 ≤ l^2
  linarith

lemma ofBoth (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hf : (M+offset r s)^2 ≤ 121*l^2) (hf' : (-M+offset r s)^2 ≤ 121*l^2) :
    Good n := by
  rcases orient he with h|h
  · exact ofEleven hn he h hf
  exact ofEleven hn (M:=-M) (l:=l) (by rwa [neg_sq]) (by omega) hf'

end FourSquareRefinement.Core
namespace FourSquareRefinement.Core

variable {q n H : ℕ}

lemma inert (hn : Squarefree n) (h : ¬ IsSquare (2:ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q%8=3 ∨ q%8=5) := by
  obtain ⟨q,hp,hd,hq⟩ := primeObstruction hn 2 (by simpa using h)
  have ht : q ≠ 2 := by
    rintro rfl
    exact hq ⟨0,by decide⟩
  have : Fact q.Prime := ⟨hp⟩
  have ho := hp.eq_two_or_odd.resolve_left ht
  have hq' : ¬ IsSquare (2:ZMod q) := by simpa using hq
  rw [ZMod.exists_sq_eq_two_iff ht] at hq'
  exact ⟨q,hp,hd,by omega⟩

lemma notTwo (hn : n%8=3 ∨ n%8=5) : ¬ Two n := by
  rintro ⟨x,y,h⟩
  have he := congrArg (fun z : ℤ => (z:ZMod 8)) h
  push_cast at he
  rw [← ZMod.natCast_mod n 8] at he
  have ht : ∀ a b : ZMod 8, a^2-2*b^2≠(↑(3:ℕ):ZMod 8) ∧ a^2-2*b^2≠(↑(5:ℕ):ZMod 8) :=
    by decide
  rcases hn with h|h <;> rw [h] at he
  · exact (ht x y).1 he
  exact (ht x y).2 he

lemma leastInert (hn : Squarefree n) (hs : n%8=7) (h : ¬ IsSquare (2:ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q%8=3 ∨ q%8=5) ∧ q^2 ≤ n := by
  obtain ⟨q,hq,hd,hm⟩ := inert hn h
  rcases le_or_gt (q^2) n with hh|hh
  · exact ⟨q,hq,hd,hm,hh⟩
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_mod] at hs
  have hk : k%8=3 ∨ k%8=5 := by
    rcases hm with h|h <;> rw [h] at hs <;> omega
  have hlt : k<q := by rw [sq] at hh; exact lt_of_mul_lt_mul_left hh (Nat.zero_le _)
  have hp : 0<k := by omega
  obtain ⟨p,hpr,hpd,hm⟩ := inert hn.of_mul_right (mt (twoRoot hp) (notTwo hk))
  have hle := Nat.le_of_dvd hp hpd
  exact ⟨p,hpr,dvd_mul_of_dvd_right hpd _,hm,by rw [sq]; exact Nat.mul_le_mul (by omega) hle⟩

lemma valuation {g : ℕ} (hn : Squarefree n) (hg : g≠0) (hq : q.Prime) (hd : q ∣ n) :
    ¬Even (padicValNat q (g^2*n)) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := hd
  have hk := right_ne_zero_of_mul hn.ne_zero
  have hqk : ¬q ∣ k := fun h => hq.not_isUnit (hn q (mul_dvd_mul_left _ h))
  rw [sq,padicValNat.mul (mul_ne_zero hg hg) hn.ne_zero,padicValNat.mul hg hg,
    padicValNat.mul hq.ne_zero hk,padicValNat.eq_zero_of_not_dvd hqk]
  simp

end FourSquareRefinement.Core
namespace FourSquareRefinement.Core

variable {n H : ℕ} {r s : ℤ}

def Obstructed (H : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ H ∧ (q%8=3 ∨ q%8=5) ∧
  q^2 ≤ H ∧ ¬Even (padicValNat q H)

lemma getFactor (hh : H%8=7) (ht : ¬Two H) : Obstructed H := by
  obtain ⟨n,g,rfl,hn⟩ := Nat.sq_mul_squarefree H
  have hg : g≠0 := by intro h; simp [h] at hh
  have hm : n%8=7 := by
    rw [sq,Nat.mul_mod,Nat.mul_mod g] at hh
    have ha : ∀ x y : Fin 8, ((x.val*x.val)%8*(y.val%8))%8=7 → y.val=7 := by decide
    apply ha ⟨g%8,by omega⟩ ⟨n%8,by omega⟩
    simpa only [Nat.mod_mod]
  obtain ⟨q,hq,hd,h,hb⟩ := leastInert hn hm (fun hr => ht ((coreTwo (by omega : g^2*n%2=1)).mpr
    ⟨n,g,rfl,hn,hr⟩))
  exact ⟨q,hq,dvd_mul_of_dvd_right hd _,h,hb.trans (Nat.le_mul_of_pos_left n (by positivity)),
    valuation hn hg hq hd⟩

lemma orientedEleven (hh : H%8=7) (he : (H:ℤ)=aux r s) (h : ¬Obstructed H) :
    ∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s) := by
  have ht : Two H := by by_contra hu; exact h (getFactor hh hu)
  obtain ⟨M,l,hm⟩ := (switch (U:=2*r+s) (s:=s) (by omega : H%2=1) he).mpr ht
  rw [he] at hm
  rcases orient hm with hu|hu
  · exact ⟨M,l,hm,hu⟩
  exact ⟨-M,l,by rwa [neg_sq],by omega⟩

theorem restriction (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s)
    (hf : ¬Good n) :
    Obstructed H ∨
      (∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)) ∧
      ∀ M l : ℤ, M^2+11*l^2=4*aux r s → (11:ℤ) ∣ M-2*(2*r+s) →
        121*l^2 < (M+offset r s)^2 := by
  by_cases h : Obstructed H
  · exact .inl h
  exact .inr ⟨orientedEleven (auxSeven hn hp he) he h,
    fun _ _ hm hd => lt_of_not_ge fun hb => hf (ofEleven hn hm hd hb)⟩

end FourSquareRefinement.Core
namespace FourSquareRefinement.Primary

lemma absNorm {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    ∃ a b : ℤ, (Pell.Q a b).natAbs=n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨1,0,by decide⟩
  | prime_mul p n hp ih =>
    have hn' := (Nat.pos_of_mul_pos_left hn)
    obtain ⟨x,y,h⟩ := ih hn' (by
      simpa only [map_ofNat] using hr.map (ZMod.castHom (dvd_mul_left n p) (ZMod n)))
    obtain ⟨u,v,he⟩ := Pell.ofRoot hp (by
      simpa only [map_ofNat] using hr.map (ZMod.castHom (dvd_mul_right p n) (ZMod p)))
    refine ⟨u*x+6*v*y,u*y+v*x,?_⟩
    rw [show Pell.Q (u*x+6*v*y) (u*y+v*x)=Pell.Q u v * Pell.Q x y by unfold Pell.Q; ring,
      Int.natAbs_mul,h,he]

lemma posChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (-6:ZMod n)) :
    (∃ x y : ℤ, (n:ℤ)=x^2+6*y^2) ∨ (∃ x y : ℤ, (n:ℤ)=2*x^2+3*y^2) := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D:=6) hn (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨u,v,by rw [he]; ring⟩
  exact .inr ⟨u,v,by rw [he]; ring⟩

lemma negChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    (∃ x y : ℤ, 0 ≤ x ∧ 0 < y ∧ x ≤ 2*y ∧ (n:ℤ)=6*y^2-x^2) ∨
    (∃ x y : ℤ, (n:ℤ)=x^2-6*y^2) := by
  obtain ⟨x,y,h⟩ := absNorm hn hr
  unfold Pell.Q at h
  rcases le_total 0 (x^2-6*y^2) with hl|hl
  · exact .inr ⟨x,y,by omega⟩
  exact .inl (Pell.bounded hn x y (by omega))

end FourSquareRefinement.Primary
namespace FourSquareRefinement.Primary

def plus (n : ℕ) := n%3=1 ∨ n%9=6
def minus (n : ℕ) := n%3=2 ∨ n%9=6

variable {n : ℕ} {a b : ℤ}

lemma nine (hs : Squarefree n) : ¬9 ∣ n := by
  intro h
  have he := Nat.isUnit_iff.mp (hs 3 h)
  omega

lemma plusResidue (hs : Squarefree n) (he : (n:ℤ)=a^2+6*b^2) : plus n := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  push_cast at h
  have ht : ∀ i j : ZMod 9, (i^2+6*j^2).val%3=1 ∨ (i^2+6*j^2).val=6 ∨
      (i^2+6*j^2).val=0 := by decide +kernel
  specialize ht a b
  rw [← h,ZMod.val_natCast] at ht
  have := nine hs
  unfold plus
  omega

lemma minusResidue (hs : Squarefree n) (he : (n:ℤ)=6*b^2-a^2) : minus n := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  push_cast at h
  have ht : ∀ i j : ZMod 9, (6*j^2-i^2).val%3=2 ∨ (6*j^2-i^2).val=6 ∨
      (6*j^2-i^2).val=0 := by decide +kernel
  specialize ht a b
  rw [← h,ZMod.val_natCast] at ht
  have := nine hs
  unfold minus
  omega

lemma notPlus (he : (n:ℤ)=2*a^2+3*b^2) : ¬plus n ∧ n%8≠7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  have ht : ∀ i j : ZMod 9, (2*i^2+3*j^2).val%3≠1 ∧ (2*i^2+3*j^2).val≠6 := by decide +kernel
  have hu : ∀ i j : ZMod 8, (2*i^2+3*j^2).val≠7 := by decide +kernel
  specialize ht a b
  specialize hu a b
  rw [← h,ZMod.val_natCast] at ht
  rw [← h',ZMod.val_natCast] at hu
  unfold plus
  omega

lemma notMinus (he : (n:ℤ)=a^2-6*b^2) : ¬minus n ∧ n%8≠7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  have ht : ∀ i j : ZMod 9, (i^2-6*j^2).val%3≠2 ∧ (i^2-6*j^2).val≠6 := by decide +kernel
  have hu : ∀ i j : ZMod 8, (i^2-6*j^2).val≠7 := by decide +kernel
  specialize ht a b
  specialize hu a b
  rw [← h,ZMod.val_natCast] at ht
  rw [← h',ZMod.val_natCast] at hu
  unfold minus
  omega

end FourSquareRefinement.Primary
namespace FourSquareRefinement.Primary
variable {n : ℕ}

def Positive (n : ℕ) := ∃ a b : ℤ, (n:ℤ)=a^2+6*b^2
def Negative (n : ℕ) := ∃ a b : ℤ, 0 ≤ a ∧ 0 < b ∧ a ≤ 2*b ∧ (n:ℤ)=6*b^2-a^2

lemma positive (hn : 0<n) (hr : IsSquare (-6:ZMod n)) (ha : plus n ∨ n%8=7) :
    Positive n := by
  refine (posChoice hn hr).resolve_right ?_
  rintro ⟨x,y,he⟩
  exact ha.elim (notPlus he).1 (notPlus he).2

lemma negative (hn : 0<n) (hr : IsSquare (6:ZMod n)) (ha : minus n ∨ n%8=7) :
    Negative n := by
  refine (negChoice hn hr).resolve_right ?_
  rintro ⟨x,y,he⟩
  exact ha.elim (notMinus he).1 (notMinus he).2

theorem posIff (hs : Squarefree n) : Positive n ↔ IsSquare (-6:ZMod n) ∧ plus n := by
  constructor
  · rintro ⟨x,y,he⟩
    have hr := Core.roots (a:=x) (b:=y) (d:=6) hs (by decide : (1:ℤ)≠0) (by simpa using he.symm)
    exact ⟨by simpa using hr,plusResidue hs he⟩
  exact fun ⟨hr,ha⟩ => positive (Nat.pos_of_ne_zero hs.ne_zero) hr (.inl ha)

theorem negIff (hs : Squarefree n) : Negative n ↔ IsSquare (6:ZMod n) ∧ minus n := by
  constructor
  · rintro ⟨x,y,_,_,_,he⟩
    refine ⟨?_,minusResidue hs he⟩
    suffices h : IsSquare ((6:ℤ):ZMod n) by simpa using h
    apply localRoots hs
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) he
    push_cast at ht ⊢
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at ht
    have hy : (y:ZMod p) ≠ 0 := by
      intro h
      have hx : (x:ZMod p)=0 := sq_eq_zero_iff.mp (by simpa [h] using ht.symm)
      exact Triple.notBoth hs he hp hx h
    exact ⟨(x:ZMod p)/y,by rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hy)]; linear_combination -ht⟩
  exact fun ⟨hr,ha⟩ => negative (Nat.pos_of_ne_zero hs.ne_zero) hr (.inl ha)

theorem inertPair (hs : Squarefree n) (h₈ : n%8=7) (hp : ¬Positive n) (hm : ¬Negative n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
      ¬IsSquare (-6:ZMod p) ∧ ¬IsSquare (6:ZMod q) := by
  have hn := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨p,hp',hd,hi⟩ := primeObstruction hs (-6) (fun h => hp (positive hn (by simpa using h) (.inr h₈)))
  obtain ⟨q,hq',he,hj⟩ := primeObstruction hs 6 (fun h => hm (negative hn (by simpa using h) (.inr h₈)))
  exact ⟨p,q,hp',hq',hd,he,by simpa using hi,by simpa using hj⟩

end FourSquareRefinement.Primary
namespace FourSquareRefinement.Blade

def P (δ r s : ℤ) (f : Spin) := r*(f.a^2-δ*f.b^2)-2*δ*s*f.a*f.b
def Q (δ r s : ℤ) (f : Spin) := s*(f.a^2-δ*f.b^2)+2*r*f.a*f.b
def R (δ r s : ℤ) (f : Spin) := r*(f.c^2-δ*f.d^2)+2*δ*s*f.c*f.d
def S (δ r s : ℤ) (f : Spin) := s*(f.c^2-δ*f.d^2)-2*r*f.c*f.d
def T (δ r s : ℤ) (f : Spin) :=
  r*(f.a*f.c+δ*f.b*f.d)+δ*s*(f.a*f.d-f.b*f.c)
def W (δ r s : ℤ) (f : Spin) :=
  r*(f.a*f.d-f.b*f.c)-s*(f.a*f.c+δ*f.b*f.d)

def Chart (δ r s : ℤ) (f : Spin) (k : ℤ) (q : Grid) :=
  Inc f (coords δ (k*r) (k*s) q)

variable (δ r s : ℤ) (f : Spin)

lemma firstChart : Chart δ r s f (axis δ f).A
    ⟨0,W δ r s f,P δ r s f,-R δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,W,P,R]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma secondChart : Chart δ r s f (axis δ f).E
    ⟨-W δ r s f,0,Q δ r s f,S δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,W,Q,S]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma thirdChart : Chart δ r s f (axis δ f).U
    ⟨-P δ r s f,-Q δ r s f,0,-2*T δ r s f⟩ := by
  simp only [Chart,Inc,coords,axis,P,Q,T]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma fourthChart : Chart δ r s f (axis δ f).V
    ⟨R δ r s f,-S δ r s f,2*T δ r s f,0⟩ := by
  simp only [Chart,Inc,coords,axis,R,S,T]
  exact ⟨by ring,by ring,by ring,by ring⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

variable {b : Bool} {f p q : Spin} {r s t u k : ℤ}

lemma dilateOn (hk : k≠0) : On b (k*r) (k*s) f (mul p k) ↔ On b r s f p := by
  have h : row b (mul p k)=times (row b p) k := by
    cases b <;> simp [row,grid,frame,plus,minus,mul,times] <;> ring_nf <;> simp
  unfold On
  rw [h]
  simp only [Inc,coords,times]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hk
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  rintro ⟨h1,h2,h3,h4⟩
  exact ⟨by linear_combination k*h1,by linear_combination k*h2,
    by linear_combination k*h3,by linear_combination k*h4⟩

lemma On.mixOn (hp : On b r s f p) (hq : On b t u f q) (k : ℤ) :
    On b (r+k*t) (s+k*u) f (step p q k) := by
  unfold On at *
  rw [stepRow]
  simp only [Inc,coords] at *
  obtain ⟨h1,h2,h3,h4⟩ := hp
  obtain ⟨g1,g2,g3,g4⟩ := hq
  exact ⟨by linear_combination h1+k*g1,by linear_combination h2+k*g2,
    by linear_combination h3+k*g3,by linear_combination h4+k*g4⟩

lemma Chart.rawOn {l : Grid} (h : Chart (signs b) r s f k l) :
    On b (4*(k*r)) (4*(k*s)) f (raw b l) := by
  rw [On,rowRaw]
  simp only [Chart,Inc,coords,times] at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨by linear_combination 8*h1,by linear_combination 8*h2,
    by linear_combination 8*h3,by linear_combination 8*h4⟩

def Origin (b : Bool) (r s : ℤ) (f : Spin) (k : ℤ) := ∃ p, On b (k*r) (k*s) f p

lemma Origin.mix (h : Origin b r s f k) (h' : Origin b r s f t) (z : ℤ) :
    Origin b r s f (k+z*t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨_,by rw [add_mul,add_mul, mul_assoc z,mul_assoc z]; exact hp.mixOn hq z⟩

lemma Chart.correct {l : Grid} (h : Chart (signs b) r s f k l)
    (t : ℤ) (hp : ∃ p, step (raw b l) (raw b (axis (signs b) f)) (2*t)=mul p 4) :
    Origin b r s f k := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨p,(dilateOn (by decide : (4:ℤ)≠0)).mp ?_⟩
  rw [← hp]
  exact h.rawOn.stepOn (onRaw (axisInc _ _)) _

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

lemma fourDiv {p : Spin} (h1 : 4 ∣ p.a) (h2 : 4 ∣ p.b) (h3 : 4 ∣ p.c) (h4 : 4 ∣ p.d) :
    ∃ q, p = mul q 4 := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  obtain ⟨z,hz⟩ := h3
  obtain ⟨w,hw⟩ := h4
  cases p
  exact ⟨⟨x,y,z,w⟩,by simp only [mul,Spin.mk.injEq]; exact ⟨hx,hy,hz,hw⟩⟩

lemma plusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y+t*l.V) :
    ∃ p, step (raw true ⟨A,E,2*X,2*Y⟩) (raw true l) (2*t)=mul p 4 := by
  obtain ⟨m,hm⟩ := h
  apply fourDiv <;> simp only [step,Spin.addMul,raw,if_true]
  · exact ⟨A+2*t*l.A,by ring⟩
  · exact ⟨X+E+t*l.U+2*t*l.E+m,by linear_combination 2*hm⟩
  · exact ⟨X-E+t*l.U-2*t*l.E+m,by linear_combination 2*hm⟩
  · exact ⟨-X-t*l.U+m,by linear_combination 2*hm⟩

lemma minusEven (A E X Y t : ℤ) (l : Grid) (h : 2 ∣ Y-X+A+t*(l.V-l.U)) :
    ∃ p, step (raw false ⟨A,E,2*X,2*Y⟩) (raw false l) (2*t)=mul p 4 := by
  obtain ⟨m,hm⟩ := h
  apply fourDiv <;> simp only [step,Spin.addMul,raw,Bool.false_eq_true,if_false]
  · exact ⟨X+Y+t*(l.U+l.V),by ring⟩
  · exact ⟨E+2*t*l.E+t*l.A+m,by linear_combination 2*hm⟩
  · exact ⟨E+2*t*l.E-t*l.A-m,by linear_combination -2*hm⟩
  · exact ⟨-A-t*l.A+m,by linear_combination 2*hm⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

lemma parity {x : ℤ} (h : (x : ZMod 2)=0) : 2 ∣ x := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h

variable (b : Bool) (r s : ℤ) (f : Spin)

lemma originU : Origin b r s f (axis (signs b) f).U := by
  apply Chart.correct (thirdChart _ _ _ _)
    (if b then r*f.a*f.c else r*f.a*(f.a+f.c))
  rw [show (-2:ℤ)*T (signs b) r s f=2*(-T (signs b) r s f) by ring]
  cases b
  · apply minusEven _ _ 0 _ _
    apply parity
    simp only [signs,Bool.false_eq_true,if_false,T,P,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    rw [show (12:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))-i*a^2+i*a*(a+c)*(c^2-a^2)=0 := by decide +kernel
    linear_combination h f.a f.c r
  · apply plusEven _ _ 0 _ _
    apply parity
    simp only [signs,if_true,T,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))+i*a*c*c^2=0 := by decide +kernel
    linear_combination h f.a f.c r

lemma originV : Origin b r s f (axis (signs b) f).V := by
  apply Chart.correct (fourthChart _ _ _ _)
    (if b then 0 else r*f.c*(f.a+f.c))
  cases b
  · apply minusEven _ _ _ 0 _
    apply parity
    simp only [signs,Bool.false_eq_true,if_false,T,R,axis]
    push_cast
    rw [show (6:ZMod 2)=0 by decide]
    rw [show (12:ZMod 2)=0 by decide]
    have h : ∀ a c i : ZMod 2, -(i*(a*c))+i*c^2+i*c*(a+c)*(c^2-a^2)=0 := by decide +kernel
    linear_combination h f.a f.c r
  · apply plusEven _ _ _ 0 _
    simp

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {b : Bool} {r s : ℤ} {f : Spin}

lemma originZero : Origin b r s f 0 := by
  simpa [Origin] using (show ∃ p, On b 0 0 f p from ⟨_,onRaw (axisInc _ _)⟩)

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

def Regular (b : Bool) (f : Spin) := Primitive f ∧
  ∀ p : ℕ, p.Prime → 3 < p → (p:ℤ) ∣ (axis (signs b) f).A →
    (p:ℤ) ∣ (axis (signs b) f).E → (p:ℤ) ∣ (axis (signs b) f).U →
    (p:ℤ) ∣ (axis (signs b) f).V → False

variable {b : Bool} {f : Spin} {r s : ℤ}

lemma noCommon (hf : Primitive f) {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ f.a) (hb : (p:ℤ) ∣ f.b) (hc : (p:ℤ) ∣ f.c) (hd : (p:ℤ) ∣ f.d) : False := by
  obtain ⟨x,y,z,w,h⟩ := hf
  have ht := dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right ha x)
    (dvd_mul_of_dvd_right hb y)) (dvd_mul_of_dvd_right hc z)) (dvd_mul_of_dvd_right hd w)
  rw [h] at ht
  exact hp.not_dvd_one (by exact_mod_cast ht)

lemma posOrigin (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m := by
  have h {u : ℤ} (hu : u≠0) (ho : Origin b r s f u) :
      ∃ m : ℕ, 0 < m ∧ Origin b r s f m := by
    refine ⟨u.natAbs,Int.natAbs_pos.mpr hu,?_⟩
    rw [Int.natCast_natAbs]
    rcases lt_or_gt_of_ne hu with hl|hl
    · rw [abs_of_neg hl]
      simpa using originZero.mix ho (-1)
    rwa [abs_of_pos hl]
  rcases axisNZ hf b with hu|hv
  · exact h hu (originU _ _ _ _)
  exact h hv (originV _ _ _ _)

lemma generator (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m ∧ ∀ k : ℤ, Origin b r s f k → (m:ℤ) ∣ k := by
  classical
  have h := posOrigin hf b r s
  obtain ⟨hm,ho⟩ := Nat.find_spec h
  refine ⟨_,hm,ho,?_⟩
  intro k hk
  have hp : (0:ℤ)<Nat.find h := by omega
  have hl := Int.emod_nonneg k hp.ne'
  have hu := Int.emod_lt_of_pos k hp
  apply Int.dvd_of_emod_eq_zero
  by_contra hn
  apply Nat.find_min h (show (k%(Nat.find h:ℤ)).toNat<Nat.find h by omega)
  refine ⟨by omega,?_⟩
  rw [Int.toNat_of_nonneg hl,Int.emod_def,sub_eq_add_neg,mul_comm (Nat.find h:ℤ),← neg_mul]
  exact hk.mix ho _

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {b : Bool} {f : Spin} {r s : ℤ}

lemma twistReg {k h x y j : ℤ} (hh : h≠0) (he : signs b=k*h)
    (ha : f.a=k*x) (hc : f.c=k*y)
    (ho : Origin b (-r) (-s) ⟨h*f.b,-x,-h*f.d,y⟩ j) :
    Origin b r s f j := by
  obtain ⟨p,hp⟩ := ho
  refine ⟨p,?_⟩
  simp only [On,Inc,coords,ha,hc,he] at hp ⊢
  obtain ⟨h1,h2,h3,h4⟩ := hp
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination k*h2
  · apply mul_left_cancel₀ hh
    linear_combination -h1
  · linear_combination -k*h4
  · apply mul_left_cancel₀ hh
    linear_combination h3

lemma signFactor {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (b : Bool) :
    ∃ h : ℤ, signs b=p*h ∧ ¬(p:ℤ) ∣ h := by
  have := hp.two_le
  have h : p=2 ∨ p=3 := by omega
  rcases h with rfl|rfl <;> cases b
  · exact ⟨-3,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨-2,by decide⟩
  · exact ⟨2,by decide⟩

lemma smallReg {p : ℕ} (hp : p.Prime) (hle : p ≤ 3) (hf : Primitive f)
    (h : ∀ k : ℤ, Origin b r s f k → (p:ℤ) ∣ k) : False := by
  obtain ⟨j,he,hj⟩ := signFactor hp hle b
  have hd : (p:ℤ) ∣ signs b := ⟨_,he⟩
  have h0 : j≠0 := fun h => hj (h.symm ▸ dvd_zero _)
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hs (a c : ℤ) (hu : (p:ℤ) ∣ a^2+signs b*c^2) : (p:ℤ) ∣ a :=
    hpr.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_of_dvd_left hd (c^2))).mp hu)
  have ha := hs f.a f.b (h _ (originU _ _ _ _))
  have hc := hs f.c f.d (h _ (originV _ _ _ _))
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  refine noCommon hf hp ⟨x,hx⟩ ?_ ⟨y,hy⟩ ?_
  · exact (hpr.dvd_or_dvd (hs (j*f.b) (-x)
      (h _ (twistReg h0 he hx hy (originU _ _ _ _))))).resolve_left hj
  exact (hpr.dvd_or_dvd (hs (-j*f.d) y
    (h _ (twistReg h0 he hx hy (originV _ _ _ _))))).resolve_left
      (by simpa using hj)

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {b : Bool} {f : Spin}

lemma Primitive.posWt (hf : Primitive f) : 0 < wt f := by
  obtain ⟨x,y,z,w,h⟩ := hf
  by_contra! hl
  unfold wt at hl
  have ha : f.a=0 := by nlinarith
  have hb : f.b=0 := by nlinarith
  have hc : f.c=0 := by nlinarith
  have hd : f.d=0 := by nlinarith
  simp [ha,hb,hc,hd] at h

lemma notTwo {p : ℕ} (hp : 3 < p) : ¬(p:ℤ) ∣ 2 :=
  fun h => by have := Int.le_of_dvd (by decide : (0:ℤ)<2) h; omega

theorem Regular.origin (hf : Regular b f) (r s : ℤ) : ∃ p, On b r s f p := by
  obtain ⟨m,hm,ho,hdiv⟩ := generator hf.1.posWt b r s
  suffices he : m=1 by simpa [Origin,he] using ho
  by_contra hne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  have h : ∀ k : ℤ, Origin b r s f k → (p:ℤ) ∣ k :=
    fun k hk => dvd_trans (by exact_mod_cast hd : (p:ℤ) ∣ m) (hdiv k hk)
  rcases le_or_gt p 3 with hl|hl
  · exact smallReg hp hl hf.1 h
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hu : ¬(p:ℤ) ∣ 4 := by
    rw [show (4:ℤ)=2^2 by decide]
    exact fun he => notTwo hl (hpr.dvd_of_dvd_pow he)
  apply hf.2 p hp hl _ _ (h _ (originU _ _ _ _)) (h _ (originV _ _ _ _))
  · apply (hpr.dvd_or_dvd (h (4*(axis (signs b) f).A) _)).resolve_left hu
    exact ⟨_,by rw [mul_assoc,mul_assoc]; exact (firstChart _ _ _ _).rawOn⟩
  · apply (hpr.dvd_or_dvd (h (4*(axis (signs b) f).E) _)).resolve_left hu
    exact ⟨_,by rw [mul_assoc,mul_assoc]; exact (secondChart _ _ _ _).rawOn⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {δ r s : ℤ} {f : Spin} {l : Grid}

lemma back (h : Inc f (coords δ (2*r) (2*s) l)) :
    2*P δ r s f=l.U*(axis δ f).A-(axis δ f).U*l.A ∧
    2*Q δ r s f=l.U*(axis δ f).E-(axis δ f).U*l.E ∧
    2*R δ r s f=(axis δ f).V*l.A-l.V*(axis δ f).A ∧
    2*S δ r s f=l.V*(axis δ f).E-(axis δ f).V*l.E := by
  simp only [Inc,coords] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [P,Q,R,S,axis]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -f.a*h1+δ*f.b*h2
  · linear_combination -f.b*h1-f.a*h2
  · linear_combination -f.c*h3+δ*f.d*h4
  · linear_combination f.d*h3+f.c*h4

lemma backNorm {p : ℤ} (h : Inc f (coords δ (2*r) (2*s) l))
    (ha : p ∣ (axis δ f).A) (he : p ∣ (axis δ f).E)
    (hu : p ∣ (axis δ f).U) (hv : p ∣ (axis δ f).V) :
    p ∣ 2*(r^2+δ*s^2)*(f.a^2-δ*f.b^2) ∧
    p ∣ 2*(r^2+δ*s^2)*(f.c^2-δ*f.d^2) := by
  obtain ⟨h1,h2,h3,h4⟩ := back h
  constructor
  · rw [show 2*(r^2+δ*s^2)*(f.a^2-δ*f.b^2)=r*(2*P δ r s f)+δ*s*(2*Q δ r s f) by
      unfold P Q; ring,h1,h2]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ha _)
      (dvd_mul_of_dvd_left hu _)) _) (dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hu _)) _)
  rw [show 2*(r^2+δ*s^2)*(f.c^2-δ*f.d^2)=r*(2*R δ r s f)+δ*s*(2*S δ r s f) by
    unfold R S; ring,h3,h4]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hv _)
    (dvd_mul_of_dvd_right ha _)) _) (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hv _)) _)

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

variable {b : Bool} {r s : ℤ} {f : Spin} {p : ℕ} {l : Grid}

lemma vanish (hp : p.Prime) (hl : 3 < p)
    (hn : ¬(p:ℤ) ∣ r^2+signs b*s^2) (x y : ℤ)
    (hu : (p:ℤ) ∣ x^2+signs b*y^2)
    (he : (p:ℤ) ∣ 2*(r^2+signs b*s^2)*(x^2-signs b*y^2)) :
    (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have h2 := notTwo hl
  have h6 : ¬(p:ℤ) ∣ 6 := by
    rw [show (6:ℤ)=2*3 by decide]
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<3) ((hpr.dvd_or_dvd h).resolve_left h2)
    omega
  have hd : ¬(p:ℤ) ∣ signs b := by cases b <;> simpa [signs] using h6
  have hv := (hpr.dvd_or_dvd he).resolve_left
    (fun h => hn ((hpr.dvd_or_dvd h).resolve_left h2))
  have hx := dvd_add hu hv
  rw [show x^2+signs b*y^2+(x^2-signs b*y^2)=2*x^2 by ring] at hx
  have hx' := (hpr.dvd_or_dvd hx).resolve_left h2
  exact ⟨hpr.dvd_of_dvd_pow hx',hpr.dvd_of_dvd_pow
    ((hpr.dvd_or_dvd ((dvd_add_right hx').mp hu)).resolve_left hd)⟩

lemma common (hp : p.Prime) (hl : 3 < p) (hf : Primitive f)
    (h : Inc f (coords (signs b) (2*r) (2*s) l))
    (ha : (p:ℤ) ∣ (axis (signs b) f).A) (he : (p:ℤ) ∣ (axis (signs b) f).E)
    (hu : (p:ℤ) ∣ (axis (signs b) f).U) (hv : (p:ℤ) ∣ (axis (signs b) f).V) :
    (p:ℤ) ∣ r^2+signs b*s^2 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := backNorm h ha he hu hv
  obtain ⟨ha,hb⟩ := vanish hp hl hn f.a f.b hu h1
  obtain ⟨hc,hd⟩ := vanish hp hl hn f.c f.d hv h2
  exact noCommon hf hp ha hb hc hd

lemma commonBound (hf : 0 < wt f)
    (hu : (p:ℤ) ∣ (axis (signs b) f).U) (hv : (p:ℤ) ∣ (axis (signs b) f).V) :
    (p:ℤ) ≤ wt f := by
  rcases axisNZ hf b with h|h
  · apply le_trans (Int.le_of_dvd (abs_pos.mpr h) (show (p:ℤ) ∣ |(axis (signs b) f).U| by rcases abs_choice (axis (signs b) f).U with he|he <;> simp [he,hu]))
    cases b <;> simp only [axis,signs,wt,if_true,Bool.false_eq_true,if_false,abs_le] <;>
      constructor <;> nlinarith
  apply le_trans (Int.le_of_dvd (abs_pos.mpr h) (show (p:ℤ) ∣ |(axis (signs b) f).V| by rcases abs_choice (axis (signs b) f).V with he|he <;> simp [he,hv]))
  cases b <;> simp only [axis,signs,wt,if_true,Bool.false_eq_true,if_false,abs_le] <;>
    constructor <;> nlinarith

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

variable {n : ℕ} {b : Bool} {r s : ℤ} {f : Spin} {p : Frame}

lemma normalize (hf : 0 < wt f) (ht : test b r s f p) :
    ∃ g, Primitive g ∧ wt g ≤ wt f ∧ test b r s g p := by
  obtain ⟨g,hg,k,hk⟩ := splitFour f
  subst f
  have hh : wt (mul g k)=k^2*wt g := by simp only [wt,mul]; ring
  rw [hh] at hf ⊢
  have h0 : k≠0 := by intro h; simp [h] at hf
  refine ⟨g,hg,le_mul_of_one_le_left hg.posWt.le (by
    have := sq_pos_of_ne_zero h0; omega),?_⟩
  simp only [test,Inc,mul] at ht ⊢
  obtain ⟨h1,h2,h3,h4⟩ := ht
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

lemma isRegular (hn : n.Prime) (h : 768<n) (he : |r^2+signs b*s^2|=(n:ℤ))
    (hf : Primitive f) (hw : wt f^2 ≤ cap b*n) (ht : test b r s f p) :
    Regular b f := by
  refine ⟨hf,?_⟩
  intro q hq hl ha hE hu hv
  have hd := common hq hl hf ht ha hE hu hv
  have hd' : (q:ℤ) ∣ (n:ℤ) := by
    rw [← he]
    rcases abs_choice (r^2+signs b*s^2) with ha|ha <;> rw [ha]
    · exact hd
    exact dvd_neg.mpr hd
  have hq' := (Nat.prime_dvd_prime_iff_eq hq hn).mp (by exact_mod_cast hd')
  subst q
  have hc : cap b ≤ 768 := by cases b <;> decide
  have hlt : cap b < (n:ℤ) := by omega
  have hm := commonBound hf.posWt hu hv
  nlinarith [mul_lt_mul_of_pos_right hlt (by omega : (0:ℤ)<n)]

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade

variable {n : ℕ} {b : Bool} {r s : ℤ} {f : Spin}

noncomputable def Regular.axisDir (h : Regular b f) := Classical.choose (direction b h.1.posWt)
noncomputable def Regular.unitR (h : Regular b f) := Classical.choose (h.origin 1 0)
noncomputable def Regular.unitS (h : Regular b f) := Classical.choose (h.origin 0 1)
noncomputable def Regular.base (h : Regular b f) (r s : ℤ) :=
  step (mul h.unitR r) h.unitS s

lemma Regular.baseOn (h : Regular b f) (r s : ℤ) : On b r s f (h.base r s) := by
  have hr : On b 1 0 f h.unitR := Classical.choose_spec (h.origin 1 0)
  have hs : On b 0 1 f h.unitS := Classical.choose_spec (h.origin 0 1)
  have hz : On b 0 0 f (mul f 0) := by
    cases b <;> simp [On,Inc,coords,row,grid,plus,minus,frame,mul]
  have h1 : On b r 0 f (mul h.unitR r) := by
    simpa [step,Spin.addMul,mul] using hz.mixOn hr r
  simpa [base] using h1.mixOn hs s

def RegularSearch (n : ℕ) (b : Bool) (r s : ℤ) :=
  ∃ (f : Spin) (h : Regular b f), wt f^2 ≤ cap b*n ∧
    ellipse n b (h.base r s) h.axisDir

lemma regularIff (hn : n.Prime) (h : 768<n) (he : |r^2+signs b*s^2|=(n:ℤ)) :
    FromLine n b r s ↔ RegularSearch n b r s := by
  constructor
  · rintro ⟨g,hg,hw,p,hp,hr⟩
    obtain ⟨f,hf,hl,ht⟩ := normalize hg hp
    have hb := (pow_le_pow_left₀ hf.posWt.le hl 2).trans hw
    have hf' := isRegular hn h he hf hb ht
    exact ⟨f,hf',hb,(ellipseFixed hf.posWt (Classical.choose_spec (direction b hf.posWt))
      (hf'.baseOn r s)).mpr ⟨p,ht,hr⟩⟩
  rintro ⟨f,hf,hw,hq⟩
  exact ⟨f,hf.1.posWt,hw,(ellipseFixed hf.1.posWt
    (Classical.choose_spec (direction b hf.1.posWt)) (hf.baseOn r s)).mp hq⟩

theorem primePlus (hn : n.Prime) (h : 768<n) (he : (n:ℤ)=r^2+6*s^2) :
    Good n ↔ RegularSearch n true r s :=
  (plusIff hn.pos he).trans (regularIff hn h (by simp [signs,← he]))

theorem primeMinus (hn : n.Prime) (h : 768<n) (he : (n:ℤ)=6*s^2-r^2)
    (hb : r^2 ≤ 4*s^2) : Good n ↔ RegularSearch n false r s :=
  (minusIff hn.pos he hb).trans (regularIff hn h (by
    rw [show r^2+signs false*s^2=-(n:ℤ) by simp only [signs,he,if_false,Bool.false_eq_true]; ring,
      abs_neg,abs_of_nonneg (by omega : (0:ℤ)≤n)]))

end FourSquareRefinement.Blade






namespace FourSquareRefinement.Blade

def RNorm (c h : ℚ) := ∃ x y : ℚ, x^2+c*y^2=h
variable {c h a k : ℚ}

lemma RNorm.mul (ha : RNorm c a) (hh : RNorm c h) : RNorm c (a*h) := by
  obtain ⟨x,y,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hh
  exact ⟨x*u-c*y*v,x*v+y*u,by ring⟩

lemma RNorm.cancel (ha : RNorm c a) (hn : a≠0) : RNorm c (a*h) ↔ RNorm c h := by
  refine ⟨?_,ha.mul⟩
  intro hh
  obtain ⟨x,y,hxy⟩ := ha.mul hh
  refine ⟨x/a,y/a,?_⟩
  field_simp
  linear_combination hxy

lemma RNorm.swap (hh : RNorm c h) (hn : h≠0) : RNorm (-h) (-c) := by
  obtain ⟨x,y,rfl⟩ := hh
  by_cases hy : y=0
  · subst y
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero,
      pow_eq_zero_iff] at hn
    refine ⟨(1-c)/2,(1+c)/(2*x),?_⟩
    field_simp
    ring
  refine ⟨x/y,1/y,?_⟩
  field_simp
  ring

lemma RNorm.iffSwap (hc : c≠0) (hh : h≠0) : RNorm c h ↔ RNorm (-h) (-c) := by
  exact ⟨fun g => g.swap hh,fun g => by simpa using g.swap (neg_ne_zero.mpr hc)⟩

lemma RNorm.switch (hh : h≠0) (hc : c≠0) (hk : k≠0)
    (he : RNorm (c*k) h) : RNorm c h ↔ RNorm (-k) h := by
  rw [iffSwap hc hh, iffSwap (neg_ne_zero.mpr hk) hh, neg_neg]
  have hi := he.swap hh
  rw [← neg_mul] at hi
  constructor
  · intro h1
    exact (h1.cancel (neg_ne_zero.mpr hc)).mp hi
  intro h1
  rw [mul_comm] at hi
  exact (h1.cancel hk).mp hi

end FourSquareRefinement.Blade


namespace FourSquareRefinement.Blade
lemma RNorm.ofInt {x y h c : ℤ} (he : h=x^2+c*y^2) : RNorm c h :=
  ⟨x,y,by exact_mod_cast he.symm⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {D k n : ℕ}

lemma RNorm.denom {d h : ℤ} (he : RNorm d h) :
    ∃ x y m : ℤ, m≠0 ∧ x^2+d*y^2=h*m^2 := by
  obtain ⟨a,b,ha⟩ := he
  refine ⟨a.num*b.den,b.num*a.den,(a.den:ℤ)*b.den,by
    have := a.den_pos; have := b.den_pos; positivity,?_⟩
  have ha' : (a.num:ℚ) = a*a.den := (div_eq_iff (by positivity)).mp a.num_div_den
  have hb' : (b.num:ℚ) = b*b.den := (div_eq_iff (by positivity)).mp b.num_div_den
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [ha',hb']
  linear_combination (a.den:ℚ)^2*(b.den:ℚ)^2*ha

lemma RNorm.roots {d : ℤ} (hn : Squarefree n) (he : RNorm d n) :
    IsSquare ((-d:ℤ):ZMod n) := by
  obtain ⟨x,y,m,hm,h⟩ := RNorm.denom (d:=d) (h:=n) (by simpa using he)
  exact Core.roots hn hm h

lemma RNorm.diagonal (hk : 0<k) (hs : Squarefree (k*D)) (h : RNorm D k) :
    IsSquare ((k:ℕ):ZMod (k*D)) := by
  have h₁ : RNorm (-(k:ℚ)) (-(k:ℚ)) := ⟨0,1,by ring⟩
  have h₂ := h₁.mul (h.swap (by positivity))
  rw [neg_mul_neg] at h₂
  simpa using RNorm.roots (d:=-(k:ℤ)) hs (by simpa using h₂)

lemma RNorm.takeCoeff {a c n k : ℤ} (hn : n≠0) (h : RNorm D n)
    (he : a*n=c^2+(D:ℤ)*k^2) : RNorm D a := by
  have ht := RNorm.ofInt he
  push_cast at ht
  rw [mul_comm] at ht
  exact (h.cancel (by exact_mod_cast hn)).mp ht

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {D k n : ℕ}

lemma RNorm.localDiag {p : ℕ} (hk : 0<k) (hs : Squarefree (k*D)) (hp : p ∣ k*D)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k := by
  intro h
  apply hl
  simpa using (h.diagonal hk hs).map (ZMod.castHom hp (ZMod p))

lemma RNorm.ramified {p : ℕ} (hk : 0<k) (hp : Squarefree p) (hd : D=p*k)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k := by
  intro h
  have h₁ : RNorm (-(k:ℚ)) (-(k:ℚ)) := ⟨0,1,by ring⟩
  have h₂ := h₁.mul (h.swap (by positivity))
  rw [hd,Nat.cast_mul,neg_mul_neg,show (k:ℚ)*(p*k)=(k:ℚ)^2*p by ring] at h₂
  have h₃ : RNorm (-(k:ℚ)) (k^2) := ⟨k,0,by ring⟩
  apply hl
  simpa using RNorm.roots (d:=-(k:ℤ)) hp (by simpa using (h₃.cancel (by positivity)).mp h₂)

def simpleD (D : ℕ) := D=3 ∨ D=11 ∨ D=35 ∨ D=51 ∨ D=67 ∨
  D=115 ∨ D=163 ∨ D=187 ∨ D=235 ∨ D=427

def excluded (D k : ℕ) := (D=35 ∧ (k=3 ∨ k=7)) ∨ (D=51 ∧ (k=17 ∨ k=5)) ∨
  (D=115 ∧ (k=23 ∨ k=7)) ∨ (D=187 ∧ (k=17 ∨ k=7)) ∨
  (D=235 ∧ (k=47 ∨ k=13)) ∨ (D=427 ∧ (k=61 ∨ k=17))
instance (D k : ℕ) : Decidable (excluded D k) := by unfold excluded; infer_instance

lemma excludedBad (h : excluded D k) : ¬RNorm D k := by
  rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=3) <;> decide +kernel
  · apply RNorm.localDiag (p:=3) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=11) <;> decide +kernel
  · apply RNorm.localDiag (p:=11) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=7) <;> decide +kernel
  · apply RNorm.localDiag (p:=7) <;> decide +kernel

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {D : ℕ}

def acceptable (D : ℕ) (a c : ℤ) :=
  a=1 ∨ a=4 ∨ c=4 ∨ (2 ∣ a ∧ 2 ∣ c) ∨ excluded D a.toNat ∨ excluded D c.toNat
instance (D : ℕ) (a c : ℤ) : Decidable (acceptable D a c) := by
  unfold acceptable
  infer_instance

set_option maxHeartbeats 1600000 in
lemma dTable (h : simpleD D) : ∀ i : Fin 25, ∀ j : Fin 13,
    let a : ℤ := i.val
    let b : ℤ := j.val
    let c : ℤ := (D+b^2)/a
    0<a → 2*b ≤ a → a ≤ c → a*c=D+b^2 → acceptable D a c := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma simpleClass (h : simpleD D) {a b c : ℤ} (ha : 0<a) (hb : 0≤b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hl : 3*a^2 ≤ 4*D) (he : a*c=D+b^2) :
    acceptable D a c := by
  have hD : D ≤ 427 := by unfold simpleD at h; omega
  have ha' : a ≤ 24 := by nlinarith
  have hh := dTable h ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
  dsimp only at hh
  rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,← he,Int.mul_ediv_cancel_left _ ha.ne'] at hh
  exact hh ha hab hac rfl

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {D n : ℕ}

def rep4 (D n : ℕ) := ∃ x y : ℤ, x^2+D*y^2=4*n

lemma clearCore (h : simpleD D) (hn : n%2=1) (hs : Squarefree n) (hr : RNorm D n) :
    rep4 D n := by
  have hD : 0 < (D:ℤ) := by unfold simpleD at h; omega
  have hi := RNorm.roots (d:=D) hs (by simpa)
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,he⟩ :=
    reducedOfRoot (by omega : 0<n) hD (by simpa using hi)
  have h1 : a*n=(a*u+b*v)^2+D*v^2 := by linear_combination a*he+v^2*hd
  have h2 : c*n=(b*u+c*v)^2+D*u^2 := by linear_combination c*he+u^2*hd
  have hx : RNorm D (n:ℤ) := by simpa
  have hn' : (n:ℤ)≠0 := by omega
  rcases simpleClass h ha hb hab hac hl hd with h|h|h|⟨⟨x,hx⟩,⟨y,hy⟩⟩|h|h
  · subst a
    exact ⟨2*(1*u+b*v),2*v,by linear_combination -4*h1⟩
  · subst a
    exact ⟨_,_,h1.symm⟩
  · subst c
    exact ⟨_,_,h2.symm⟩
  · rw [hx,hy] at he
    have : (2:ℤ) ∣ n := ⟨x*u^2+b*u*v+y*v^2,by rw [he]; ring⟩
    omega
  · apply False.elim
    apply excludedBad h
    rw [← Int.cast_natCast (R:=ℚ) a.toNat,Int.toNat_of_nonneg ha.le]
    exact RNorm.takeCoeff hn' hx h1
  · apply False.elim
    apply excludedBad h
    rw [← Int.cast_natCast (R:=ℚ) c.toNat,Int.toNat_of_nonneg (le_trans ha.le hac)]
    exact RNorm.takeCoeff hn' hx h2

theorem clearNorm (h : simpleD D) (hn : n%2=1) :
    RNorm D n ↔ rep4 D n := by
  constructor
  · intro hr
    obtain ⟨m,g,rfl,hs⟩ := Nat.sq_mul_squarefree n
    have hg : 0<g := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hn
    have hm : m%2=1 := by
      by_contra hu
      have ht := dvd_mul_of_dvd_right (show 2 ∣ m by omega) (g^2)
      omega
    have h1 : RNorm D ((g:ℚ)^2) := ⟨g,0,by ring⟩
    push_cast at hr
    obtain ⟨x,y,he⟩ := clearCore h hm hs ((h1.cancel (by positivity)).mp hr)
    exact ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*he⟩
  rintro ⟨x,y,he⟩
  have ht : (x:ℚ)^2+D*(y:ℚ)^2=4*n := by exact_mod_cast he
  exact ⟨x/2,y/2,by linear_combination ht/4⟩

end FourSquareRefinement.Blade



namespace FourSquareRefinement.Aux35
open Blade

variable {n H : ℕ} {r s M l : ℤ}

def aux (r s : ℤ) := (7*s+r)^2-20*r^2
def offset (r s : ℤ) := -8*r+14*s

lemma normSeven (ho : H%2=1) : RNorm 7 H ↔ ∃ x y : ℤ, x^2+7*y^2=H := by
  constructor
  · intro h
    obtain ⟨x,y,m,hm,he⟩ := RNorm.denom (d:=7) (h:=H) (by simpa)
    obtain ⟨n,g,rfl,hn,_,hr⟩ := Core.extract ho hm he
    obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,h⟩ :=
      reducedOfRoot (by omega : 0<n) (by decide : (0:ℤ)<7) (by simpa using hr)
    have ha' : a ≤ 3 := by nlinarith
    have hb' : b ≤ 1 := by omega
    have ht : (a=1 ∧ b=0 ∧ c=7) ∨ (a=2 ∧ b=1 ∧ c=4) := by
      interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
    rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨g*u,g*v,by push_cast; rw [h]; ring⟩
    have : (2:ℤ) ∣ n := ⟨u^2+u*v+2*v^2,by rw [h]; ring⟩
    omega
  rintro ⟨x,y,he⟩
  exact ⟨x,y,by exact_mod_cast he⟩

lemma switch (ho : H%2=1) (he : (H:ℤ)=aux r s) :
    (∃ x y : ℤ, x^2+7*y^2=H) ↔ ∃ M l : ℤ, M^2+35*l^2=4*aux r s := by
  have h : RNorm (35*(-7)) H := by
    refine ⟨7*s+r,2*r/7,?_⟩
    have ht := congrArg (fun a : ℤ => (a:ℚ)) he
    unfold aux at ht
    push_cast at ht
    linear_combination -ht
  have hh : (H:ℚ)≠0 := by exact_mod_cast (by omega : H≠0)
  have h35 : simpleD 35 := by unfold simpleD; decide
  have h' := RNorm.switch hh (by norm_num : (35:ℚ)≠0) (by norm_num : (-7:ℚ)≠0) h
  rw [← normSeven ho,← he]
  simpa [rep4] using h'.symm.trans (show RNorm 35 H ↔ rep4 35 H from by simpa using clearNorm h35 ho)

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n : ℕ} {r s M l k : ℤ}

lemma clean (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hk : 2*(7*s+r)-M=5*k) :
    Seven.Clean k (2*(7*s+r)+M) (4*r) l := by
  intro q hq hns h1 h2 h3 _
  obtain ⟨ho,h7,_⟩ := Seven.inert hq hns
  have hu : ¬(q:ℤ) ∣ 4 := by
    rw [show (4:ℤ)=2^2 by decide]
    intro h
    have hd : q ∣ 2 := by exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h
    exact ho ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd)
  have hv : ¬(q:ℤ) ∣ 7 := fun h => h7
    ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (by exact_mod_cast h))
  have hpr := Nat.prime_iff_prime_int.mp hq
  have hr := (hpr.dvd_or_dvd h3).resolve_left hu
  have h4 : (q:ℤ) ∣ 4*(7*s+r) := by
    rw [show 4*(7*s+r)=2*(7*s+r)+M+5*k by linarith]
    exact dvd_add h2 (dvd_mul_of_dvd_right h1 _)
  have h5 := (hpr.dvd_or_dvd h4).resolve_left hu
  have h6 := (hpr.dvd_or_dvd ((dvd_add_left hr).mp h5)).resolve_left hv
  exact Triple.notBoth hs hn hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h6)

lemma character (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (he : M^2+35*l^2=4*aux r s) (hk : 2*(7*s+r)-M=5*k) :
    IsSquare (k:ZMod 7) := by
  unfold aux at he
  have hk' : 0 ≤ k := by
    by_contra! h
    nlinarith [sq_nonneg l,sq_nonneg r]
  refine Seven.normSquare k (2*(7*s+r)+M) (4*r) l hk' ?_ (clean hs hn hk)
  apply mul_left_cancel₀ (by decide : (5:ℤ)≠0)
  linear_combination -(2*(7*s+r)+M)*hk-he

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s M l : ℤ}

lemma orientation (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (he : M^2+35*l^2=4*aux r s) (hd : 5 ∣ 2*(7*s+r)-M) :
    (35 ∣ M-offset r s ↔ IsSquare (r:ZMod 7)) := by
  obtain ⟨k,hk⟩ := hd
  have ha := character hs hn hu he hk
  have h₇ : (35 ∣ M-offset r s) ↔ (7 ∣ M+r) := by unfold offset; omega
  have hh : ∀ a b c : ZMod 7, IsSquare c → 2*a-b=5*c → b^2=a^2 →
      (b+a=0 ↔ IsSquare a) := by decide +kernel
  rw [h₇,← show ((7:ℕ):ℤ)=7 by decide,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply hh _ _ _ ha
  · have h := congrArg (fun t : ℤ => (t:ZMod 7)) hk
    push_cast at h
    simpa [show (7:ZMod 7)=0 by decide] using h
  unfold aux at he
  have h := congrArg (fun t : ℤ => (t:ZMod 7)) he
  push_cast at h
  rw [show (7:ZMod 7)=0 by decide,show (35:ZMod 7)=0 by decide] at h
  linear_combination h + (r:ZMod 7)^2*(by decide : (-77:ZMod 7)=0)

lemma orientFive (he : M^2+35*l^2=4*aux r s) :
    5 ∣ 2*(7*s+r)-M ∨ 5 ∣ 2*(7*s+r)-(-M) := by
  rw [sub_neg_eq_add]
  apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_or_dvd
  unfold aux at he
  exact ⟨16*r^2+7*l^2,by linear_combination -he⟩

theorem criterion (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (ho : H%2=1) (hh : (H:ℤ)=aux r s) :
    (∃ M l : ℤ, M^2+35*l^2=4*aux r s ∧ 35 ∣ M-offset r s) ↔
    IsSquare (r:ZMod 7) ∧ ∃ x y : ℤ, x^2+7*y^2=H := by
  constructor
  · rintro ⟨M,l,he,hd⟩
    have ht : 5 ∣ 2*(7*s+r)-M := by unfold offset at hd; omega
    exact ⟨(orientation hs hn hu he ht).mp hd,(switch ho hh).mpr ⟨_,_,he⟩⟩
  rintro ⟨hr,h⟩
  obtain ⟨M,l,he⟩ := (switch ho hh).mp h
  rcases orientFive he with hd|hd
  · exact ⟨M,l,he,(orientation hs hn hu he hd).mpr hr⟩
  have he' : (-M)^2+35*l^2=4*aux r s := by rwa [neg_sq]
  exact ⟨-M,l,he',(orientation hs hn hu he' hd).mpr hr⟩

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s M l : ℤ}

lemma autoSign (hb : 0 ≤ r*(5*r-6*s)) (he : M^2+35*l^2=4*aux r s) :
    (35*l)^2 ≤ (84*s-8*r-M)^2 := by
  unfold aux at he
  nlinarith only [he,hb,sq_nonneg (84*s-8*r-36*M)]

lemma build (hn : (n:ℤ)=6*s^2-r^2) (he : M^2+35*l^2=4*aux r s)
    (hd : 35 ∣ M-offset r s) (hs : (35*l)^2 ≤ (84*s-8*r-M)^2) : Good n := by
  obtain ⟨k,hk⟩ := hd
  unfold offset at hk
  have hm : M= -8*r+14*s+35*k := by omega
  rw [hm] at he hs
  unfold aux at he
  apply Frame.ofReadyMinus (p:=⟨2*(2*s-k),2*s-r+4*k+(-k),2*s-r+4*k-(-k),2*(s-r+k)⟩)
  · simp only [Frame.F]
    linear_combination -4*hn
  refine ⟨2*s-k,s-r+k,2*s-r+4*k,-k,l,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Frame.C]
    linarith
  change l^2 ≤ (2*s-k)^2
  linarith

theorem ofSeven (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hb : 0 ≤ r*(5*r-6*s)) (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H) : Good n := by
  obtain ⟨M,l,he,hd⟩ := (criterion hs hn hu ho hh).mpr ⟨hr,h⟩
  exact build hn he hd (autoSign hb he)

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Blade
variable {a b x y : ℤ} {d e D H : ℕ}

lemma parityPair {c i j : ℤ} (hc : c%2=1) (he : i^2+c*j^2=4*(d:ℤ)) :
    i%2=j%2 := by
  have hh : c*j^2%2=j%2 := by rw [Int.mul_emod,hc,one_mul,Int.emod_emod,Boost.paritySquare]
  have := Boost.paritySquare i
  omega

lemma pairSigns (hc : (D:ℤ)%2=1) (ha : a^2+D*b^2=4*(d:ℤ))
    (hx : x^2+D*y^2=4*(e:ℤ)) :
    ∃ M l : ℤ, 2*M=a*x+D*b*y ∧ 2*l=a*y-b*x ∧ M^2+D*l^2=4*(d:ℤ)*e := by
  have hab := parityPair hc ha
  have hxy := parityPair hc hx
  have hm : 2 ∣ a*x+D*b*y := by
    rw [Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod a,Int.mul_emod (D*b),
      Int.mul_emod (D:ℤ),hc,hab,hxy,one_mul,Int.emod_emod]
    omega
  have hl : 2 ∣ a*y-b*x := by
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod a,Int.mul_emod b,hab,hxy]
    omega
  obtain ⟨M,hM⟩ := hm
  obtain ⟨l,hL⟩ := hl
  refine ⟨M,l,hM.symm,hL.symm,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  rw [show 4*(M^2+D*l^2)=(2*M)^2+D*(2*l)^2 by ring,← hM,← hL]
  linear_combination (x^2+D*y^2)*ha+4*(d:ℤ)*hx

lemma complementRep (hD : simpleD D) (hh : H%2=1) (hr : RNorm D H)
    (he : H=d*e) (ha : a^2+D*b^2=4*(d:ℤ)) : rep4 D e := by
  subst H
  have hd : d%2=1 ∧ e%2=1 := by
    rw [Nat.mul_mod] at hh
    rcases (show d%2=0 ∨ d%2=1 by omega) with h|h <;> rw [h] at hh <;> omega
  have h := (clearNorm hD hd.1).mpr ⟨a,b,ha⟩
  rw [Nat.cast_mul] at hr
  exact (clearNorm hD hd.2).mp ((h.cancel (by exact_mod_cast (by omega : d≠0))).mp hr)

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Blade
variable {a b x y : ℤ} {d e D H : ℕ}

lemma meanBounds (hx : x^2+D*y^2=4*(e:ℤ)) (a b : ℤ) :
    4*min (a^2) (D*b^2)*(e:ℤ) ≤ a^2*x^2+(D*b^2)*(D*y^2) ∧
    a^2*x^2+(D*b^2)*(D*y^2) ≤ 4*max (a^2) (D*b^2)*(e:ℤ) := by
  have h1 := sq_nonneg x
  have h2 : 0 ≤ (D:ℤ)*y^2 := by positivity
  constructor
  · rw [mul_right_comm 4,← hx,mul_comm]
    linear_combination mul_le_mul_of_nonneg_right (min_le_left (a^2) (D*b^2)) h1 +
      mul_le_mul_of_nonneg_right (min_le_right (a^2) (D*b^2)) h2
  rw [mul_right_comm 4,← hx]
  linear_combination mul_le_mul_of_nonneg_right (le_max_left (a^2) (D*b^2)) h1 +
    mul_le_mul_of_nonneg_right (le_max_right (a^2) (D*b^2)) h2

theorem bothBounds (hD : simpleD D) (hh : H%2=1) (hr : RNorm D H)
    (he : H=d*e) (ha : a^2+D*b^2=4*(d:ℤ)) :
    (∃ M l : ℤ, M^2+D*l^2=4*(H:ℤ) ∧ M^2 ≤ max (a^2) (D*b^2)*e) ∧
    (∃ M l : ℤ, M^2+D*l^2=4*(H:ℤ) ∧ min (a^2) (D*b^2)*e ≤ M^2) := by
  obtain ⟨x,y,hx⟩ := complementRep hD hh hr he ha
  have hc : (D:ℤ)%2=1 := by unfold simpleD at hD; omega
  obtain ⟨M,l,hM,_,h⟩ := pairSigns hc ha hx
  obtain ⟨N,j,hN,_,g⟩ := pairSigns (x:=x) (e:=e) (y:=-y) hc ha (by rwa [neg_sq])
  have hu : 2*(M^2+N^2)=a^2*x^2+(D*b^2)*(D*y^2) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    rw [show 2*(2*(M^2+N^2))=(2*M)^2+(2*N)^2 by ring,hM,hN]
    ring
  rw [he,Nat.cast_mul,← mul_assoc]
  obtain ⟨h₁,h₂⟩ := meanBounds hx a b
  rw [← hu] at h₁ h₂
  rcases le_total (M^2) (N^2) with hl|hl
  · exact ⟨⟨M,l,h,by linarith⟩,N,j,g,by linarith⟩
  exact ⟨⟨N,j,g,by linarith⟩,M,l,h,by linarith⟩

end FourSquareRefinement.Blade
namespace FourSquareRefinement.Aux35
open Blade
variable {n H d e : ℕ} {r s M l a b : ℤ}

lemma largeSector (he : M^2+35*l^2=4*aux r s) (hl : 11*aux r s ≤ 10*M^2) :
    (35*l)^2 ≤ (84*s-8*r-M)^2 := by
  unfold aux at *
  nlinarith only [he,hl,sq_nonneg (84*s-8*r-11*M),sq_nonneg (11*r-7*s),
    sq_nonneg l,sq_nonneg M]

lemma large (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (he : M^2+35*l^2=4*aux r s)
    (hl : 11*aux r s ≤ 10*M^2) : Good n := by
  rcases orientFive he with h|h
  · exact build hn he ((orientation hs hn hu he h).mpr hr) (largeSector he hl)
  have he' : (-M)^2+35*l^2=4*aux r s := by rwa [neg_sq]
  exact build hn he' ((orientation hs hn hu he' h).mpr hr) (largeSector he' (by rwa [neg_sq]))

theorem ofFactor (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H)
    (he : H=d*e) (ha : a^2+35*b^2=4*(d:ℤ)) (hb : 11*d ≤ 10*min (a^2) (35*b^2)) :
    Good n := by
  have hD : simpleD 35 := by unfold simpleD; decide
  have hnorm : RNorm (35:ℕ) H := by
    apply (clearNorm hD ho).mpr
    obtain ⟨M,l,hm⟩ := (switch ho hh).mp h
    exact ⟨M,l,by simpa [hh] using hm⟩
  obtain ⟨M,l,hm,hl⟩ := (bothBounds (a:=a) (b:=b) hD ho hnorm he (by simpa using ha)).2
  norm_num at hm hl
  apply large hs hn hu hr (M:=M) (l:=l)
  · rwa [← hh]
  rw [← hh,he,Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_right hb (show (0:ℤ)≤e by omega)]

theorem of29 (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (hr : IsSquare (r:ZMod 7)) (ho : H%2=1)
    (hh : (H:ℤ)=aux r s) (h : ∃ x y : ℤ, x^2+7*y^2=H) (hd : 29 ∣ H) : Good n := by
  obtain ⟨e,he⟩ := hd
  exact ofFactor (a:=9) (b:=1) hs hn hu hr ho hh h he (by decide) (by decide)

end FourSquareRefinement.Aux35




namespace FourSquareRefinement.Aux35
open Blade
variable {N H n q : ℕ} {r s : ℤ}

lemma sevenRep (ho : N%2=1) (hr : IsSquare (-7:ZMod N)) :
    ∃ x y : ℤ, x^2+7*y^2=N := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,h⟩ :=
    reducedOfRoot (by omega : 0<N) (by decide : (0:ℤ)<7) (by simpa using hr)
  have ha' : a ≤ 3 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have ht : (a=1 ∧ b=0 ∧ c=7) ∨ (a=2 ∧ b=1 ∧ c=4) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [h]; ring⟩
  have : (2:ℤ) ∣ N := ⟨u^2+u*v+2*v^2,by rw [h]; ring⟩
  omega

lemma small (hs : Squarefree N) (hr : ¬IsSquare (-7:ZMod N))
    (hu : (N:ZMod 7)≠0) (hh : IsSquare (N:ZMod 7)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬IsSquare (q:ZMod 7) ∧ q^2 ≤ N := by
  obtain ⟨q,hp,hd,hq⟩ := primeObstruction hs (-7) (by simpa using hr)
  have ht : q ≠ 2 := by
    rintro rfl
    exact hq ⟨1,by decide⟩
  have hv : q ≠ 7 := by
    rintro rfl
    exact hq ⟨0,by decide⟩
  have : Fact q.Prime := ⟨hp⟩
  have hns : ¬IsSquare (q:ZMod 7) := mt (Seven.reciprocity ht hv).mpr (by simpa using hq)
  rcases le_or_gt (q^2) N with h|h
  · exact ⟨q,hp,hd,hns,h⟩
  obtain ⟨k,rfl⟩ := hd
  have hlt : k<q := by rw [sq] at h; exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have hk := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  rw [Nat.cast_mul] at hu hh
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hns' : ¬ IsSquare (k:ZMod 7) := fun he =>
    hns (by simpa [right_ne_zero_of_mul hu] using hh.div he)
  obtain ⟨p,hp',hd',hn'⟩ := Seven.factor hns'
  have hl := Nat.le_of_dvd hk hd'
  exact ⟨p,hp',dvd_mul_of_dvd_right hd' _,hn',by rw [sq]; exact Nat.mul_le_mul (by omega) hl⟩

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n H q : ℕ} {r s : ℤ}

lemma split5 (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4)
    (hh : (H:ℤ)=aux r s) (hq : q.Prime) (hd : q ∣ H) (hu : ¬IsSquare (q:ZMod 7)) :
    (q:ZMod 5)=1 ∨ (q:ZMod 5)=4 := by
  have ho := (Seven.inert hq hu).1
  have h7 := (Seven.inert hq hu).2.1
  have he := congrArg (fun z : ℤ => (z:ZMod q)) hh
  unfold aux at he
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at he
  have hq5 : q≠5 := by
    rintro rfl
    have h := congrArg (fun z : ℤ => (z:ZMod 5)) hn
    push_cast at h
    rw [h] at h5
    exact (show ∀ x y : ZMod 5, 0=(7*y+x)^2-20*x^2 →
      ¬(6*y^2-x^2=1 ∨ 6*y^2-x^2=4) by decide) r s he h5
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz (p : ℕ) (hp : p.Prime) (h : q≠p) : (p:ZMod q)≠0 :=
    fun h0 => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h7' : (7:ZMod q)≠0 := by simpa using nz 7 (by decide) h7
  have h2 : (2:ZMod q)≠0 := by simpa using nz 2 (by decide) ho
  have hr : (r:ZMod q)≠0 := by
    intro h
    have h' : (7:ZMod q)*s=0 := by
      apply sq_eq_zero_iff.mp
      simpa [h] using he.symm
    exact Triple.notBoth hs hn hq h ((mul_eq_zero.mp h').resolve_left h7')
  have hc : IsSquare (5:ZMod q) := by
    refine ⟨(7*(s:ZMod q)+r)/(2*r),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero h2 hr))]
    linear_combination he
  have hsq : IsSquare (q:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (by decide) ho).mpr (by simpa using hc)
  have hne : (q:ZMod 5)≠0 := by
    intro h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  exact (show ∀ a : ZMod 5, IsSquare a → a≠0 → a=1 ∨ a=4 by decide) _ hsq hne

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n H q : ℕ} {r s : ℤ}

lemma smallInert (ho : H%2=1) (hh : (H:ℤ)=aux r s) (hr : (r:ZMod 7)≠0)
    (hf : ¬∃ x y : ℤ, x^2+7*y^2=H) :
    ∃ q : ℕ, q.Prime ∧ q ∣ H ∧ ¬IsSquare (q:ZMod 7) ∧ q^2 ≤ H ∧
      ¬ Even (padicValNat q H) := by
  obtain ⟨N,g,rfl,hs⟩ := Nat.sq_mul_squarefree H
  have hg : g≠0 := by intro h; subst g; simp at ho
  have hN : N%2=1 := by
    by_contra hu
    have ht := dvd_mul_of_dvd_right (show 2 ∣ N by omega) (g^2)
    omega
  have hn : ¬IsSquare (-7:ZMod N) := by
    intro h
    obtain ⟨x,y,he⟩ := sevenRep hN h
    exact hf ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*he⟩
  have he := congrArg (fun z : ℤ => (z:ZMod 7)) hh
  unfold aux at he
  push_cast at he
  rw [show (7:ZMod 7)=0 by decide,zero_mul,zero_add] at he
  have hu : (N:ZMod 7)≠0 ∧ IsSquare (N:ZMod 7) := by
    exact (show ∀ a b c : ZMod 7, a≠0 → b^2*c=a^2-20*a^2 → c≠0 ∧ IsSquare c by
      decide +kernel) _ _ _ hr he
  obtain ⟨q,hq,hd,hi,hl⟩ := small hs hn hu.1 hu.2
  exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hi,hl.trans (Nat.le_mul_of_pos_left N (by positivity)),
    Core.valuation hs hg hq hd⟩

lemma residues {q : ℕ} (hp : q.Prime) (h : (q:ZMod 5)=1 ∨ (q:ZMod 5)=4)
    (h7 : ¬IsSquare (q:ZMod 7)) : 19 ≤ q ∧ (q%5=1 ∨ q%5=4) ∧
    (q%7=3 ∨ q%7=5 ∨ q%7=6) := by
  have h5' : q%5=1 ∨ q%5=4 := by
    have ht : ∀ a : ZMod 5, (a=1 ∨ a=4) → a.val=1 ∨ a.val=4 := by decide
    simpa only [ZMod.val_natCast] using ht _ h
  have h7' : q%7=3 ∨ q%7=5 ∨ q%7=6 := by
    have ht : ∀ a : ZMod 7, ¬IsSquare a → a.val=3 ∨ a.val=5 ∨ a.val=6 := by decide
    simpa only [ZMod.val_natCast] using ht _ h7
  refine ⟨?_,h5',h7'⟩
  have := hp.two_le
  by_contra! hl
  interval_cases q <;> norm_num at hp <;> omega

end FourSquareRefinement.Aux35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s : ℤ}

def Blocked (H : ℕ) :=
  ∃ q : ℕ, q.Prime ∧ 19 ≤ q ∧ q ∣ H ∧ (q%5=1 ∨ q%5=4) ∧
    (q%7=3 ∨ q%7=5 ∨ q%7=6) ∧ q^2 ≤ H ∧ ¬ Even (padicValNat q H)

theorem obstruction (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4) (h8 : n%8=7)
    (hh : (H:ℤ)=aux r s) (hr : (r:ZMod 7)≠0) (hqr : IsSquare (r:ZMod 7))
    (hu : 0<7*s+r) (hb : 0 ≤ r*(5*r-6*s) ∨ 29 ∣ H) (hf : ¬Good n) : Blocked H := by
  have ho : H%2=1 := by
    have h := congrArg (fun z : ℤ => (z:ZMod 8)) hn
    have h' := congrArg (fun z : ℤ => (z:ZMod 8)) hh
    unfold aux at h'
    push_cast at h h'
    rw [← ZMod.natCast_mod n 8,h8] at h
    have hh' : ∀ a b : ZMod 8, (↑(7:ℕ):ZMod 8)=6*b^2-a^2 →
        (7*b+a)^2-20*a^2=↑(5:ℕ) := by decide +kernel
    have hl := (ZMod.natCast_eq_natCast_iff _ _ 8).mp (h'.trans (hh' _ _ h))
    change H%8=5%8 at hl
    omega
  have hns : ¬∃ x y : ℤ, x^2+7*y^2=H := by
    intro h
    apply hf
    rcases hb with h1|h1
    · exact ofSeven hs hn hu h1 hqr ho hh h
    exact of29 hs hn hu hqr ho hh h h1
  obtain ⟨q,hq,hd,h7,hl,he⟩ := smallInert ho hh hr hns
  obtain ⟨h19,h5',h7'⟩ := residues hq (split5 hs hn h5 hh hq hd h7) h7
  exact ⟨q,hq,h19,hd,h5',h7',hl,he⟩

end FourSquareRefinement.Aux35
namespace FourSquareRefinement

structure Barriers (n m : ℕ) : Prop where
  minimal : MinimalFailure n m
  angle : AngleRestriction n
  bound : n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9
  prime : n.Prime → PrimeRestriction n m
  slices : MissingSlices n
  three : n%8=7 → ∀ (r s : ℤ) (H : ℕ), (n:ℤ)=6*s^2-r^2 → (H:ℤ)=Triple.aux r s →
      ∃ q : ℕ, q.Prime ∧ (q=3 ∨ q%12=11) ∧ q ∣ H ∧ q^2 ≤ H ∧
        ¬ Even (padicValNat q H) ∧ (q=3 ↔ (3:ℤ) ∣ s)
  eleven : n%8=7 → ∀ (r s : ℤ) (H : ℕ), (n:ℤ)=r^2+6*s^2 → (H:ℤ)=Core.aux r s →
    Core.Obstructed H ∨
      (∃ M l : ℤ, M^2+11*l^2=4*Core.aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)) ∧
      ∀ M l : ℤ, M^2+11*l^2=4*Core.aux r s → (11:ℤ) ∣ M-2*(2*r+s) →
        121*l^2 < (M+Core.offset r s)^2
  thirtyFive : n%8=7 → (n:ZMod 5)=1 ∨ (n:ZMod 5)=4 → ∀ (r s : ℤ) (H : ℕ),
    (n:ℤ)=6*s^2-r^2 → (H:ℤ)=Aux35.aux r s → (r:ZMod 7)≠0 → IsSquare (r:ZMod 7) →
    0<7*s+r → 0 ≤ r*(5*r-6*s) ∨ 29 ∣ H → Aux35.Blocked H

lemma barriers {n m : ℕ} (h : MinimalFailure n m) (ha : AngleRestriction n)
    (hb : n.Prime → ¬IsSquare (n : ZMod 13) → m ≤ 9) : Barriers n m :=
  ⟨h,ha,hb,primeRestrictionOfFailure h,missingOfFailure h.failure,
   fun h₈ _ _ _ he hh => Triple.obstruction h.residual.sf he h₈ hh h.failure,
   fun h₈ _ _ _ he hh => Core.restriction he h₈ hh h.failure,
   fun h₈ h₅ _ _ _ he hh hr hqr hu hl =>
     Aux35.obstruction h.residual.sf he h₅ h₈ hh hr hqr hu hl h.failure⟩

def normSearch (n : ℕ) (b : Bool) (r s : ℤ) :=
  if n.Prime then Blade.RegularSearch n b r s else Blade.Complements n b r s

def PositiveGoal := ∀ n m : ℕ, Barriers n m → ∀ r s : ℤ,
  (n:ℤ)=r^2+6*s^2 → normSearch n true r s

def NegativeGoal := ∀ n m : ℕ, Barriers n m → ¬Primary.Positive n → ∀ r s : ℤ,
  0≤r → 0<s → r≤2*s → (n:ℤ)=6*s^2-r^2 → normSearch n false r s

def OtherGoal := ∀ n m : ℕ, Barriers n m → ¬n.Prime →
  ¬Primary.Positive n → ¬Primary.Negative n →
  (n%8=7 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧
    ¬IsSquare (-6:ZMod p) ∧ ¬IsSquare (6:ZMod q)) →
  ∃ j p, Path.Grow 1 j p ∧ p.N=n ∧ 6^j ≤ 5^j*n

theorem branchReduction (h₁ : PositiveGoal) (h₂ : NegativeGoal) (h₃ : OtherGoal) :
    ∀ n : ℕ, Good n := by
  apply remainingCase
  intro n m hm ha hb _
  have h := barriers hm ha hb
  have hl := hm.large
  apply familyOfGood
  by_cases hp : Primary.Positive n
  · obtain ⟨r,s,he⟩ := hp
    have ht := h₁ n m h r s he
    rw [normSearch] at ht
    split at ht
    · rename_i hn
      exact (Blade.primePlus hn (by omega) he).mpr ht
    exact (Blade.positive (by omega) he).mpr ht
  by_cases hn : Primary.Negative n
  · obtain ⟨r,s,hr,hs,hl',he⟩ := hn
    have ht := h₂ n m h hp r s hr hs hl' he
    have hsq : r^2 ≤ 4*s^2 := by nlinarith
    rw [normSearch] at ht
    split at ht
    · rename_i hn'
      exact (Blade.primeMinus hn' (by omega) he hsq).mpr ht
    exact (Blade.negative (by omega) he hsq).mpr ht
  have hc : ¬n.Prime := by
    intro hn'
    rcases (h.prime hn').2.2 with h'|h'
    · exact hp h'.2.1
    obtain ⟨r,s,hr,hs,hl',he,_⟩ := h'.2
    exact hn ⟨r,s,hr,hs,hl',he⟩
  exact (Path.fastIff hm.residual.sf).mpr
    (h₃ n m h hc hp hn (fun h₈ => Primary.inertPair hm.residual.sf h₈ hp hn))

end FourSquareRefinement
namespace FourSquareRefinement.Pencil
open Blade

variable {n H : ℕ} {a b c x : ℤ}

lemma reconstruct (hn : (n:ℤ)=a^2+3*b^2) (he : a^2-2*b^2=c^2+2*x^2) :
    Good n := by
  have ha := Boost.paritySquare a
  have hc := Boost.paritySquare c
  obtain ⟨z,hz⟩ : 2 ∣ a+c := by omega
  obtain ⟨w,hw⟩ : 2 ∣ a-c := by omega
  have h1 : a=z+w := by omega
  have h2 : c=z-w := by omega
  rw [h1,h2] at he
  rw [h1] at hn
  apply ofInt |x| (2*|b|) z w (|x|+|b|) (by positivity)
  · rw [sq_abs,mul_pow,sq_abs]; linarith
  rw [add_sq,sq_abs,sq_abs]
  linarith

lemma clearTwo (hr : RNorm 2 H) : ∃ c x : ℤ, (H:ℤ)=c^2+2*x^2 := by
  rcases Nat.eq_zero_or_pos H with h|h
  · subst H; exact ⟨0,0,by decide⟩
  obtain ⟨N,g,rfl,hs⟩ := Nat.sq_mul_squarefree H
  have h1 : RNorm 2 ((g:ℚ)^2) := ⟨g,0,by ring⟩
  have hg := Nat.pos_of_mul_pos_left h
  have hg' : 0<g := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at h
  push_cast at hr
  have h2 := (h1.cancel (by positivity)).mp hr
  have h3 := RNorm.roots (d:=2) hs (by simpa using h2)
  obtain ⟨c,x,he⟩ := rootTwoRep hg (by simpa using h3)
  exact ⟨g*c,g*x,by push_cast; linear_combination (g:ℤ)^2*he⟩

lemma sumIff (he : (H:ℤ)=a^2-2*b^2) :
    (∃ c x : ℤ, (H:ℤ)=c^2+2*x^2) ↔ ∃ u v : ℕ, H=u^2+v^2 := by
  rcases Nat.eq_zero_or_pos H with h|h
  · subst H
    exact iff_of_true ⟨0,0,by decide⟩ ⟨0,0,rfl⟩
  have h2 : RNorm (2*(-1)) H :=
    ⟨a,b,by rw [show (2:ℚ)*(-1)= -2 by norm_num,neg_mul,← sub_eq_add_neg]; exact_mod_cast he.symm⟩
  have h3 := RNorm.switch (by positivity : (H:ℚ)≠0) (by decide : (2:ℚ)≠0)
    (by decide : (-1:ℚ)≠0) h2
  rw [neg_neg] at h3
  constructor
  · rintro ⟨c,x,hc⟩
    have h4 : RNorm 2 H := ⟨c,x,by exact_mod_cast hc.symm⟩
    obtain ⟨u,v,hu⟩ := RNorm.denom (h:=H) (d:=1) (by simpa using h3.mp h4)
    obtain ⟨m,hm,hm'⟩ := hu
    obtain ⟨i,j,hij⟩ := Triple.clear (d:=1) (A:=u) (B:=v) (H:=H)
      (by rw [hm',mul_comm]) hm (.inl rfl)
    refine ⟨i.natAbs,j.natAbs,?_⟩
    apply Int.ofNat_injective
    change (H:ℤ) = ((i.natAbs^2+j.natAbs^2:ℕ):ℤ)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq]
    simpa using hij
  rintro ⟨u,v,he'⟩
  apply clearTwo
  apply h3.mpr
  exact ⟨u,v,by simp [he']⟩

end FourSquareRefinement.Pencil
namespace FourSquareRefinement.Pencil
variable {n K q : ℕ} {a b u : ℤ}

lemma primary (ho : n%2=1) (hr : IsSquare (-3:ZMod n)) :
    ∃ a b : ℤ, (n:ℤ)=a^2+3*b^2 := by
  obtain ⟨a,b,c,x,y,ha,hb,hab,hac,hl,hd,he⟩ :=
    reducedOfRoot (by omega : 0<n) (by decide : (0:ℤ)<3) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have ht : (a=1 ∧ b=0 ∧ c=3) ∨ (a=2 ∧ b=1 ∧ c=2) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨x,y,by rw [he]; ring⟩
  have : (2:ℤ) ∣ n := ⟨x^2+x*y+y^2,by rw [he]; ring⟩
  omega

lemma ofSum {H : ℕ} (hn : (n:ℤ)=a^2+3*b^2) (hh : (H:ℤ)=a^2-2*b^2)
    (h : ∃ x y : ℕ, H=x^2+y^2) : Good n := by
  obtain ⟨c,x,he⟩ := (sumIff hh).mpr h
  exact reconstruct hn (hh.symm.trans he)

end FourSquareRefinement.Pencil











open FourSquareRefinement

theorem OMA.solution : type_of% @OMA.S_oeis_a270073.main := by
  have pencil {n m : ℕ} (h : Barriers n m) (ho : n%2=1) (hr : IsSquare (-3:ZMod n)) :
      ∃ a b : ℤ, (n:ℤ)=a^2+3*b^2 ∧ ∀ H : ℕ, (H:ℤ)=a^2-2*b^2 →
        ¬ ∃ x y : ℕ, H=x^2+y^2 := by
    obtain ⟨a,b,he⟩ := Pencil.primary ho hr
    exact ⟨a,b,he,fun _ hh ht => h.minimal.failure (Pencil.ofSum he hh ht)⟩
  apply branchReduction
  · intro n m h r s he
  · intro n m h hp r s hr hs hb he
  · intro n m h hc hp hn hi
