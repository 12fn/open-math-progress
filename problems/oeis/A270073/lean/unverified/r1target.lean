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

def widthX (n : ℕ) : ℕ :=
  if n < 50000 then (if n < 12500 then 80 else 159)
  else if n < 100000 then 224 else if n < 150000 then 274 else 317

def widthY (n : ℕ) : ℕ :=
  if n < 50000 then (if n < 12500 then 112 else 224)
  else if n < 100000 then 317 else if n < 150000 then 388 else 448

def denom (n : ℕ) : ℕ := 16 * widthX n * widthY n

def verify (n r : ℕ) : Bool :=
  let x := r/16 % widthX n
  let y := r/(16*widthX n) % widthY n
  let t := if r%16 == 15 then r/(denom n)%80 else r%16
  let s := n - x*x - y*y
  let a := guessRoot (s+t*t-x*y)
  let b := guessRoot (s+x*y-t*t)
  record n x y ((a+b)/2) (((a-b)+(b-a))/2) t

def nextCode (n r : ℕ) := if r%16 == 15 then r/(denom n * 80) else r/denom n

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
set_option maxHeartbeats 6000000 in
theorem filtered : Filtered 0 200001 :=
  (merge
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 0 390 0x11edcc169694cb5c61e2c5e72ddb6e293e5085be16492f000a29472732eadcc7f2d91803c243da90e8aa7b0d743a3e918865344bd9c5607d800645810b14fcabfe25d6dbff06d1b89e8037b16dadf25a01fd9d0104d3c298a025584f3322122f039f2c6cff532430fe49985900f5b6d7b4468ec816671e91adda133e93a15a0c1d6c9a8e74415de27323308818bbca45cebaf33ad849267e8a374692f4e710019e5626eae534719e70b7d9edaa1cf5e68f83a163b725ce9ab12a8d9f64ccabd58ce985c86ff8316289cdbf6c03d7be70dee3ce31937c9ab8c80d170ed6009e139e5bdf39024642 (by decide +kernel))
          (checked 390 391 0x800912ecad58547582b1b98444f51e98fd116dbf88bc5e0584e7bb95c3316ccf11ffe6d7286512037b46b460aefc7eaeec2747bead7749888ef22d76d4246144a8ca2b128d5b82835eafc8df032256e633c5b53ec6d0262a6fc891bfb8945568a2866f2c8c3a23d6ca50a225cd40e877804e005a9a0054b8c538de09e42a2a6f4619f5002d04164132af269d78ad88a1a18d6b7a10f737f1b60469b9ea211fe22b539f760569614b5197f3747369f10dd536116e07d78e3cd652a895965a0b4f4eb86e8467550188eb39a1d60c4eb87bc3c86ff17aa5e5a52c086af656f66e56bbf2bbd31328b15924ace57d4c14f760886b167ea5e40762e643cdfbf3cd6fc6defc01599a5677a463672f6e6a (by decide +kernel)))
         (merge
          (checked 781 390 0x4795dc87d2380c55c5efc90191afab498f8500eddf483c431e06c9509dab7fe4a15d92acee289829f357808f33f5f627350d86dfde67d90fd7a25cdd2833b09d64422d3c02f2475207aaa8b4d672f1cd2fb4864a2fc0948389e1e953da3b0ebf604c479ebc7e3671431d0d8af9d5d74acbe7008d969d3eba72bf0eab9d594c5648491487b55f7dbc5ed640ece038963dca111a815951d0a8f2c346e8902820d74a41efb6b842089949f91c38a617e405c044cb863d24751a58c65c89691398f5a7103d37547d8c4bf09998ee737bd5e74af73915ae0cca053ee1816e3443874d5200ea48082bd9c6e94fce317b93610f8cc015d4f46b6a4025c77bc64752a8c019bde363bbf35ab65bed0a8244588812a54b6a799ba26 (by decide +kernel))
          (checked 1171 391 0x6b25c0f65e1319d9182f9ce505cc9c4888625bfb1675e5e4abccf85068df005c8af944554c75af9bfab8713666c577ca67b23ea2d6d29177ba3e835c7a7f0e08879fde9f7fcdb7e1d851502923c547586a5e20559a23dfa7d2de5926139234a00c7c0015dcf8f88d11d2c130b18fe20d080f671c4c5d0bd529aa20756a932ef22ef81c3e6d6301756d2abc3519d74ee63f41aa4974d6ff0ca3b5b9c13bead0902c51890e70ac454690e92eae233ede7ca23f5ba1cd18efa87909345762d28ec073efe45fa1ed4489063388842009fb8369765b4d978a5464c54b46c510e2393657ff01bee339072b71e87876bb4513af6d092f2be54d0ba566bc832e17bb0f5de0d34e149afe83bf1ef54c45ed5b291b7dbc10b4aa2c9cd39fcf920c (by decide +kernel))))
        (merge
         (merge
          (checked 1562 390 0x1798ffc6de1064bd26bddf0a299a5152bada5a81dabb310336158d0115a282d616b0a7a6ce2f7319505a75c7139709c2022cd46cb15dfbf030e3ae2bd38be949a78531208a26238c60b548487824674861b707cae31f4f3636f5c8dc455f64c7ed6c90139783b8beaffc8a390bebb2bcf7534557f7733cc2a544143baa926d5e15b3732095818758f0f282c52e44dedf9e16343a0394c12e259c52d3ad1edaae209ade844eb6f356902791443c0beefe7434c26f4cd7174a181c48dabc4b6d7b168ca438f57fb17b385257a6286b4b993fc934415d2ae10083ece4fb5058506fe3adb0ae0f6f68293253aebae95480f436ae14576f1ce4b1b76406be96fa3e7a45884548192f7514c6db32ac59b3c6bdf151d57ed09a392 (by decide +kernel))
          (checked 1952 391 0x13e1b98985f46ba32744caba57bb7a1498cb43b27f266dec6014c39e8926e98f1509d6e80bf3766a1f1ee01f23b0a2d16fd261b05e7c0c5c86389eef6091f1127e61791c4386f1cdc32bcba8bf7aa8f652cf0bb99a78f549e5ee0027c62cecf30e9f7c40e776842c27d45f144e06bf1d400ef7a1e5105c772bab3b9985b3fd164be23ed4399926752e12e45141689fd00f0d03dc0f0162e962e1719d3ea148af56eee7d8d78b98d97873774258cf41ead80d7119cc08c5645062c83d59b7131cb9afadf117c354ba5b7cee2a0dc21f3656251621bc503d1118b263a967a0bc9b497030e7fd84a9d2caa2f5556c99b72a12cddd010878815cdf372feda2fabd9d6612ab0bc6bde2c482fe49f5ff10b2358cf6ca88737bb12f625b5be5a8d0 (by decide +kernel)))
         (merge
          (checked 2343 391 0x20db55373f423b6d359d60e759efa70ffffdb363ae180ce8a02c3dca0c60ba2c3ec9971364b7912b3360abfae1db39bb735c14ec128f01e9a1ee4b73965d26d49f35e2b036af68739027bf6651942c421270917c6abcb37f34139c2c096cc74ba1e9063c2e7cc6cc615f328b71139acb8db6489c1a29d11932f0e41ffb3dfdadca193db52a402df7129acc8f374d5d71e13022f57603f16e2f631c221bd003456984d02186fd4f6f8be9d50609c42287b0ab1722fa3a336e2c34b0ef59b6cde3f4e99ecdccbc3c4afa47535f60ea854e8fcd2840bcd02def0e70aa4acb89fbe3a72fcf6d618362fc228d3637ceab1b1abdfc282a806d3b9e3302bd087ea1893a3ebaa857302a8f296162bb152d07d692df9c833334052841e5967d6d48c3de09fd6cafc87111d743cb2 (by decide +kernel))
          (checked 2734 391 0x13c6d4869da744122689839f77d3120e9965b810805838282e06193eed361dce02ed5ef9cfcd4eb22b68f7573487a083eb7f5851318fa4a06331aa9ac85d16da6e17de82b1d4694be10d1f28adb8c668af5537c6f5342da1250e89dba6e8e44b5261a79a6d09ec437e6a84d10a909c55e33f209dfc6f120c3bf2ce10ccf7fcdc7b57e092138454973ec3419a5076442814fa3b1e1bf089b1b3591b68bd0e869470a25d24e7b54f3ea4a015ffff0ad81f53dce4e4c75c156be0883cc0f737bd8aaf9f2b2578a468bda60513a3a00a4739e1054d4e15169cdf6f5e0e7a98bd078ba491c54a5239b1539dd3cc343d2a014bed804db44a6f5499de3e1e25f327e3df45bf3abc60a90b8e41a317c33bf9ac90709a4a3cc730f1ba0e8ef49afcd5d0f2380 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 3125 390 0x165ba7065dff69c0276ce4eeded8103e1b7af3165be8bc221f8826681b7b8ed9ff831589b4799e71262dbcec79090f1c6c4a5b24948603b5687a97af6fa0c5a8724fbb06039db34687d673ee96ea0538ef7c0aa3f54b62929edee35531b20576e1e58d3d7eb7f3eb9e435598288a079029f629e94db9ebc6f6f99b01eab91e07d6c46fea9c14df987e4fd7104a519afb2875bb32e9dde7968c61211b431efeb540ef49435942176f11ec881cc6fe319b1a610247cc8805e22b90dce798715fc01139599aa64c480b7d6ae6bf866f460e98025b8d5e4015013feaae68302a9941da72d225fffefc7c6a9067f0e53fbdcd7b7a6d69a46c4ecea4a2c864a3c79ba9b48f99a7f878508a7d031879cb4d8bdf223db68c3c01e72ed3efe55cf8aa7951 (by decide +kernel))
          (checked 3515 391 0x146111c7c9ab425178579bcda86a4f31eed667828aeb2708675a8ce8b95cbe0c0c8dcac66df9305f02b3c582b3b06f633f578fd370ee77ddc324a14af551e101750e7890102437187fbe9ce487da4a06749e01e9ac1d492f1d7f6ee594e9f8e49272ced243d86a5d7ffa6f629cc2f4b1ef73c82f55989142acb4072f19910dacba377e403f6b984367c8f1d1db3d6e7f1ca4bda8edbb05c706a5119b5ad2e34f4de2a2e5f3a26ddecb2327c6ea138267103ca1c5fe524df491cf26df972912e7389952fa53da9cbc45e6457800c4fc9b49a64d7b5ea96d2c501e2317ff65ce11aae2b22fb579d30808676d69b65b7e4d31f5cb62cacbfd7add2fb19098a7297ae70851d91919cffeb4118824e6cb763815dc1427059761d580f2e608c40 (by decide +kernel)))
         (merge
          (checked 3906 390 0x122ec2fb6fc716706ef9f2f1b3231080a917d9a0cc5052cb9e22de24228f5c554a8a73057179a78b98eaa8dcf0648f7f3eeb2fddf3da0e09579ca0f820fdfd9fe550ffb57939c9f5d4871777e2d5b236eba0fa2e266251c0a7c9626c308168e332e4306f3800afebb74575d971bb4f958eefefb2ac4e6928bdd46d49823c31c28144ebb903b5446d7a545c3bf7db806e682422b8c972d1cb6365fbe9d5fb9d96dbf042354cb8ad45b18a69bf9e6c82a3935bb4e0dea52b8e7df2bdb749e4b8bffd0417b6dddc86175741ecfa0fbb36c3b15b5d5e8ee5939e7da198ce195be994bc90a7da3f174050ff2c85cdb1ffb64aced69ada17e854753983c360287f9c2d4dcb7d6ae8f9ba3ac34b962f43f8d14d489cd9b784c23404311d24ec6a0d4a8e2f6e6ce7752ef59b891a71e0 (by decide +kernel))
          (checked 4296 391 0x3fd07f4d569634695e30e428fedfc1a5192c5208b1491626344b90505176cbaaf7fcc878c582ed230b74bd6fbdc72ecd41b32939d8464981f894e21d52bc2ecdd376f2c932a95c46d4a269b7753de85cdb655b49802b789225f6c7104a8f264a75e0980f5fc5f248edf0489b43e11d5d701c850550b36d44383e4d7a1b8965885908870890d18a2dddd3280353d06abb5d4aae75d363a61029265b7cf90606d6ba0c059c00a4b2dc3cf6062aecb5c78e6016bf906e7540f76a5db2aff0e3f99cbad412f30e8ae71a99291bc41e7aba572c7aa9abd9fb4e13ab2a1a76ff207e4436142b2c0bf54ae9e9e17643a57fe52876ec7749cce7b8d601e0a237a6676db0d417ee44459f26bb83951f811cfd08fcaa8631461b7160428d2a189a0ce79bf9b7a080999344a458 (by decide +kernel))))
        (merge
         (merge
          (checked 4687 390 0x236bfc2e118ae316e16ac24a0e26eca4cf26e722b7918fffd35e1097664308887170c172ec217d639fe124c92f689302992bbe8663c25de031864b0ba0009a72bcfa5195efb143e044baf8aee269c07a63bcc3e8c34efa2cb771037fc874796044c91b5868435f480fe5ae6dc2b09b51b78e5f3ec97129c08ac0ecf09fe12acd6db2aaa8b8aefdf2375da76e08984b60fe3e42351c66032e3ec84b303a477956c2fb7208d7b7304ca924e3531f8d8b08e1f67aad7be60b1503fabac74613445edd3628208e2a5243c85ea64da11a64cdca4face95e349f2866fa4f6fa1e487e2fbc39c8b6e76881056c3a54c07d17c87da57bf232769963673d7c1c3c655c9f889fde955783856e0787a993e7d7107708102aaebfabfaac301f95f68cd733c2b4bcf03c8524b665c63c04367436a5cef6 (by decide +kernel))
          (checked 5077 391 0x4cba2a977308993a6a515008ea5bd02174fbebf3e2cffed8ad36df2e31284566055794c6a92ad89cface0a30070fa437afccbbeafeb0278153a36d6a8f63a17843dacf4ca8e906e125fcf9ac3a447abda0abb3811ffb86ceccfc104a1ab07b43a708301b4d9a3439b072427b3734ef42b99f5222e798e040428d3f4944f10b201eea829c77c9c8083989f5a2cd7b991b0634b14e7d9842915f3c0c443de6b8c65182ecfd254e803b86dc920cf998ec9256273e1c49782569faaa2ca40abb8dac26864c0e018a00d5397fe8f4f459aa45449562935aaf99335888f7ab15e3fde45f9e5935fc059f856ac1dc22d3324b98d98f92c00b3bf3ff675cc38d8bbb3d96d7c284de9cda4147a8e6061e51a77070a0ef588b92576376cf4ec2ca52e666987c637b1 (by decide +kernel)))
         (merge
          (checked 5468 391 0xa9cdf55d2d05c09bd04f0619fc43c43bbca831fc5803630f398a6796fe22c425299428d988f752de100351a6193f679b57cc294c8d7ae0e7fa641ca845a3fae54432927c30db08c50c8adf6fb17c4b2beaa1f0a8eeede960949b6288e87ceb51e783522f0c8830496606ae2aaeb2cb98d82a6ce234832d360ddaa2de4c6237b20c27e915caf8165fb1e73c29130e6a4724aafc40719d6c50e6f6a1f49e0cb02fd9a406f77f6afad2437cba612e259ff95b31295006325b6add8fbf71c1a4b8483e873cef624e04071ce6452162e0152f21a02bb3405bfaf0e892196b2292e50e2f1df7cd23e5ad990b9549d922152cd0ec91d4139f40a790e279496ce7af311abda512b4f3fc2dca50b999b47cb8d1fac37c89fd281cfac3801abf75333224fbb31b65d3a04fdbaab4921127a5fcdc8fdc12a293a0 (by decide +kernel))
          (checked 5859 391 0x19f48ef8bc8fc009757ee13062605c77f5404cc736b28b84b55323e26cd1e678b061626b4253f859a29df712a1f8526a915b637319a12bb56624052260c81a4c3d71976c1571b537cb18db0256810afb14753f58cc1e282e7282cfd25bfe56c7de7d343f060cb06d4b65da2b89c7bf2a02fdf33d0aea83955513397c8cc7439945d4f5b3da0e5b3c0ed87c206f5aa80c23964fd015562d0b49a8e1d5d9aae7c34902621004fe6803c43515a1239b3a1625e061049855e81529176bb34ac9a2664f294d6255857243ee53c46b4198d9a9907b376593c92f833e8b8bab136e6283f28fe9fa14088795e54fa918131f9e215290b616cd96644f9447becb8120c3ede8f78ba58b50df3bba0d38eaf33f76a9c9071e702cd7f94a6c513bf75c30936a11bd5c54c2a64912d361046b0 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 6250 390 0x1be9098e16c9b4d3581e13de40cdf2196e6a3ccc79910ec20bf1fd83dd888a6fd5bb3abb4b139a103003caac6e0e4d9167acfe5972e60acf3771b76553d10823d5b7c0ac945485c4247c20f2433c344d98c853c932b8f60558d75d5cc3365f501d3371b09f5d9c0182bde635c0c3163852206db3230d04f919c4497b56b82fea9fed2784df23803757964073149752a4fc1f70533de2352b7b166d8f89deeedf7f66b4aca956a1f9c3d68d8530a773f8861d95eed41b327624275467aee4834a23609f5778e08aac27a0883bf7ad9c73e59d39d4e3ed8e46d48f710ef60a32ae1ed2bd782af6707adafd8ebe70d210a53f6a5b8fc2edbbab4f01f8def69dff25f137e9687d9c554d34a9a8b23b070e2acfe3941190c8cb504266d75ce5539ba40f8dad2ba9016fbb3aada2 (by decide +kernel))
          (checked 6640 391 0x149941aeaa9caa67582ad5f312f648f6ff9ded16cca1c363cd028f1f1cd3ddd1355f549a4e88c13d002bc553ad33072ec39e8174457a2b2781e9f75d72842137dca0bedb0895fcb14fd869ce8463b6657a4a629cdfc0426992ee58b0612093bcba5513e69caa8176312c54b784712f4cd853df3b125e8beab4b3de85f9c7516e4692601261492190841e801d3a4f7d5cdb6edc30f97618710273a20d286aa5b3d1f3eea3488f3614e53aad6bf492c1b3616eb53d06569fd30ac584c870904804e73a82e48242983361d20c6e526c5f2960a9c0871bdd1848eb7a867c4227434cf29ce230a9c61a904e7007912bc928194b13d2890e81cc121ac1ec4766dd71de50b213194901b116c5b068983b12b582a91a7e2647401249cd6bb41afa0eab117fe5602ae61bcd4c0 (by decide +kernel)))
         (merge
          (checked 7031 390 0x51095495ef48ffef805a9cbd811fb6812792eccd254f945c807c05d28020ee4a4f0d1411fe07b13c3eb7e8517f9edf284d712af01eef9c9f578066791712245c94b2c8d144599b6fc4efc82587baeb5ec68abfcd74ea1c1c624e0fc285348dd9dfe9dfda5089cbbf471fd66fd371c894b019d2146c10cf669dd58a2e1f031d41091b59f73d43a53aba1c24ac8eeffa4d0c43fd2f7e57f1534157f14b9b92d686638fc5675d18e946dcdb54efb52be37081b3c9ce8478ac0474e3d5d928a69fe68e8721ae251342958adcd5be968ee4ba17ae5dc712ae3a6a45e78c6184b2889a4c9bdd1855b79b6c59e107861d0ff9b58f5e18de68ac30a511a7890d6c21b700a42ffad0f6f4a00ae987fd84b62df441881ed7c88f0be9db68d7054688af454292b6fb59a3f983e8aa50 (by decide +kernel))
          (checked 7421 391 0x16da3015ebc9abc38c227ffa3bfd80be4c3db8716fd53001c5695c8e6b6a8d5e578c12018c8fe5d2ea6714beb4fdd4975ee1c3b806b9122b1242047f2152e94794e1bc61f32dc19f291fb0f9e3b3aebc429fc5e99e6c6b113705c026765286a112258eed92fdd5f0bfecaa14ff9155f9f696e0112496841329502d7b2b0856f9fc66664e64c1034ff1a69a1c39859be5ce005fe67b85e58a0326f9f48397f11442ff5b03adbe992a4c6fd34c0d97266964b4add2b164478c91f64d1ea7cba9ad6ae47071ac414bde7bb5dd93ec71ae47c13f7f5318dbcffbaae556085b05d38ed2fbdbd099614bca31f58979506e1dc5ee0434ac01a52264f1be2e4f72d1d2401c173661829c67bb9699c3d589c2f8a046d308fbdb08384f33c073812d2d1fb7730646be58e10c10df64c2 (by decide +kernel))))
        (merge
         (merge
          (checked 7812 390 0x55aafa408ed85d202bee3592e9984b1b81203142de76e6f21184e260171c1bd5b0dc988db03107cf74a6364185f880b2155a7dfc305d61d6fb7e95aa38593ae7d6e44d49872066688249a7af7bb359e75cc765027573307b367ab0d5c520bcb5d4a1067899a69ded9982889b62d1cece4765ce129c2976200afd91d7231b1ea3e62a9d774480d4f26a0d4de44d5975c03862ef2eacd29d457e7b112d006046455b35ef5b721896467ea64f6362de0b90ee6b6c13e2eed55bbd70447594621de3bc163ccd7dc153bad2bbae7e21bfd335d7e6bec3c810d2f5dc0e8c90dedba5ad5d7c9e2ffa39b8a918e8b1b58e9c83e535516ace99cf3d8054d66cfca3c18c10c52c1e4a6811fa637b00ad07650e29103476560f7ae65d5ca80e535dfde36557e53bc579f3020 (by decide +kernel))
          (checked 8202 391 0xf29d3123a1da51f34b5c2400105d4835641654ed00e3c8b9dd4c9651051c057a2ba31833444225b5564d9d8e1539b4fe053601be46d39e85eb3e49cb96229251574ce049908106370f358eeb91c6f6c6ae2a70d02d365c8a1bdaa7b2800903bc07068eda459e1718d0e9c5b82bddd802f70c4f96aa2fe86b71e78e1a29ce46107c826903084c0cfdc5d20170fefe4f8270ef165a22d69441477b9a66f3d4a53d1618156887fa0e1648680357ebe33c9c73c54e8080db99907fd6d7354efafc4abf216141bef149236cfbcecb372b6c9ef7e17cff81bd76cabee71923ec20f9f4c8d1568e04a47f11b44b1f4704a3a610f7adec9ce6d07c9624c0ccdc7b2b7fccc87f8e17f018d02cc6534fbb09842688cdc2115f6a4bd89792e7dce34a4792006921064b369c783a0dc235a6a5898beda2bb60ad95a6 (by decide +kernel)))
         (merge
          (checked 8593 391 0x284ed1ad16ab6db5041c82c22bf68508de0f8416210db92dd1f9f5f1abc8a4a7e0c250056e423a8ccaf305ac0a9750f7fe06985ec11ab103abfa23c7b9f498c72a9469142e7de97d884f1b659db272468a92a823f8905c4cf5399f796933cd5135cd5bb47c2a759d13e7658d8b4e861d9a5746955446841ab373654b82e5b36e2b55f4a42652f105ae136aaeb5664d4fb06e712e14608dbf62ae5f4c2cd95c1cc21660be299eb65170c4ff04cf7e3ab022250a306ad71b2dd054b817d39bc22ca84959631194849084970e7d6407195a2c656e3f75b6384ccd8e71769751e8e1147678560f73286f48c25582b29ea8161b10fd42dad3dacaa3a47412fa709d5b3c924f90af48554c1bbbbd84f08b08a23e96b22e1d673d66dd50b2375bcd5ad954ddf7041d5ded3e65be892d8294288f20 (by decide +kernel))
          (checked 8984 391 0x4286dd6a89c6f2d47a4539c3b60b0d800d393b20634213a4ea2aeab5e9290684c1580c03ed885c59c60542111b084c1c6a35a757443521b5876ed12da969ea9d9f0cc3d93b3af55f762b5429b5c1f6dfd5801bec8fcad3ec9f73401d6f1d8c66ec715b9d1195983a9f9e00a5253d9232905c8d4ff85b9bf009ed31abed097766fc0ffe8c545a886cb4a26c83a0b934417d451ab207907aac6306fa71883c7af8b1000f654691da96fa28d604c36a91dc5f31d51ec6f625bd87e4c2c7707ec7af8e63a93cd822a3d2f2b4251ecd9eb8d8c4dd2c81031e052cdbc84f77e8ef3f132c3204300aec3e360c6a29d56b6590684e44f90295bcb23a0dc55cdf51885ad693206b31d61bd9736b40d9155b37a066189d38ec20419ca908214f34817e9f472565bc14facf05bbba1e48a87d1bcf02be8cf1ea706 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 9375 390 0x13ffb6f696a0df25adc986edf57dfc03d948000e2bea7780cd7ab9c04f14e3f8fb592d2b2350ae24aa0c464698b33d0351bd11838de37975cf5bd707cd00275ada71b086248519e4b04b81b5e0ce4b6537a8b0672ff8b072642f59fc93ec9f6a503398c2acfb88fc8f4eb1ecad3c455282c0ae251850d170d27916e1de67365c9c22c40cd59aa4faba0c2ad6d8843669e1594efcbc0d59ceef15987f235a39c5a54364e509feee49ce9bdddc3dc7d86d5978567e1502d7f78bf67c6ff5407b678bd12ceee12e6a4966fefee03ce330f2c07cd66e445d2ea69dff7cd920ddd0545a568256cc7791b13e6da4c4a2024db18166f434bbf09adbb72b08427f35e2d62c90a12bb07335ad87beca05e31fb17be1c68fd5316b7c2f6d4e07321b5fc9ec28ef1657b5ec265e5e1895fd3b7faa74c19fcbc77 (by decide +kernel))
          (checked 9765 391 0x9e0f211bb24c3f9259dd8b7bacdd37b7bbb7298072bad0ab029aa84b6ef43acf1d8819446acd68484c3b2cbbf71503754067b9467677c36babf3441b4c573a0d4a32a91062e55b63c197e611278b734f95321eec22bf7b0cfc3134bb1fffcd93206c6a9297efa3f79d0993893a7351b718a108a2651535ba475d5d936245d7dfe9e449322444db45863c4ad99080ffd7aeaf9e4c2a988c0091f5aa4c4ebdaf4d499a227d7877e1317e981b9058e61a0a7a605d32dca8c4bd1d9db8ff6bc57550e9a68be1b295eacd70dce579b9124b98d03bd56463eff27f2159d46d5615924cf3cab759030d69e6b9271664d6f89397cc38809a402c44a3d4c75860c1581757615e69f2e7280456132d4798b5fb5e92ba06c69cce842001ee54fd3d9eacbdd086ded680078b23257 (by decide +kernel)))
         (merge
          (checked 10156 390 0x41ba413f6cb1e5a994e38c05b7fadbe76b7efe39f6de4a6deb84da5fbd9c944e04feb28c8e85906320db038ee1850c23839d8638d631c744eeededf2f2d176a5fc732e957e6d96054a1d66205900df279539dae7c277108a65b2f771efe848b43d2cf37d51b392041eff0030f1b0a0bedd85599f1fddb0984af74219417662834dbc4a2e253ad935607f03dc536f1bfefe06fadb701c4ce491b41e15fe697a855543331d731b72f97b1d6fd6b75fc79c54008dbf676620c954ec84277d5347c8decced63cb533fd626f250f98325ca237994fbf0d4dfb81771ee71ae6730b6a7720161f8cbfcc607697b08c8c0c54720fff4b53345ba430368831b8424ea55f9c7ca15aa2c519963571856954590d7a1348bc32e0395a924b17a62cdc6b8ab8e03f7d3c54d9a78aad611fe2552b160e6904 (by decide +kernel))
          (checked 10546 391 0x2d073ee8c38e8865be327218fcc9c70dc797d0a739ef4a6673f980f65291214badb0538a0beba3bfd8ef6b9355129f80f23add7784ecc658511141156aa4754ef9774ccba4fe5802a8a0fbc5246de39ac912370e72730c63e51b96f8d3e6d532ad18f1da71db3ece0f4566f5d49961d5b5ecb7b1ac286b5484232284dc679e6999a1d78ac44f6bbd6dba0bea4962dd8dd9858ede82f539090738e2cddfb218ef9f20dd6e4fb6b8c37d4baf1402ca926a99079026cee373f5f79b84a59f17e079ef97ad1a159b3c81225e7f0878ae48b4cda4163fc2d3bc3243d9865f957fd989a5e0655c81e078001eb23542f36bafb0a0d1ad253bf1f2f0a2d3a9f15135890d848915f1f585fd83891ec2dc1327ab1266c06c1924ada8264e7b3134524c3f18169232be265d59e69b28d8c31430 (by decide +kernel))))
        (merge
         (merge
          (checked 10937 390 0x78d78d9887635e18d9f3726a5ffb3c5fa9780107ab596d6263f59701aabe705e8d785fdc230af398ec65577db839f1ec016587bfa923218382ce8e19f46bcaed4109df2cb68fc7f1db5543fba03e08f1bd795784013f9d786eb56d513a00b13ce0e6a6ce73116fbdd22bb839b7498d2457ead9339daf641e79d98c15c781a0359b30d85c28302d455396df1d2825871976d49c1deeada6e9a0066a632a5db0c303711c4e667f605bee618cd6c2c443641ccbf0f98699c43a2cc33c4dc89cd7dcf43347290878b870e7052ae51f2197237fc284bd173416d6c9dc3f1ea0f262bae743783654dd7aa124baf250cc504c265a8237ce4cc9fcc4c9ea59515f3343656537e86034b3a866a864f87f42b8103be5f19000987f5022ed740153f982adf1937f83d9309182a340af74a1bf1c2059a509d0702a6c73a1f91a713b54f876 (by decide +kernel))
          (checked 11327 391 0x1cc8a43a58e0435f277020c7bd4e47afd7d908b797290cb87826388b56822a6e2f8a9cf1cf49cbcdb22237a1e49c02b75e9298bd962ffa2517be7b070fef1850a06c680df28d0d3aeb1c828584653352a8c50a286734d306514de4f6f1d7edf029624e5a99e6a14b832311527bcf8f43b1de8932a7e0be0b790c8c9a4d24a757d7451bb61bc10c37226670c57022ef52f7f814c9d8836e17135755168833d5097cc2460128c6ba1c563dabdee493f8c8d1a4fd82ff4686e4a6d00cb74bcea9ded2dc432721db2da9eb1c2d7aee771fa67683d93a42e28d010108687be428682712eb64af4e3acf0c98a630cee93809be14935c32769db21ec66b2f2fea7859078ac0552ccabe7512d58ac0dd0d5fd2f8cc91d4e7fd2ffeb2269dac43faafb8cb2b112e92dc440019c79d68c2b7bbd267aae511 (by decide +kernel)))
         (merge
          (checked 11718 391 0xcb022e40787bbd6be21265219d4bd5d31c12f49ee2d26cee72d59f2e87c99aae5aedd52e58bb40689ee72a557011ade92d0edfb816addd0385e60dc838d6333b72ee87ba7e6c667c880d16cf9ab6538968c7e3f0b1dbbfb4fb0abe84e86915525cba3f3fef1895918f7d8d169d90573bd56f53b168c95fad028a96112fd598ecced1830b36ac4837f0df40224aee395fc808d7e8bac2339b8c7b310eebda876abecc2020a7925eb64ba524fd47bb90babafefef75b3e16e8048e3aca8b3e0f04eb5d0994c5a7dd158201f92521f54d404aa4d4e78d4a9b9fbda0f30f9a659c1f7b7a265d0140560ea7df908d1e7c71c4668103063bcbc166c2b88dceba732478c6992fd657e46b96d25d07a6a4a9e0dd752e111ab7e70ba779db2498a26782389a1d8a173b (by decide +kernel))
          (checked 12109 391 0x9bceb6ba225175e1c5e27c02db696ebe9f6f377a995b53273f7a022a98f8b4c9690b1efd0bd41174ff97bb3dc20b051fe76249eba32a131ab5438a4d87e7f17fbf9d99ff9920e41a646ff5f53d9e19d54b9aab203a40ed90c2f3516f340d75cb32c18220fc73f0355b3ad2b3c33e23a98f4f438d6059dbfd288e35b5cd2b8c14c6e5cd489a2f6df8b9901981c979948a99d4751f1e91ec755c5814c8bbd49bdca34e25b415fbe8d8f71d6443a5a2460d337ce6beb498f79d6f1287e6de8f4b88b363615745bb1f6ef3bbadd315b41780eabef7fd0ab9629e1d387ec8955967e9daf82040ee303b489489a30859b623ad10ddfc98e46f44f864d15c332e4bf9595fdce0fcbe6d0a8dbdcfa5487027a97a9432ac4e9fac338770c623a60bbe14032fb6e0dd6ff9dc445bc85b422c0eba84f6b7eca0918f967be51ff3f9 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 12500 390 0xc19839dafdc7eb1ad601b3ee687cec35819efe998cf789f878b9b3704ae12b0934eeac2a9afa49c8e68a2b6324aa202f89ff8d3560042cf263d7ee3dcb16cb1117f56c5f8aed3003f3a75f1048c1eb49ccecf8b1cbf7e34b0a04797187a4a34acd5d0c4f8100bb7fe8310f526ad1392ad44d471d00957f7a75d38674ba926a5b503c8c09281e8efe505f840cb7e68936ebf25b45a757ad7a01e1d56e71923155781984340fe621c695e548b41d2da5e89ef00934c2d0d9cc547f9fb732eb77da3eb4eb97f402ce7baa645e00b37dfc00aa487de174db3710ea98634aadc563b0c3b416746a8f35b788b4fcddcb24469c703cd3723d0e86fe67c56cbea511c94962c7b3aa712b30e37b6535e063eab9884732c651043d0dd1da4ae8401c7e97c1f0f39b8c5a80124051e7faabfe3fbfe8eb38dfa07cfe77be37f3db79536ce42ac861dcc32da6c9caab252 (by decide +kernel))
          (checked 12890 391 0x55913b12f672c080003931f6ac66226bbc1f3b157c974517c866d9ac52099dde810559ee1d6e5e2a643a495d5613892e9cf8363c1ab466f829657c35e5d72da88a368ffc582c8768ea7b3ee6d82f6935d84ff068620ac54667c0c02fffd6214faa4c33bc5a96504f390cac54c6bdd890812a59aba8a9d6f4d7cebbe38a53623597a7aa42b1e0960109853b5c2630981451b615fdd8f8f5f3bfd3170d937be57bb4032905be80922172f34ab2d46c98b6b18630175952e5db9edd5667c6141da95766dec5d78a2e46818ebf18080fb7c3e561ae2bfa87c710239bd056181116ccbe036e951115688cc13fb2f0d5cb4de9dbc92e7b323744271907bd7625de281db75355a4b1fbb47ee12b0caf0bf81811000297bfb4de84ac25f7b6ad5272ceab6cda92306f2312ba04d56aa3b22b9ae5fc092338c0f34b24c567bcb544e6beeb55bb699449fe9fb9c1f5439912 (by decide +kernel)))
         (merge
          (checked 13281 390 0xb04ce7725592d0a0aadb7f2d2ecdb80c2551e27875a1f53ec4bdc893b0b1055da3610670f0829ece275c4a159ef0da4f6fbd0a9136591479b51c896129856a89b46964d8b04c6186944d7175746c4a10ca0f102447e32c7fec1e27f82417f356549dab09fd2ca5471fa23f8e8c3de2889794b12da1a8098544049d42f35f3b6f78e83d9ee079259ae7f8ba15fc061c0e5518dba2c562ef6bafd612368dbb394e1abf1eefb7c6538650ab7c4538da2cf82a1398989e44138dd6e5091dc4c395fd8724afcad76605fcba375a4e4ff8b93874edb77c2816eeaf4d966d3edb1d732ce8b8e4d81f75a2ac7e85c7dd33acde6568055f031b6e0fa04c7b4452d00799596b0ccdba4ff4be6719e7b42bb379744a225ee414e1054941de0b5c12126ed752577989d7fdbdbf8ffd40c5387c26d1ad0c9f5e0a438240fae6c0226e9acc551031229d69d289aa2317b5e8d76bcf610334677a646f1a06787b7d5a10 (by decide +kernel))
          (checked 13671 391 0x1316a58c5d81f2fd8a813e338f8f29f569eea9ab63a8ad311ea2f71d7b59ab3732140a795e2a2228e5a9b714209732d6569b07b0d9794b3ee1d32702435f7440346b6a71f744aaed6b9afb7a5b70721c687fbe3a74e80277e5a49367ea530139b6fdadc338011bc9f5e531b90d22a8e0c982faeadabda027b09aa369dd740b2c5e3993035d96502424366766e9eeba1df9655c09a825ada63bb7df3283a3794524eb4ad6bad1b7be71a6d8dc66a5c844c5f71c4af48b46309d1eb3ebd0da7f7c0b8c7f0b88f948bca863cc3f091ea2a77ee783a40466bcab5c4d0f56602e9daa04cade09dd52054c1b015ffc8b3041a09b3ff4b7a8f8f745bd27cfd98e95a15b9ea821809c142d90af819488941397a6eeec35994f94eea5105bdbf5f343c202843765649caf1ac74a11244df8593d77d7eff6e0b1fff455836bf717f8db652105a9f1beb4a318a37729dcd763433b389d464e353112 (by decide +kernel))))
        (merge
         (merge
          (checked 14062 390 0x7a6c83d1b12aecde32b1b834baed153d3fc96fbe19e6feda650276140fcf8562d05cde0b7331abdbce99192fc37346bf1b82b8e045890589e65e8d73a0fa91428357d171d98175c5fe76a761a0ad01e2b0a069b2c7c2e3759328398b450fd3e35da81a9e52a4b3801cc479b9573f04a15e11ce3a0735af74e737b49325be9d11d66ba52739190beaaa3d47ee22d26846e8060c3edeffac20b44ad18c64473ac6489857d5b08c84d285c85900b56fbd746eb86ff9d3401c4315670d08a89c5c5b6cabaed159824b3267904615024ccc1541e6853d96536a211c51d2b1bd543f39253f2551853139d0b23147b17c01ccafb74b15cab9dc3b4f7e5ccf7fc07114fa7db473cb3326879130427e2b51178c40abb2f8e3e8db2002c850abdda999d82dc0c9a2d20dfa3633ede2f420ec120e3d97f589a9376f2da69a0e349633f58cf86fe5ac3504c79a2b4c51541b18e3eccadfb7928d1f217ddadf5d83a554b8bd8e57902d0814f1f7e4ef0 (by decide +kernel))
          (checked 14452 391 0x214d2893587c7f153064ed9aa1568ea2d74073e59f2ab814e3ce3ef338cd8d10b5544fb0ee29bb0058bc5df0e3d25d730726c38b162f19cb05e31dd3b3d25ff4e3f40474f6f8eb6c901ba8a7b3423b267ff62244195019af951c51d5bc032d54479e3549ae02376d151e297e882f083b469afb0b8601a3e758276db0f99d0b1141a4c72b8d682ca8f5ea1627f055151ffe4c74cbfa1dd5fd7f82e992d423342d1520d953e5f1e0f10a1f13a1a23e53fbb4c01b15d4b69b0ba47ba2bf5f6342d4415321834762bade0c70074442de679a5a9ab9201c9d15050845c9990945ede9673022b61da9df1fb6b7b8fec8433543b9f267c4d573260f531d4268a1e54f13f817f426941f3ffeba3495e508cfa747dda9cef08520f1d3836bb76c5d47bbf0d5782860ecf057ddc4e6a3cbb081d73aa2dcf32cfe75b4fb83a15677f53c46fc1a0165a3299d765257c9 (by decide +kernel)))
         (merge
          (checked 14843 391 0x17dd5693e413a432a2aa6646fdbdbc11708180269dcfb2321043a3234e0c24b9593914997f7cf64308704478f237915bb419e4b7e2f77a3f19160f029b2374fd5e6bab71f514e964f1f717790b0e9535758980878f96165bcef63f08d1310e567aa6d8c5b0d64f90dfaaed50e597d1e45272141d9e83308b5e76dce6decd56f83a37cdff7e9ac04a1df659c9df0ce132c44a416ee966551bef980db8b3077afcf1b73f788b9a1e3579e4cbe94e1f4b48ea60cd029f917599308cd3d4a26238fbfa1f6caf4a74291f72e4f0df8b5d000b4ac0d80ad52af61b3b2741ac6783f4b38fcea3ab85d7d645cc83b67352198a8be681415ab3df32a8cc768a9c27d7c321e5a749d9a1aad93b907ccd682813e3d325aad0bc3e4a68c968fdde4676f57aec42e95b48d829624b1c9e0cea7676d933b95e54e652179a2186f3f4b225558a4a9b2e0679de2e72f4fa7c3bcc144e5a7c5 (by decide +kernel))
          (checked 15234 391 0x638cc0638f862453df3ed09b1e47396103c04b599f2745869e68e2e3ad1936ec93cb01f37cefaf22a2b005024032fa1e09fe96ee532d4042b03a143e4841416b66ed0ebe487e992fc15d08d7e19767a16ea957e69b06e1861a0cb8b7a104a980cf1c12ccbcfaa617beb6cccf8e663f1b47fa778fb27f4dfab1935308b7aceb174e37b2a6b6a95ba5feea854e711c69d8ccd97d4891262565070c53f00fc910df1cf1ede8a61d30cf09055d83be9dd3e0d6546c735d7a3b528124e10e777234e84f6093025ed344c6d3ed90cb06b32457fdfa9da24b798cd66f5f33a2080141636f5d467cf7cc9bad1528abcd924e04ab29522001f0a1b2dcebd7d2de0977b0adfc4b82aa182a9dd6550109f5947d041bf7076267e27d5b9ed9091b7266a2fd4b9da0c09d1a2e251ec68b861c677836524d2029dc3b1125ed31f53e3ea52838c77040f84ff3e7017f2a004fa4915ae59b66d16a7809054548910fc284657f3fc796833443 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 15625 390 0x2b80cf4ce413a7305e36503dd0893898bc202197ec4f59b242766d9cb6427ef46a806d38d31b46e0b68444be9842191141168ef9e87fa4203e27d92039c1543700ee8f5163e7acc5989ed5465231ecdadd356464ab64cb6a055007186cadf4520c083b9704824ee89df061580ae9d253e3256a993e4ff6d83dc88e28098cb6dad6ba12165bc58966be538d3a77f12f36e9b822c3a232bc654eafa497e504d329a6dc2f3b64e414505f387d2c076e8e34b19a37792931a8d79d3be9accd29b8dbf13212809c3ffc4791e705fe3b84eea6f98b98761d806b47f0db36362324807ad69d325dd428527bb42f27b23900e9381d608dfb6ff014f61cd6531c2468956a9da04e3f7d64c56bcf5f1e11706abdee2f5a1e9d204bece5124de0059c50edf052ed03d8cd513b3d27de8f42816906462e2b26c926421571167a812dcdd3ebdc9613104fbe84ae6324968a1af3b5b37fd500b374a510731b1e381c5a601fec9550be8f2 (by decide +kernel))
          (checked 16015 391 0x383afb411ea21c6cea659172f3f9ef6b5964911882aaaf20009a83bd7788f30cc2bd885cb7b1b150b5cb548403c013d09ac2adaf8f8c4a430a9336a5e1f6c013aaf3fa66e9778bffa4d1d98823a474da6dda99dba5c6c46ebb7fd257702924b37e03ab492715c8ecf5eaf26631801d8e0b21aaf397a236a203a8d80fda7bde445c0ab601b9adb51f15c992017d4fd348d8aaafacf2cf4bf236dbcefcbe4bce2b3e71b340c08089721c035cef51767b9e6ccb685ebc25b775edefd3749b8156859ef9d38bf08a5cad4db1d85c1036cf3853fe7723e7efb2d8a5444ffb8587ce5820406475a6aac6f08f953aa0e96ecf55a2dada74cc9fdbb40f5718fcff90a3b86a8e7a510e3caf6d059464b11992c822bff5166c5aea4f5947875317ef5b4fa963e43979d459bb92cc477ba9ae9326da231e943953a644e948252e44682e74680a8084dd40fb734eeb131ed448985d8d0f (by decide +kernel)))
         (merge
          (checked 16406 390 0x1863342254c668f88857f8507e3c589d543a05b52049eb5386cb6abfea26510b87f80e6deed58759d7ca15f5b241eab150c2e87fe07e52e9f2bf5ae8324af271cbeee4aacb5c4ca9743de7542d6674c9f9ec80c03dc8e66a70ba475cce14cfd296cd8ef8abeb320de822df048ca88c9316f396e47f3abeb6218ef54ecdabe56cf267054fcd6afc36a88ad4d01672ef20cfe4fb1f81dea7282d29ff073718d1727e5380ac600ffe27583d9675a9d2bdebf71e6321dc14322a295acc06b95ad290daa2bf3a9fdf36560bf75bf475b2b094c68985e376656e16a3487feb7685f9990589d04e9fcb299b665a374273d21f1465fedf6ceed5f74cb6ddd40f7a29a21e26d0b12d9f8f8773299d1469764845d13120603d0454a459633f98458393aada8222614a6599dfc9690d764672966efb834aa89776d9f079c21d90b0f8146359fd95320e90eb520e1b24e5e1eda510896d9ec09 (by decide +kernel))
          (checked 16796 391 0xae11ea98e2b63f3f4694e2301852f453bd4f80904466b53b05ed99629f9ec573c21b921521a2bcfee0d9282852ec24af9f98e26b4fc43270503869091498eb64b568b3a35ae28959443faf5c7e015a6282040a713d7ecf47ca009d95f4b468e3765a4215ee71a40c69850251048d0dd8e4acdf1d27b92b2889f67c867d6b0fade6c8a6b5b06ef5aeb9bed051300fd02c5676e8d3f182742388609e0aea99e848cebc99dbaef1b2df113a97f78d17369228faab1c5f251bf839bf2812a5d6a61b5e71adc12b16d77b3c6ed068d5d9b152862aed0f06815ef83f486c32b0d6a64c27e7debe5a22f17522a5c2020112d841d0a7b2aa8e59b4885584c4d8956e0003a84a2e7f61fcae7895c17b9e5405847b38b1386513c0829b35fcb46270714b2e49c18639ce98ec0b54c1e82705b8c5cc0f16c50cd309a1c7bfcb9a80533c6bc215a613163a6368a70668fbe4c471a7ccec59725949edca4ae3b90446 (by decide +kernel))))
        (merge
         (merge
          (checked 17187 390 0x3d6a12cec49a551ea189df668dc9381c9139decf4a4b0cac7fe2849c6753423005a84171456e7a24707062a9c8d44242ed72ad275bcf56fcddb863ac04835e74dbf6a2333c0b5c62d88c2d63a99ce747291edd621f2b5ddf3c28fc6abb7b1564b55d76503eb17a0c94feb59825cc20f85a64283f14c65f52e478151b5797259e96d43cb54ef9646ffe4a022eded9453eddf6b12dbea8a351d6877fe77090e52265031715ad6290b4b8e1b0445d1a4ab779163524db78f98886fc53f48ce374b359931528eb6dbde0579a02a80f9fe3731c266e98c7d6db79413d46ea022882eb3d940e8e5d2c23f9693e9c32cafaeed30a1bf913624c9af24656273d750b9333bd260bcc19c97bf31b2e38b9467f5d865c39a36f357a471b1a346c40d3c9a8bca070d29d49469280dff34f090f29e0b1a0c3db7f87e49b6835461394df5e7a23e6bc38f9bf8cda29b7b86e836e8aa3998aa87f76771e983b6e3377c554 (by decide +kernel))
          (checked 17577 391 0x89eb2a98dcffb8b0cb6111f12e8a623fe04412eac6fcb30dee5f3f0a5e30b242ae99c1206130312f8a974baa3d8ea04900e930ce7bbf26e1b55d5c48e446b9e35d27091bf269d1c36d7b672ffd3165a17204f330f970fcf413194c27d94543d27e1e487c62e3eb464f77abb9c7dcbb599da4d2e047247f28b00988ebdd6c1cc756a0a245f2289eeb3a072ebf3abddc7df375c22f38aae82a0f692ef5cb3f8d882160c2693a6cd2f90a49419870627583ea9629d5fa5f29c8994d73d473925ddf8ce28f34247bb6a5eadcc450364d6b2c63b73feac12e43705cf72362630da9c26f4c9f82f927e177373e29b71869ff6e3ff82eb027bede993ef4279b124ef8fa4581980749327985e83013fd3ef866dd9aa2e1140a195500ff490b50d788132b97598e9dedee097460d191c6ff22085f2849b26a25dd24987037720eadd60ac1bd548efdc26aa8b7de9037aa67b7e838 (by decide +kernel)))
         (merge
          (checked 17968 391 0xd9ed07ce4b197467ce97d6e22af6e9d438f1dde25393659ad6d32842af1a100fc4d495abf9ff67b38c30a8ef0e70d25a9a4746387963dc8941541ff2c5ccd0f87f994aa2dfbe71daceb9831c752d731dd16d1ed1a15d45d1231147f520a417feb872b272c6adb581198e8adde2eb3ff527bd3a5195475972d20db68dcfb9c3c32fec4bad6b2c2d91ba2f98c8befbbde7bd566301012d0dfc79fbde67324b4e133c9df20bd66cb13853750e031da1b8a48eb356cb23cabe4a5a7448e50c72c4dc71d0f6c058a47f1eab6fda756a67d5718329a31a20551e2e8241bb7b2d2eb0a5a2f9fa998c30d167e12c7ba8dfc6e61d6e6c4a63e96c454caf656ee402d8da5ceec62a1cb8fb4c28e1ef701b215b13675e0ceee8cef97c1912da5590af14f6a971a9e19a21e39090fa2e0450d01ca6937ab06cdc575999f07e93c954232a4d484e358ebb5019a4d1cfa7ad7d3e4191f282258dbbae9476b22a0968b2 (by decide +kernel))
          (checked 18359 391 0x37c9f85ccab043380766a96b254de758606f66783e2ab56f234dda770ebfc637bb50b7bb488ab76423e39a537d7b73f589aa50f4594d3b42683c801c99ac426bc5530c9fd8345b0cdbd98ffa8995574c0a7cf5a37d8b2248b0a10ca0f062c8bd3ca840ef68303f90b7ca689cda41b886111d29181bfa08d2291f09303db5b89f39cdd924e8f5e8d0f8cdf8b2c1748c0f749e9b8b172d41fefc4cf90d5eb0845445a221e6e81397ed0460b181361c474a7122452fef0e0d124b63e56e61004282c8b820d0308a4287ce590567645c6320b231b9dcba700c3a6f199eeb1e1a3477ef8d6c9b26bb859cd1bf580763866e96918bcc15c8e1677203b66366dbb60bc9804d88f62e838bfc7d3bea6d14d92e620f1ad5ca465e746484f9e69349d7b28826f76a592ad64e8d8cb63d5a978a87e6d853e3c0c30270135842989a226713e155c7dccbed28acbcc0778e6cd55663f9f56499ff2f26c9dfdbda8793f6a05d265e4b8 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 18750 390 0x1393ebcc0cf0351fa386320a0946eb24833ee634ceff5fdf966e6212a399ead9a06ccbab20b4b281380bf8000285c57832465f1c29e117509dfe3336fcf08696275e67620086e98321a0b4393b0d0965b96df572970e8dc8e49c2d46a2bd530c332383ec07638b86c463db00dea01fe7f738d0bccb65d93dd56bf8c0dc37cf6f0fbc91f56102eadd668cff281ed5880e3936b6422ff877214f23917b135f1cdc1dfbd6784384052c39db8cd5db64b6b836e4dc9b87c2d6681a32ac3b088cec1131e59ad1c4424f42db2e1e660f1b402cb9b6f8bbe9a0233fbed124def98bc8de4811a70df5d94c26c6cff8eeb74b7b000564dfdd23491554b41b70aa0ffefcf9a3cada4794a6310fcbb704337163ab0c78d1d423733a31967547e373f60a4e5538ff01e335eb452aae9dc38dfaa0cd2feb0a7c98dd54252eb7a9ace5b576d052917af495a39d0d33bbe499f0d74e3004dece1acf0 (by decide +kernel))
          (checked 19140 391 0x38dd4eca36c543de066e153c12eb0cb86afcfb48498110a9cc9d3d454065110563d5b2a111fc801d0309ed57916d46319330225d714f09ba77b8e356077a4914faef82367ae626b36fcb6b693e2de657b26bf720b896eca88bbc4bc396ee6af531b602cb9431803c50557905e396b3ece4eab66292dad56a2752de14421d374b9d56deb1a47e631baf2728e31aba76e7820c011b3747f428b344141f09fdd6372b73c478888a56d3f95712921b910b1f2c2720a974753006552cb1b0fcab4fe0faee32d7e64c18651d85d51ce6d6be5d1bceb8bd8ad159894d5868177bb3f1c294262e71f714ae8f658ebd14654e720446d64804decd9f5db43149350caea0382e5d39803c0e9cef03c1bc4e0fc7e5d46614ed653164ba93e18b17cceefdbf4c13c12833a270fa887f8f2a9edcb604520d712a4be084c7b486125ac121e18e7c464b529fd88d197c7e5e9df792 (by decide +kernel)))
         (merge
          (checked 19531 390 0x1f4f87bd6ea23041c43efcda4d8b920b3ad8ad21302e20bab103bb17e5512df532b02b5482eb921024c4f5ed8b616043c31e1bf386f1a5c8e107ff13651e955c60e08ffa82770593e7db12e4f4ca4d6e575b02551a98c5695a7fe0aef7de05312e4d7ee3cc6172c39425450651092f17fb45dbb2f445ca7dcd60aeee8b8ea5db9c15ab980dca55098e690f336d5de5e19a63bd291d935ef460efe71dee149f1248a5935f3f2ef7523cb30057dc945e70d631aca7b1fdc73c029c6d44f9b35abe678461615acef68f5f493fddcbd90c037b92e002d4fc393c907b0077781f2cab3eb728af7ec5a86d70de57443f1ee9baf5e5873f49d7c2713340945b98a70f8b05e8985fe8bdf6ee30158264d2fd1ad2047a7ff15ee4751a794f479968264414277d91ecc182d7921322fb57af042dc109cb2f75982010cf000e56171f05308da569a94bc7d3d37c55e880d5dc0072b9aa7ed230077dfa535ebcdc3 (by decide +kernel))
          (checked 19921 391 0x306b161c14c8493504007411de7fcd1452548820fb9729abf4658200f81871861b2f052fb5eb52527aff30e19487dc3221e7b5264b9abc982c974b5abd4e1a8c1620b31bf7d136827606d0d7e209474d2c8052dac2e3b57fc11d11b583296627f9f522cb8a3ca81d0f0997dbd6803acc8d4f8ff36e81a9e207861ea98bf2a730830d6e7f7884b7efbe45c104d5257a287b85d72b9334fba0fc6c4bb6428fec67ee735ef1d151f7c1ab3fe580aabb4e957b00560197d4ca6d13c4884a4e23761da9201757fde1ac9ae1982f7842554bfba8da59c73811a59d2bc2f2501325d1bf1fb25304e034192d14e08c4358b73f4b60740c4ee2bdd6283152132bf582b3eb04732d854bf86d450fa23d6d1104a933dcdbdd73a8cc396c3c8440a4c0998e2de3266027f25b45b90cee7a51541916c3d1ed374a7797bcf0dae212f157d297f0c3b3f64927a77fa2e0b0471b1c94303383e03596a12ed4436c5afd27e2bf34d3b4024099b2 (by decide +kernel))))
        (merge
         (merge
          (checked 20312 390 0x987762b3f95748687058f36d605dca53fbdfb5fb45e49ec9ded2e52c7072d42cc625268fd752790986bff74d41ad95b83fb930ef56ddd3f3306db111ac407499cccfa48eee8d0cbc8a0f20e74d80a66830104780ff93de2367f99a8d2b79a6c303942563d071cef81b4d5d2694b3103d34cc6cfcf6c7d34874f558b21711c34637a59f53b76940af425e4e711f05210222159a0f95c8f12ed7e619bb825a49ea5fab2e2e16038ce6ee71ac1923137122607a6e6b4ee286d53a222e753bd92c335e1f01a0e80976cfd6f0faa0299870aa908cbc928295564515c87039fb9a5bffe15909076446e7f9e9bcb3b215782dc8092455e19b9a9dcc47c713bc1710a484110dfb9361a943a08740605c9dbd957edfaf0bdc1aaeed583e20d4a4676b1c1a8282d5a6a5c4c67c1862c7dc3966b27851b809864ce46bf8ab6a2e5358090feffc6f39eda04eeea2353d0b81ca337b162a1e4 (by decide +kernel))
          (checked 20702 391 0x53651c39f1bee48cf0ccd14cdc44e737939c5b4dc5f4b2233e068e12d14a8ed85aa167664082e1761978d9ee353d3aa5a8731c667a7d64fd3160e9136c990ccc7550ee0834e5b259a3392b0c62f58ad996aad153f0868cb5e0aa4e9f4c7c697d072a5ca0afb4d2063885393593102235f6096110481bdfad5c9bb9824f50f6bbf3446bd84458c4541504e5a49abf56f7a69b4c2eeff1c6bedca85cd3d57c966695c73f34824e23d2488b0cdc05bf5b05b75c512f3898c0f4ebd2ff4b739afac0bba13dcbe2f39e0ca8650d6d6aff0106caec086cdd61c1946d9b227309621229d129e5a0fde30e2b16cbaf3ac7edca9b70d3f9a2aafb682c9c6a07736c627fcb894aae121149eabefa50ef0ee357120add81fd5271e8e6698f3558915238187db5e65cffc43d59942f04366da541447c11c8f45adccac97a5479745fa38f82feb4581912e0b203fa541a057259f1001e28e41897b9ccd6d36d38a0d403 (by decide +kernel)))
         (merge
          (checked 21093 391 0x49c782f9c88ad7b2789ad33245ea3e42c2fff14f7921f2d6260c74baeef7be80faa1690e42374489e6a9781ff63ab7a00a582d41b59f648f458e8f463a94ec54c53ae0c2c64ca6335098a2b07a6fc0baa1ae6769618085c91989f078dda2616d13085480c32e4aaa1e05defe80e5633be1d742f8b66440638659f7e8784e7875e6ad3554cebcfa913eb50e9d7256bedee6d96b716c9065da6ef1ddda43aa897d85688e7800b0e9c8de94d8e3be0daa84160197c12b7b1a848d695fbd7196b5def93bb6e3e11f6cfaf871ac9a3efa94ba34002052b351b53f475708cafb37e3888ef3751bc80dc3782ba9c8bbde4247af34fa44a035c48a224b8b77fe5e70eee01735c1e7b71fe9a2c7ce7252b85a6f9667d4eeed51af85dd2d354c54061da192f297e6858eb7c22d882f735d3db166e68ab02189514bf840f74977dad57130471d438e6cbaec59828555fea1fdad888663bc4b22da1a3a6b5bec6b0bdd5ca0903 (by decide +kernel))
          (checked 21484 391 0x4c6262cb2c22b337a6751a65404b4e92885ec5c1f7b551c1223a8427cc88f782a23c115b2744a90ac7d1051896bc60f2826e37102d72464f2c560c76646c4047a22eb253ae617bd8531faf069d05e21797294028fb766cc218bc22c632b5a5e0b95e4d54658520a1c1e11efbacf5bdcd8053543fa31769062460c5953591b021ecdb9451dddebb16efcf8b6d3934272c30ed5d234d31a6a0d884f010d09b77ff0465a8a51e87b03bf0000cc60c76bb89ef96c58e3a51db15c2a36b0d61024c8d725fe9e8bb591115ac88f6d54c6fb885f3e798faec7b47fa186299da9b971c7f23b3135a47cf9af009759374e32f3224b8b0c1300b8e6b17258bee15063bd3b7dc984d8457a8c7cf84b7ccb6872acebfc4fd8bebaccc96e964c8769363732adb6f998d9126c834dce5b3d320befb2227b6c7f44988df965cc7220dcb39973966f4ba655d05cd40c90a29e4305b3704a0044a9e14a75d9092962cf1d0f062df9baa (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 21875 390 0x62630b53aa31b2b08cc51d94c3f0741629dab12bb0d797a1625df71dfbb7ebdd9a6e172982a6483c7e50ae1566a5ce0242a6a8d14d71ec3ed8a732fc4abacc434ab09c26b1c2d8e72dd7760eff4247c3dcf7e99abdd81f54149e441acceb65bec49d2e05f3eeb233f19d67d21d6176a21d7e5df210d3a8383384a787c4a07723dc20f03d2e5ef4dd2e9d78327192a1b7091599d27cd3d74470f716b2c3beb106e97ac3253b499ab7e136bd994e019c7d42ee5d95f29c4b9f088567d2da8997f983258862193e2a76a28d42c9f607ac56163f59697fa0a29ed1cde9ba90da231c1c498549b4362b8cae83ad12c907f8fdc1846f807d99565ea1dc6ad2e0a86c46b94a4e4285862b48186d5fb8dc8e0716ec5f377c847c66583ffd32feea03215510c1e48396a8b2ae1bd37548dd5e98a544006c7894c53f67c2fa4c55d4824a9abf87c7cd4b148b2f85ceb48a41 (by decide +kernel))
          (checked 22265 391 0xc74efdef2403d88992c22770799ff8c67ebb3a5fbe3bee6fdbf3d70771815acd347f69fd855515c930e3238e12e676b6fd77fce80ea71584a3ced874690d4f73572ce73a712217ddffe7b406a5295aa7a7b7e76c60ef3cfcfa508e6934e93e964af7e680dccd2f0489374c117a0cee7f1fb50fdabd198f51436f9f2ee046a09ee5468e887fc692539311e36c2f02de26929c8692e3abc3956250affef6905bbb6aede73a600cdb1bb4f66fc8790f776cc519149515923793abd6975eaf08d187c7b136ea7224ae0117c527848f71b783b1f23b48fb2875ca565d79adff90ebbebe95139aa8c9d13e2cbda6418bbeafb2b71783348de2db543b788df3bba6307315ac1891d8d3cf211a68171fc7794a93baeae83b04e2f73a01a94d7bf603351d6cd4893f40f15f58e4d3988e09c1684c15a10bc8cd289df9169acf898838bf6ad4727114e4d952cd56e9e2c10a924a39d4d648438f39b1df620523fb0b4270d0 (by decide +kernel)))
         (merge
          (checked 22656 390 0x985a1a55a89c1f4c8d8fbab446a870ecc50db8cfe704c0463c2ceb72a2dcf20f136aedfd4cc6b537f76f04a431a41d8043f1c757f193887f7fb1ac20d4fc64500d36e7ebe3ec6a32d425f14e76b2e098158c433f4335aab9267cfe225d4e3f585ed77dc0784df815f56a40f5ffc9fc7395e64697e6ed3a48efc2bb8b34f7e455a74efee46cf092d861f224c437d92b94475d8059fbad9c431b4a2b7ced3315336a227a1681e6d9aefaad3ad83359c643163acf587cf02fbf2503ea6640e7a0078a38f1729024a294b8a342ddaf227df0a952248b519b3f52d7acec1ea7847c2ec28cc04e4e92d378accacdf39a52e471f61cabc74642ffb4df790f74249b8c4bfa46da43c4b566418ea329a1f4f1e5f2333961e2293d45da47126bcb526d8d52faea8ab1039050fa064e2657e454339488d93a7e90ed08699deec5070b1622d3af39f9b585b789d191e3ed5ca4c5f24d18bf392465a240 (by decide +kernel))
          (checked 23046 391 0x39c7e24e918120ff35caf71bbfc6eec55c75698ebd709ecc22e171c5e3cfc593f532c65899a53bd9164ffefaf64efbfd257728abc1c9f05e4445f4e8a073d647744642ba700c62275160e9248cd61c8e81ea791f6ca7fac2565a5e29cc600ca2199ce08e31ba410f495780ae92ff4a03e4d59b61d8d595efee869a4ba05f4401382b73157437a6b5d44a736b41c5c0121c815d99aeb934b39b55fbf3e1a34527ac6dd274cef7f90a6db8ac698b4215a3dfbecc2ba9f233aad3e3eeecd174a7aa54e0cc0bb2e22d677b8291618edf8bed806d3c8062d0dc14ca767f47031cec7a3cc3cf42fab68c6b7dfd4fbab731c9306576cf4124639cf820a592e2d986fc1764016a9f5469c2abb772c3468058ce77e4b65efb28ee0231287bf642c50ba8bf6c8c97a0651b16dc84c2be36a7cb5ea2d85ff8b59efaf6f41bbc7d16dab00706bc9e2dd78fe18d895d7426a78c8af2cebc9ac3225b97cab94b4e0680bcba016193bfa3cfb13528e089 (by decide +kernel))))
        (merge
         (merge
          (checked 23437 390 0xe204a0a1bbb53246f48b7544080fd8da6ef91dcf8cd9bd921a2410f7391d1350e73003a3ba7077cc254c2326307e938582064f33ff7759d3cda6f69cc552380f6da89402aa550fa80b223c670576794453378849606f592f21861b8ce1ecc98a1bd41114e0c1c0523b83e7a458166f07befab801f4aa4c8204b160949da3615a27355b9955b0f6e9b89efa79fc4467d0a4e94c8f2bc0a9dc82cba91de1f9b9f37bdc586116cad49719c91cba4915fc055afbd6a2465d762e3f7193d2b5f24de163fe8547558a878a189397216d7df7e8e514c86d6f7ef56735ab1b883272cece54c9bf897dc40875d31f5cc5d213475cf86278732176e0fc796d127ec381a96cf1d9839b70a74cf2b99b6dc38d18e25cbc7c160ca27fe659621b4452810466ad471365c60f7805164cb26d8097caa8af328ab9619adf0e1604419a1ec071e29d57061a051b228d286247a62139cb16c3df8fe4444985cb14e78d65f0 (by decide +kernel))
          (checked 23827 391 0x830f6d66c99450f47cf7f90fa53f5bd66f5b8934724094b1407aced68c9a35e68fac6eb452e7dadbb234111c2ccb221858fb3a59c30aa3133bc5cffedaf5e5683ef64d72f4495fe5103ec6a08b5b38697db37fdd1ae031a2c03a7bca90031f475524036bae15ca2bf5e5c09e42f08e68efc63bab11f79fcceeb6c3b29c8c406074de4aa81f5953630aa240551c7f7e33e48e060dbb49f9fccf64bc7f1de75f93d03091d05d7447b076e3529c5507cc04f892497c2e19a37bb3d0108b41b41cf20e949037d0234419e6cd18a53ac0a008473cc2b2b3ca8a09e15ee819030380a41dd2c89b6cf862aa82cac5a826cfe389fb03452642ef095441d9a8c588e4b624ce0486f0c5feffe2b9bd9d705acc2fc1754adfbfa8e88a3a8721baea7a90045c2110b8f8f64aae67e00346428274ff05d214a0c704bf3beea25e9d0b69363804519063ea46af7795f0f82eee1075f7f0b4fb38a5d1a66a10 (by decide +kernel)))
         (merge
          (checked 24218 391 0x1a1d3bc3deb6ce45eb57260db1e66dab6a14040ce55c35554ccc50c8c89555284a83be9722bb23dbf9c8369d22aa4083c0694d58ea2462acaa48e64de5359aad4d75f11d1eb387590d43b45ad468b53eb5eb3205003e47a3e2eb4119a260a0e9c091513b296f7f2b9080c49931ba1165f97dd0626e47787df50de9e8b38569476033efbe471fea0708333fa32171fad25092a9c6929ddeb3917cc10111dee923a945ad0b0540f5c47a48449d78850e58db2beba8bb09d23f8d07883490c5bd137b32fc48859367a51ac6ffe877442e845162a48b33a930d56af64005c666d4c751d797527e5c05d6b56f56644eb9e3bae402662b91fbd67917e14401f7d6f8146251340c4609c21ae026dfcf939690437f860cf1fa8f811421f039b0c497ef76c34522fe4a1d5c6faa3c7ef319cc24f3e3348de6777a41e030c89c1daafa9560d77bb7543ad5d5599ef932955999fc7972ca6da2389dc45e95a0c128bcd0 (by decide +kernel))
          (checked 24609 391 0x39a2a3498751e21e978c8d163c25bb975cb4ec5e69628b272dc74e94cea335cbd1b575629fbffd8136a9d2b41404e478860c4fefabf128bb92290f466d920aa30d129e1e3dd311c8d1692f44d61dac6dca010506be7403cc2954e2fe4aed55b15f95822fbd852b973e0aec5d6c0ebbdf3a8c9067ffe1baf08220fdcccaca661590cda6bdf31a01c54241dc4e58995eb7c50e9ad4aa68f1374dc1f1390885d04f08c63242fc42309f1aee4efe5d591173d4591b610e411a1f75e5f5c7328aee225fba77faf49cb2d64f03695f0be36ed22c5ef7de8175193625ed8339a21e1287f8e05a36b8a89ffa04eecdb499c2f348d17e28b1e8bb0b86ba44ff339dec07f739c4279a6a784a3164106c43850042cea8d2b2ed46a4dc017244b675599b22d47158f4ef17c8f1d00cc10550623406782394ff9071995510bc0cc47c9b97e9f8872a29d01a0839f0297f2b033bb5e81241a0242fa88a824b74 (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 25000 390 0x22a302f522612e562ac8a027e73fcbe5d30766d18d6ee97c1fc2a589023f931df33f191511cdfafe8babfc4362ac2729ac75378c4b521a4ca7226db03efd54f2ed15669780e53123017633dbb3db7e97e525fc9b9a64e445e2ba72e3cadeda3375dbc69a4d33fb7b7020decc75f50dff85dea9959cbd1afc3f9f5696751190ada9e2d1648e882b9db0c4d9b077a32720926c4ba8b4ada6af7c2af9053090b67e7a268829015fced3fac982a75bfb00d501a1b31321f0f1d0af84bd5cd013927908a626d23acbb2966edfa996c5ff8de04a9607059dc1a882646cc4be93a74ed824536e612f865a9161fed1e7caf90d95b354b26c09c8f7068314718a4d0dbcf542190f43b6abb659d92617337803a4e69aed5e08137a78e88429ec903cda1c72932c31936336abbcf96b03af6c73e482dfb443b649c429739b82e08ba8508ce6ec757beca0b691645e9b8db5a1c0be7c1eec9b693f83 (by decide +kernel))
          (checked 25390 391 0xc221ae69b1386477ec6c1bd0fdd8d7faf643ad6d6e34c8476bf5606f2306dd0403e66abf24b88f4bed15129c32d8414e81556db3937e93e93e68737be1b65048b25164864ab45903bef1fb821e49dc7836cc2a48e029e5cb993e43d381a4fa99f553b0b9473971e5545fec12a3db1573d662fa8d312ab956d19b91245cdb0cf3b43edea4010a59ea8d0f56e1e8f48fd887de982611f427a77e1cb0ca768135b8993aa8aad9b34b8935aa72d196801c98315c35c3dcc9ec187843bacc7b315eba35a97770abd82ec68cf9c0254d73595a1eea9e6568c786ee13b23924d46e99b965ce4735af7c163bc4f04951cdceb0706f0f99870288c04276770646b1ce26da2840aed61f2f15b76056522a3e995fc89c14faec7ad281f0a97389c94820bd095597091ed58068bec3632132afa4e12d85932d62bfa76a40be858fa8438f89c27f590212aab3ff59315cf1d82221f5d6c6ffa3fa63877b1083243b721a40cc6d2d01368e514b2e8280270998543839213047bf701 (by decide +kernel)))
         (merge
          (checked 25781 390 0xeaf01e146a8dec936b75edf4f03a11b0cc5c5ee2b276a0e73d749e4993a66e992d1eab1f478d8e2b1a103dcdfd6bf7db194a64e2358f0e59108d265658357d12c4f7c2b5d49a55f2296793e82f1d15bac57f2b1a4cfdabb9f1b441138c3b8ab5af921fe081d0c630970934549d8fd5e9819dd2f71c323c09932fe65a1efb0024a49a2fe3b15fa3b2b48473a145191b27b5c84c42cbf185239bb8849c33c1f9c12db8e5d4e4ccc68bd07c37753334c29531c1a5aafae19bdac340658e711b42d17bcaf8eb155730d3351bd5c4529b827efa728b273d08710c52e8e5d4c52a57c71debe54ceb2aabc2f9316a75b1774cf254e782583c1b6249ecdc365ecc63ab8dc6d3e391af3f5e04c9c06a6cdc80519bb47cfa1f00e5f3720d74a0754fb26d34d70bbf4d805c1f9df16a60c5c6e7ab123f398a5062cbe7d3d451cd5b46a6ef8d9018de67643946038fdea78775ce4932a95f0bb4b4d48 (by decide +kernel))
          (checked 26171 391 0x21f94e5049b785c63fe42a1dea05099a6debff7cba77eb21fb4a7ae74d38be56ad35c70a083ee78f88a7fd02c3647e62558f4b5ef1570a21988babe657e127747ae27046e5f51c08e886546bea4bf36c6772778c0827a6be2e94d4f262a46dc6a6a7eaa3ac9a9d18804ed4a6e6b65dac6c4c2ed58d376b1c2cd4fb54b921f4d866a7c725a11c1866f3de3aa491c91281c4898119b62c548e2fdb23eec90ac8459816c33861f2455983c10bdd1a6a69a2ddc7d247a14342bf0a3d8b287d58ce38a781a90025a4b16fc93b170c644800dba0bdd6101034f406fba19203962626f7b907ca2af9fe133e6092ef437a2115cefa98aef38ad186b0895243f72a707569dabb22c9cde8b07815c73716758393e58946c39289daeef4a9f8189eefe81ff5881626b753dafd725202eaa88c528621aecb3a1a8c48d2fc0d6704782454e84cac8c5461dc60b38b7ae93317c7869d7515ff621b07 (by decide +kernel))))
        (merge
         (merge
          (checked 26562 390 0x437e64a60db31027d5ceb92481f2bbf8178644c6d8973aec1e0ef9db4cc308a550ea944496b0a2b75ec734196118bf599dca33dc06c4566f6659da51cef19cd9f8739331c943952a1e79f6d04d768b3dbaff6529294198ea5ae0492a61f0d97beca100ff4f36b7e8027953200d62114e58a51fa793561efd332b8c7a8989b8779c63d103cc028fcb99a4f15a65fb610958e41bb82b98eb3feb1403fbb9b806833306d98cec506f02de0ad4ac91a146989d52e1d7cea88acdbeedaa28cdac9ce59c35bc061a39f8d3422431c50356b4fa809a376faf1999e2246a99f87353587aa628a5e11ea5cb9b54e90d967a72e4d1f34a9e72c67b4ad6844c6e72326b349c93c33d1212f01f9b972a3855fdf7a8bba05e8a8838a786a0d3b0ae71da7d9ce2ae8d65a3b9e2c24939faa48d5de81b995c6ef280ad17d76f4936a3ac1f16a74e216e1f95daf71d84a58e2fd760a322bfb62ec096bd6567b2619a9f7f6dcc951e7eb5e572 (by decide +kernel))
          (checked 26952 391 0x741ba7b88506372c7431bdaf3095c92a655c10b4ce245cb25f9b283b3363d1af302568efdef4946a6adf6f6a20f7bb0edc085b4ca242088af6e7ef58349232648c3286530c35b9d14fe13782c19f5f1440b59b8c6d3ed37367ec7248dea17a25e63b86fd673a7b5287124f6b758309addc818d7b18c72c762353f04eb2d214501b0ce0bc41b5857bf18b46236811e0dbbc3531fffc0f1eb2e42d1b4dfe48752eb7cf1f11d45a3bd46d7e10260716720014269f391e3aae2d05c63186c1ee1e9dbfc74b40da939ea2f024a2c196cb42aaa062c13beee92e66e437f9f20a9612929cb10d46a40d67835263b211b0aad2480532a5b464372b926f2f7a357bc414c636538d538774183abfe8a0a84b4ef9ef2e8043a3a689830d61d57fcb5d14c694cad5293c68c4c0b9d96ab7e992c5e1ba60ebe9576f92ce7a18aca3da8562da7a20f87a3d79d7c300446f55197ce4f0292ac8be20675922607d4ce9f7f88ae61b67aaf (by decide +kernel)))
         (merge
          (checked 27343 391 0x2eb4aa3c4994e1c31a09350947975dbf0df6ca8b3c9f60900ccc8255988c360d0c81d7417ebb407b9f93f6a354591d751ddae982a039af15f48e6fea87f4bd7566461f5e59f0bc5741397c89eafd28bad73e8fb2c95a7590604e242148503d88238f067a6eb196a272d6d87d5571c91ccf30f3d8a8217a3acc0e56897368ac73eb9cc841074d288db255535a0483c51d1bd8a22d1f3158aa2f56fc85579ced5461049a523b581f128ddedbb2732c7b6471de8a8c9a8dc87daf83550539a1431b9250a15f78326e17d7303326957310fe7dc37daa0cdc451a36f1e984286908a75bb7de437c08b9adcf8f6128723763f5f9f00d1174e9dd76ada44900238f27e90cdc180efc42e7e2d7a5f9ff969f34b0d1af4cf9b30a144ab1b5d8e00b3fe2413e28ff4c9e9c442cd0c4545514a76b61bb5ffd473b6daf7f78b230c2909af06b3d65eb3c3929271c916445312d93ebd7e69635bd6fd510c8a91ecb15f56326014f64aa0359588203f4899eebefed4a3ad0 (by decide +kernel))
          (checked 27734 391 0x58f32991338e7ed8014bc5002cc84f0a7ab381a08617305b4a6d4513b428e60f22727daaa9a76fa97d11a47b73d02bfb47933e3abba2c15dc39812fa5eee4d67626c5b6838fd481a4946e1471f710502a31a3e2c6e7e639237b0d8e4afad0be41b55a239772cca775912d36150dcd5954455949563397eaf9404032f2a80de083a8510ff5c1f5805ea175803d040c5af5e78fe008f0b3b6ceb72062dc852439271d57a43d5da276015ee531de7e4ff457160d0ebc8959ccf5b6ce46f1054d3e2f6b39f4d23c34d2ae1ef615678b2f37b95a0d5c025b573614fc4c8852031be425041bcd2a55b1eb0bad0ffbab44fe2212811cac8bd38a182d1393d7e369b0a845f01536d130943992c4f045b175fb803e577a410510f38985b24d1eb7fa29766a8a5014f5246032b74ec05345f4baf78cc1fa6521366df603702634f2b4969fcb0aea8ff0016100ea90725c9ac430f8dcc9c07d974 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 28125 390 0x1c5f1ccc1e3c3e83d04fc1bedc15cc2868837ee38e71358a0dcd328568017d95f1e3a3aac5b031687156b9bb1d25e5b3b81668f184e7525529327c87d46d9d0a854e294102e19f6475fca19d91257edc1eef997ba03d6b5fd967d6fa69258ded7967130358289913fa6d472bb8283c136b5933258e609ec6106c8d8108cc722714c5d5dad8f923fe20b0296f199fb85933f7d08438d92f59e05b0178ee3ec76a22ef55aa9a242752c25be7bc2cb6c78ac9261d28c296382103cc271e371a45f86c1e6522132d9f673f03e2cf2d50f91eb91652f810f515dbe95b9d2251b6b19198e6dccabbfe55e8a839ab1c3fc139f00942cbf63b9cd7695213fa501263ab66bcdac873bde9f34a564426181f6389a15da10c8740a3205fa5b1c20e89adec9cda00fc223facbacc608e42810f2afc13f72569ca6f541e2fb8eb56c6b44766f38d6f1ad5bc9d49bd54608da7ef4487925ca7621fb2b0731b3c0103a68a449c8ba18b0091a7c7 (by decide +kernel))
          (checked 28515 391 0x86813f212eb360ad903ccfa73135a855c135da67abd7767f27e745a176666eeea388e0c2fba9603a587daad22d26ecf3930ba39b83f316d630fa30607b35442e7390894f90753babcf286f18d188b462178a7074fa257cc245ab7e80f33606a2aa5a0ae759c5515b53de1332ce6845d9a1ec069547b6ab0737e25ad34e059922d5c830d87a9e712f4d0620dcb385939c8a76b4215a4da95702d210f6284dd03ba262bfb6268ed6be3918bab7a01b6eda7c732fe7692373f8e30be762fef72ec0e465e473605155c454bd0b804c3c8fbfe3a9fb3e0b11b687964570c1224ebf92dd700c91813df23368c15f44ecc6960ed44f084d443c68a2be85f06844f057e6dad1d6a1bb48f452fbbccd653f6db8de501a9ba8ec259fcba6aad7649de112c0dbb6de4b9aee9fd69df4a5b4b25888624cb0b0dc7bb8db37c6a3880241795b6f05123582264a0134d0be1a1026fc18c9dad82c77780fd49b6190e7a58b962 (by decide +kernel)))
         (merge
          (checked 28906 390 0x3697b3ee0f35f29bfc2fb62484a0c5861652ae9fff7786cb9a055fcdc8eeb252974c5b59f4cd803e2885e724ffe72b63471cfc5642aa6f6ad5607e5caa84ef0c911112eff0ded41282953c04559d43b9e111e751e958f24f1bb85e501be8830dbad13ec2af4907ec74bd8f9254f2fd0482eda4afd339b3ba7b148edd3f60415ca87fe1d8945ca296cacf52328fdafe4dbf47377ce800204fca9920ec51afa7059bc79eebbd95cec917636ee68fe1abf3c6aeefe7080eafb61d04e123898761754dc932e81b47700ad403a0530bb3878be0d0b884369663d814ba084a490aabc47cd1ef3fc1e08f0fb9faa8d107cf80d77c1d0492861f111e9b0a334d11bb323e85bc6b0516861782b35f1e5a0edac0da4ffd1702c8c28672e7e323cb78d974af14423a0747df7da2fc027d29473c82efcb5ec933446666ae0eb1aae744dd1481b7f160653ac6816bdcea2023be663e40fb39622ba94288fcc328061cbe33c32 (by decide +kernel))
          (checked 29296 391 0x1a85d4f0a24c8e72d78b71a26f31bc62e6232e96ea2dd80a971400d829b4bd161c25962ad2b173fbbe7a141af70cae7bff39bcfd0597c038c8808b78863bcb18bee110993fdcc1f616f1ae42dfa0c33654dd2cdaf6eddaadd02d13153047e7be740f1cb3a24a69df744163ec9f9a1d456d8b1438c9eaef9dd5622d7bca3a75ce7ff4f7baa8a6809ade9c053ecaca9488c33f2e866a2c61adfc92384705e4188caedf774a10b942def98f2d25b9bb56f16dacc74974d7a3db605bf1301c6942a763acdfb2a991fdf429c78a68415b53b1f1b0ec7459969dd8a8a79179c7165b3dc2f3841e77ede9bbd679d088d8c49d586e3f4da0610dc0103da893a8b3aef0f01775351d225ba6a18e5f5df51a7cec150927cbbddeb5bab3d83c1d92404735d8b6d7b3c75b925c21981ae1462fe7718a7410e614cf5d646278517e14b1a316f80611fb97b56f52e8ec28 (by decide +kernel))))
        (merge
         (merge
          (checked 29687 390 0x24360293706386c2e798b30e230a0f3c48fcedc6d4b75cecd0389018f6a24b626f363465606d2946af97639c0b75cea5c54cc3ae5963283c5091164e6b0fbe07451da8a39987e123fa58ebdb2a24f0efe1e340011db093b24a55cbb3f94c03f58da43a2332a01fcf9fd1eff146446d2019da6a9b87ea66ccd71affe240f7b6929c9733fc6fac603cf609d0ebaf005a8f7479efdc4d0a123f932d949f102d10c8564f6ee05d63e054d2a29eb72d97e08bd48da2015dde92811c131c8a104a4366593ebc73a3dd547ba6301b77deaf44d67684cf084107add21aa88a9580ee2b5e77601b4a2cd6372b714289ced148cb144f9e2eda2b039517a4c7a00c8632a9d2a6673dc39320b2f9b8412b62746c4773e1f3ce0f0f9e38a8735abb9f3654e90a33205f01b23ab50c65d1b180ec73674e52f05bccf9b29bd013443eb9afffdba4d61788467be16c5f64be148f51ad16bf850bd121b4bbdf524073948a0cb6 (by decide +kernel))
          (checked 30077 391 0x277e92dec02fd62be4702fb449d790f5bd628e866924c40b287bb101481eb902c00346ca8a89c8f51065eb9077df7656c725fd9215ff26823a55c004906a2f5a1075b158c57b4a20dee543b6496a1b2d6eb71d9902b90809561c215c34f5937713a1e3625106b48f084fb32b94f905b9db057633e20084c7763a1b304c2d9760b2c9e4faa20b079cdffa0e8b9a1330affbccf0e22565afdbc718b5f63cc5f7406a84385b392bb7762fb62a864c5494cac67a6d578e0c7102a86a9656dec402bab438d8d83b5c6ae6bdd96971663594d4fd2bfabc6deaf5110eed4639beba58e8a6dbbcfc15f4cb8caaa01e252fa1e25a9eb23e5c0e3bcc20a2c4421fc3289e294917836894201aef2e289593df2f4e5838e5a4b8ec9f1c3a3dfa6c177de7923e39d276935bcf9abf12da73aed50a378c899f176dd8a507e8f185257d1053327285a56bc5b7d67a5b8517e3d075d73bee47ff679b38426c6f4e09fa2525b02ba64fd3f83b27c3250b241d0 (by decide +kernel)))
         (merge
          (checked 30468 391 0x1a58f3966cb23f1dd2990870df82d9bca228383415b77aefdb9fb8a3995a8c2fd088865e1f86458c58b2de5a3fa657b3b5a421260fc077364a92050e874a00dc8378fc2da7969cf8a1aa05594aef731367ebaad805780676a388dcd90007ff308684e8b26ccbc6c6d44b253d57618a899c85d000d74abca34ccfaac616dd782eb3bba0de2d50a4af05910f2f50e4f1628fbf34816ad66c55a13a8c0c3d43c96bbebee4ba270b9f34ce874de6f856b74d68db79a9ea5e4dd21023412ab9b2e3c850eb065fddc60a083895665e2074829913dfcdf21f00bfc8f6ebb1cf8f2aa05682377dabeb4a111381856ddfaf96ba35bf3e9a5294b92c8341c49931353f3b3297a720798fa084275d6759bc591e7c50dd66d48c15f4fc1636def96b5884ff2e0f61e1c7e250c8519a37b6071b77a63ca567da93804d55d1a4a175540dbc416228bd13c40a80db6b5f6fd63fe4e1098e78e74ebda (by decide +kernel))
          (checked 30859 391 0x2c55d5a2c8dc6c3d936d10ac7e1f53264df66321e5b8c0d4e94593a277c0b284bb827699cab7f6c798e9f124349ea16a832a7a2e275a4f95778cfd2428e1d94d4f9967e10daf9b1f74a78984d3c14302f4d02fe6de4907bd65cefa2832ebaa59642de895ccf271ed023f61fb0b86efb8848c6916816031d670a334e4c2b77836e5b2927318978cbe915da3aa3295bb9daf2ce1e540c3ee6945b9dad91f396849ac7685be6478a074b103e1e5014f368639540008ca31a7fc31e0cf5a629ac9290f29b54526be43cb3c6c32b3ece4868a4795eae14ca003f6cd6a893861a77915581e0efb372a34a01b07707d353cd7b7460517a50e4db699b0696e9c552f28dc39b36aa1669ee941e5a1c5c9130ceae762b2710cbfe6e066ec01014aa03d56ee19805c1188744e15d31a6e849ce9ef953b63e0cdd84de8787b4e542836af6906fcdfabf637b412bb2af89e831231820ed50d4fd7ba22ef71c3edeae486d9d162a82a8d44c1b4c433bae8b2a330 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 31250 390 0x3cb14fd095fc39928a49455e9c0e73137d6b2cc38717ff218e2db05d6923e84dcbc6198b8cfcc3dab78a88256adccf60407c49863964e2b8c3719207f358c074f41eb9d4d6a211b602473f442b9e23375b741e25bd505d3e2d06fd6f6831c4f06f97982d99828f45a8ea2ecb83d61feef1142e2799aad526305c7f966e38d512132c9c8fd923fb3e43bcb74c58dd251d63f698694d65694a5e22344f80643681fecc3ddc6e24961c46143727cf3398ddc5f1ef0dcd6449431c6dc435aae52218f2ed83f27510ca53b3722a48c8ff8ef5efafbe92cfd7bbbd2fa1a144f0f7a3a921acf2ff3299660a28a79f424911ae6fa21be31c1113f9db4198c0c9a0ccecca9e364e5fac997576f22404b7c905cb8d1653aeb2d557c657ad1b69c70cd50ce55042214c63ea14f56d4687c65a6907631b564730e13e5732eaceea0ba8e69000e243126f7344a873d7ed0674ddf8495dba90dfc (by decide +kernel))
          (checked 31640 391 0xefa27d26ffddb17cc388b6b40fbbe07ab34c94c97f1fe508359cd582ba6def2df6149e99697df2de69f785e94faeb5e512cd1c25b61a0bf08494d97311ffbd11fbb5a6dc8224075bd3706db26eb32ebf4bee0fefc73a7915d8d7628a00d9f3c5032d21990a83b1f7f26c4463a3df0d9455ddb17980ff2be8b44f2291c778d50cc39d32d3ac7999a2715e760fa6526be219ab35c65a25db02400682d828310c2d52264110865024fc6042d6d93ce0483e91dd1a30dbdc9d9f49f8661abd5f3d664504a4c709ac25efa67155fc983c1298b9627f302b31dab85e0ef9f2f8a12e6cd1cf014bcd0199ac64f4cfddad4d7f7deb5013601febb8a6795f1858f968fd45150c4d32df4cda4c3de1447936a1588694d8b506eebaf26f74c30fbee0523e6040b1d6bad80c748e9f9a748afa3ed910439dfbd125d7b1e289ba7f697c4103c8c5e1df3b2b1f040144774450028f63ff62d7eb42db8218ca04aa74a62f36a600215b582af0286f2e2860c5096a24ae1fa2b254e00f0 (by decide +kernel)))
         (merge
          (checked 32031 390 0x25592b015b2a1d5235a5d74fd8d17ab7a4b122df74000b2af1525fc6400b5c512f06fc84fa60edea5b8fb96b8de9596bf6c9c252d146c6e75c7a0a6ca4110a659073626b03ecac55354a9cd60140ea7e5bdd545e5b4cc52c61ddf0c54f69866340d4dcf9a772d8ac128fc8e24d13d3535c4e8a2185634916bf50693ecfbb6ee0e6decb66574a128ff62b9e780a87b5517c5229be8c3f3de78a73aa6bb8ba41f645950375da3443c4e403e0f275e8aac7f793ac1ddb86fe9d7d8397818013c93f139b8de1d24b2722b303f2d9073430c8bbc08a1f8d7a522d4acb7e1a513ec0b8aa3a00df4eb36fd5b73e1456660f0843ddd77badd1f05adc7529d84dc1288bddf0c319cd000d61f7fba89153017b2eabc01b4d2e67b7081674f48809d74552a03303c7591969a7a94e87477279d9444817c748a004c077b618a043b7e144b3f98bfd57e2d7e0d4317c0fe0594da3ee3859d2 (by decide +kernel))
          (checked 32421 391 0x1cba69060b04f9e3438bfb4d36f825190a0fd5e56b6833bfc2af6d316cc31e241ff41866f22e9fc67f4a51c3cc8bab2c90328e512630210766883dbc550c289a591fd77b1e4840cdfc7cf0fa3e9646b8bece2afcb9a7444688b42a456ecfe58181f94eacfd33de17a01ea933b15a3dd086faa7d01e419a96254207837c7f0d04067c65f59ae4220518060e7b37c08681cdd0238062c45e0c3b9457618dfc365a1d717518107177d77e62607e13d3c243b50d204515094e841c220ac3443f814e45f489e34991dd19ea49e031af6f0adfb0e02150b2afd3ada77be555c275c85f904e8aab49e46698c81cf5c90886afcce131fe050c7eb05e0227a99fcec4a4290c31e3f889514606308324981b358873081f6ffbcf71c5a62778f4c9afe9c303ddc835900044b78674ac35b042d0663f8436d2dc6b86ec7e7247b1a8e5a35cbf67574026c0aaba0b4012b1dc900e7f20228a5a082483bdce6 (by decide +kernel))))
        (merge
         (merge
          (checked 32812 390 0x2fe0f2ed360dbbd6a38e2622be667a89b3880babd1e5e76afcbe2f807eb192be231add5919bc56d4bbac24970bb16f65ede5ed5ef7b039351fcd0fa3f00b1a181981aed02e83f4df1cd823bee5dbb96a6f8aad2f9af6a7b108fbb34b53c6d9d9ddf7544d9ee84df81dd83dd7e24b905b8360f4967504046a50e9aa0a16b266146cbc90b20459c05eea6b69687586b120767b126a66a44d7cbc523e9fd7cf6d75c2eac86ff95054a2cf1350137b1f8a618f8f2fbbf2250f0e00bea65e8a3178da9782f81971520a5d6d082413fb2e01c4849d28699119e0f6c2c60dd9cda91fcdd01aa0e2fb845bd59903f7d15ba11a8bca9be06d6c9795f25a2fd994cbd573e7f1faca82f2bc029926b19c95d8c11f7b44c183c19a15eba858da50b5c2fc1870c6aa88bed76ad99e21ee75afa139b0462de95d0c43a8faa55ce0b19e23dcc106f72029878db09025371bac18d7d6fe9326b7d050e07f844731e0823d1a6e2caa8ee6c9de7351947 (by decide +kernel))
          (checked 33202 391 0x4f6dc2a00b6c63f0b2c8e5e5586480b78e4c3da2c3ae5055683642a5b5991c10782d3de0f95770d340e9eaaf1bfd264081e19c92b2ee1bd328973348aa7abd5daa2e534ca8fd2ecedb6275e883ed63031c9163509544084036338b60c6639869c612248461950b0af173968226ddf647054ef48b6f69b644de17ebf81d4bbc7f81f53c0950345faa234eb412c7ebdaa451bad8956eed6876aab8086f218a708860af4cca4bc432b9551e1761cab1f9c4836e68f867fb0dc3ee74f857e92227755c875faf43cf595eb51eeb03b7d1872c2619d5753e3f0757ef9d51ba33c4138fc2215413ab1f7e764ac264308352e3dc97a975abf94e795c3702ccd1c46eadecc7b9340cb50d20966a276fffdace981fe90d92e7862af40da3c0cfa6b1427da06c77803ec8c279c7dcc49359ab2c43b400aff71db5a2dcb2aa7b628fc941ef6df39984a1c22226e3e89bcb040cec86d385aaf30601d84c1 (by decide +kernel)))
         (merge
          (checked 33593 391 0xa0ade75c23dbb52d6c93ffa00edf8380027fdcd86a5f05537d8c8603a655c1628d000706cbaf08b459f162cbc6eb5a7a426c1c0d9bfcac4d09626ce8f1843521fa61d8d2479846b94e6148d8ef55ceb145ea7dc1cbffcf088f2603245af6d6d3a69b1be3823730f0c6090019b21a37b0eb12bc2c1e565ace79faf651745828e6b20d606af326fa91c6494a9ede48a25dbf9e6ee278d6e25b74df832526b4a653fab6747f77ba4b788f0a40971fff00e0f6e2ff5c0e9f4a6538a4702fc988872b029404303337d0d9dc45817d96ddf8ebe72572809343dee31d70284707c996372c930631959d1fdd79f3da3158aae57ae21621d820a4211ae710abdd2eacf17172198002db02dc498bc4e60d6bcd9f3981202526cb3317f8e97591c45416fcde7b2b3a1caeb406fcd1043c00553f71c9fc7a05b1e6e09831b621bc2f421a96664df22491ea75c6c40d2c4206ec16d3d525f072b458053950f7bf11289d1d0 (by decide +kernel))
          (checked 33984 391 0x4c3167c0e160de00d059af4491cc727784baa3c1b17276c12e5a0d19cdb38b1753095d3a7850d746fbacaa813c4932266846219c399d35173aa427f624215831604db7a18ac46d5a11b220e9438f86079a5adaf6d3b1a9a25a15f179c33f86fcca81919f5e549f481586a501c70fcbcfc757b4c0690a90cd9b939753cfc72c719dfc7ba1bc47c751d0516f9c9f60132c6aaa8f360bc1411f29a78a05bc50cd2ef1c9387ad4ac18e05b743ede6a2a7ebb440a7abe3232d2f3f63424e63799c69679c014e3aeac1307c43956c47a412e574b16787c0e5062ec5848458f8be4da1e2ddf21b9577625d1a655e75cc17e4ae93c43a2a6779597b9bad2f83d5f444e133b1964f0957f4d3908cbc71d9c8f56b1ce6b5011ea6f9c7799f5cdd8709ecbd3163890c448145e982b8a455383b6ca1293f448138dc3fefeec5409a19b339934f538b0447bf1701f6148e5181d9b357939082d4e9f8c07213861aefb10 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 34375 390 0x58e662a77085bf583fcca992935a84ddd226b647530e1fb8ef7d3794fad3e9e67dfd43d2a34757e51d3f928950d382ea9adbed113d718eef027f79e5d44a1349db6ba6f615cf5b6beca2ac505576844bfb95e97c04b426f0f5490574773ab6892838d79fe6f5aa6105b450629d619dbcac09774e23dda186e852aa9ee20e9816d5ba0665b77cd5871db052e60df900a3d67405c52b3f17fa10778672e8c9eba69b037010c43986e66aebd124bd3ce647aebc8ccec6f5df2ba412a2e195dd3b7d7953a0771fe82f751637cc538e703a42b97c4ae1c4643beee9e4cb778d0d9720018ad8d1804b6df065d0db3df42200ed708fed85bf0ef1486008fbbf432b69f1064631c3d3dff7a4dbb36752cd731f76aa370b65cec5dfdf2f955cc3b70e727b3ab0339f0802cc0722f8a54318bded5643cac0a7d8d15c0c95b6c0011e8d7ff8fb164656ec9bb5786c6fd3c3e5bf1c1ba984d39ae38d8af7da026fa2e58a0a1c9f7d5c7d64932c6acae5074c83 (by decide +kernel))
          (checked 34765 391 0x1a6265e83b0be252514f4f3581e6d9e701855b466dff89a6deade300e11623d0aa88ab229d9dac6dc4acbf3c8075d9210ef817bee6e8a25c4b04045be691cceaa82a9f0293fb5b565f1664067fdf690271be1823ecc35d3b6864b1678ce09c78854a8c62b2fef7119935d25130d440bb1bd0bcbb13386fa90b1336a44d6edfca292484b7b9bf571ee20d25832005b14f13716d67cc425b00c4d5d92e2ed575f14854257b988fdb8117898f81118e1684c244bda2d9cd58a9ccb36c870f5e55c28a1b7d1a24e75d83be3f5dc6657ad20e2fa3fb7629f33079cd0ffeb15c2b16dbcf81ca96cf592d82407dfd5acee33663c0f2f72277250d65b3b49ac946d521a97c7f5eaf482fda87b7aac88fb33ed9ee366557944321f135657bf1520b7773fc91d4bfecaec8d172b0c036cd5a44dd70e6070dbda73c1f0b14c3e661e1d7c7a151f4da665e976468e0d8b09b0b0255014c0de4621923b9f8f (by decide +kernel)))
         (merge
          (checked 35156 390 0x1cdde147dbeaa18969ea022aa3379644eba9f1bc49707d285fb0c8dd807f05f70f155d4db02d79e087f0d60f914cc1da0c6dc28a9c7021f9c4a9d0a35b58fd12f274315f5ef8741114256b2f914e9c70a261ccc7235461ac8d7548ca02397c85b9d579880c233d7b07756929b0bda572b92faa2d09231b87811d2c159b3b8e5c90b3d2a190a2e46128050061361329c5328855782cd4fa0798c5bb034d866edbeac39afc5ff715edfd879427c00816da8b3bdc9fad41321af7bb1203e48ad9bfa38053a2fb71e7e893acd69a0930bd3b8656d7f3739f32547261eafd4a5037759cb2f783f88604949de4ab30bd9ed2b0784567145a6d87b9f77e58c722ec69a46f40e7a57bf353fc731ddb254c07a8bfa95ac9c398bfedcbcecabd112ea7a3d9fcb6a3e99bfdb0d1a96c9d60474b6ddd6243fea7373c9356e9c9495e212005d7f25067277c5a0ad0002a1083956e5e3ff38ed78881e2d3509717c35b2c30 (by decide +kernel))
          (checked 35546 391 0x63852d48876c4b64499cc9095592b65531c43991dcb26fd99690e8bd228fc52571e69e2b6be1ca1f8c26cace58adb3ee1e93a26ccd6bd18aef031479d8b611f594edb801b9620ae02bb8202c26c7e16e0986b23443f262c58fdc7e6e64215da32651ba569d26e947e6993304a64bd1bdeba952eb760c9743ca977193f29a80eb89c32f5843c7c3caeb61c68c3fe164b6bd80b9d9e6d7e41e197da08f62cd45ef0dd61981e86a52e1583896abd92e3037402e7532cf9bd5a7c6068d603a256f72c7838c29bdb76bdb2fee3912c58aaac1dcbc3f81eaca8e71f92c85f8d6e9ea2680f52d8435b08683644fd83f90957ea41db2652d3604093bff757e9d0b3c076f56e944b2347fb25cc5f18916e6b79535192f9af6f701a8b05bb5e19b6d7a6c38ab5fadf96cdc41003a085009d30a691f1e9f4e875a424632e417f58864879fc3995a1ddb3a6c32ee3394550009c9c4d97a1d3c2b0405ab266d52e2e8c9ad09a014e097daf3e6f25a9722d26b81ec09d0 (by decide +kernel))))
        (merge
         (merge
          (checked 35937 390 0x206dcba72e07fdcfbfeef2350519e73640c77730ae95db8d9fd8f7ab29871cc2cb0ed6c19fd9ac4f1a850c3e564ce68d760e062b9dcc26227acd8d3e7077f8ba059851b5d2d217ba79068ac4a59f0c504369be32879a8f2a6e645b86ea9f1f37fc8b7151783907f0a7a8bd1500021c423e8bed61dd893495d53a99ce1d01f360e592766e97cca3f33072fb27e23a7679d932d4a3b1a7c5c8a6581d7df6b216c92771b36499994d32fba3cf31db7def17036247354d5ae62ef291834ec8dbe5cffed148fe0008e6c699e90fa30ff6867224cf7106fb65549ff70cd0074f6cd1370b8c00e4b27a4a22f59da4f594dd87a520e1e5b6b0288bad5c2f56362ec5d491dd36231a063311ce630b0d2adba2741f87e6253437c3d20c90ac0a1c019c6d9c4a5eef40d2af3fbc672ce13040abebc1c8a1088544a1e83f2aad00a6732cafd4e53d7081f8b6adaf709708e72e93653f30714a36ee144e6980b255ad1c89 (by decide +kernel))
          (checked 36327 391 0xcf5ec474c6e30370b4c030cc9634171eb6bbcfc535c05cb6ee550ab139fe5ca55ebbe3d669931ef87ec2d4804c106aa8ca3519dd705ed34401db2a8422368b7832130d5db394500a940724acaa79a6037775843b0303e8c541046c0ddf3f4feb4645f7a8533641d35273fce1fbef47624c5a33604bf40c376aecc542770d12c9448bd3f2d439d2f70ab649f69e8dec562e88afa1a08d4e97230bd04efbb01b418fe41c7fe2d6571c8a21fd90038a35e0c55bf5e199eb25fba28b348efb39e75d00d330421d6a0510ad897ada665731625d803860a0104a15da3e8018025b3300de41e9f2af0098ec996b3e87ec8ecad68d239ada710400535c6d6c998782b87e2d4158045949a9900ff40f081a784466436caf14ac2c8c3bb03af28cd4c9dd397dbcb9b111294282683f6c75635bdeb119e81718eedf8c45f54ace5e5fc7944aceb7321a18cb7ca8f2d6356804efc6856ba014b5ff8a2a494d6c3197cae5a262715610c2 (by decide +kernel)))
         (merge
          (checked 36718 391 0x1540aed243b9e38398bf7b83a161fda271872bfae067387ff9dffbe4880b2894d75ac7805c40d48416e869086c6f9874d66875597c2b8eaa8110148e563da893fc4593014d383fb201234be1bee830b0f71d0df34a0807c435e9cb20b6609cc575779b0da51f3652e0e23f65cfffcc23196ee356df0ff8e9187c3d8afd99bf9ad384b3b24fd233be6aaf02507802bfc80e27f47ddd6bcf34091478e24efbf86266c397b85422921775c33310f0dac66cb39d3f3b28bb7328c450b04e8fe7ec124152bb67ec14b8d2d1a9900a864e0e5221eb55ba91ee4516d1478d6c539f74af7a6854d4bd940fa0048941c5c565fe365f11ebd5ee736894af512a2374468f1b9aea02cebf362ef850d29796ca5ec8101c6901418645d2d1f7cc41eba1ac3ad4f19fbdbabee633b0eb9c15be8ff1f6f3173acc25210192131b41c7bcb6327652cdc7dca67853a6211287b1299a5519cb9bd44aaf0 (by decide +kernel))
          (checked 37109 391 0x31ba059f8787086c9c765d8bba5a415b11c7ba73343d77343be0e26e03dfff28653ff56c3436ff58d9169d4d218f0ef3054167e1a3d295c3f94b45f95e80460619041596821d79bce48b217544a44347008c9d86cc9cbe74daebed6b5ab7cab5ecf990edb97fd8fd71ce9eed1aef103eff16510183fce5b5f0f8866fc7912b28f5b679e7bb3cced8d13ec5ae909c23ebdc66f217f1eaea967dabd8240b6ab3dd530b12320e897ca50b9770d482f81888bce9b1c3130fd9b56be3c983178a53586e534520ebfb07238df99e4383a82ee827193ca8c5462e94cc7647a8164a51b47713024948d71934e224e67a461f35510e36176e1aa58414918ae35816afa9cb38683a51ffe1024ed2cc435736171402f8b4ef5b87a9de258f32e98afba46c251ebbe82d874f39133dbfa4fd8942c1421543344f270b8b5c67960f4520d7ce088d1e9c70faab592e4313554b60a4dbfeae3c2f2c000d3f34900e90358926f4948fcf8f35b790083 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 37500 390 0x17cae738321de2cd21da187b021f069595adb40c63d3428e59ea51420427244d288c35d174d03b6cc74226fcc221fcb9daa21c7f860db495b3cc141745cee2e276df65d447f22669567b6078431aa3ea3be9e6915585a44cecc21782527e7ada54019aa3446e2094ae74f85b332d8421526bde9fa24fd8b209ec15a2b2b420a02936effaaa43a7b14bc0398d84c54247b005d084d30cfd4241e8ddc186d07a98727ae1188ba4ed681fd31bfb9ad070f5c3f5d0bea43b5282292a7b9fe54452c218af21fe6d7286c21be271010c87cf82b2917d9f2951f1e3b5b5c9488cf616198ce327dc04194c88d6cece5eaa5d824cbb477238fb638b40c59eb1a846c7003090258b8c986283b40bf057106b635c3241b5a0d19688851fc3c5405b4a4b251ec5e232ec09c27f49f26781084e9d3a82dc39b46334b21f7653fd50a88ff88d923602afe645937f81b4a21fcd480eabd89141 (by decide +kernel))
          (checked 37890 391 0xdaf934f4b966f2660844d4907dfca8fa947ab4a8b0d88ebbece25e00787f48e8f73743d50b05c47f57521754e249a2c60e2fe73479939303be1e7e76f5766b3d0a4e2e31a5c364cd2e732b89b93d417720cfa5e0e33af144c24a05379caa94d3ee1478f7d99999869ddd69031dcae679bdb6e5b851038197259c867a4f931b27e081c0fe52213edb2e202139b6c13f2d95a9526f5f82ecf2f0a812b59559125000f99466d80b38997aab8db12de0c83b03cff8ec13ef59714d1144e2d09daaffb9a3b4c1c4dad11078dc9c775bb5a375350d85e784073f9f7dd09241d74a54daa883dc54bb31f33c2168fc7f80a24763b952b5c8790113a147f76541b01e53f5180c3d294f8e3c702c1e0f4c64750a9fa0b6c6ad2f3f64cae42fc2107d0345f27a31ae476d6f939aaaf77063c400024111db25cce3983eeba03df41b04999f1133015e538fbcb0d20d65380ad86e94d141287099f18b1a15399732b5713964e45c76c178701b7aee8861b2da5d4 (by decide +kernel)))
         (merge
          (checked 38281 390 0xd85003ab709e323d047bcfc94713ff7ffc5ab2ce0c12f7cdaeec3a1acfe47c196f20834af55d3e145977cee5b0c03dec70a3a1a621e67a7d4baf41ea66986112cb95dfa3d7d641943b1f6f74ee108b89240ae7404f34339f1f8adac2e6438cc5a238853b587c20ecc2ee9072e45d4e6b75fac2bd49e546a33c844cf4b1dd7217ee9d9204361aee2341e18f3167b8c142ac3944916675714809b329f48c6280d33be337c82e099f8c8d5a670d5d2cb62b0d9476db0b813fa7c9225b7d74053e6dfa32559de1ce09471eda401c832a39c91dd03eda0f9d3838f77f01d8f2a46e4ab39c141ffca9d5360c6f9bcca9621706b07a4931530b2dd4b83b618b0b15c2c96b31596e84463475a5d82473ea0804dc0dd4f4fd59a76237ce52187d89f3ca15ff721dfad01beb12a91a17ff02290dbaa81e70990b5a61f98f5d18a66e9bf3faf1a9d26f26af32bc8b83ead868c7146ed48fac61933b501a89738ecbd81d4abee76b0a6af421b14d5075a4438f18d678bc9bc174 (by decide +kernel))
          (checked 38671 391 0x6dee0453fcab8dc36643b5cb22d890b759c6eb8d162a070b302aa511e92e141270157adbec1fce5d2ec853913a6c1c5976874bf7367390e5b41c8b271bb4ffb73259bc9fb9070bde441930be8cf44181d98d6263b5047e15d24deb20c5d4c2557cc21df27cc118f9cf679f983241478f019a9dd2ee435a3603602fe668a7cd93d6b2d73803268608aefba97cc50663721efb0fefde55ee6464fbe5bd51910916473f973d543944f3ab97168acfbbc34d763e0beac366b3650ba038ea2af00cafb1df1c331d1d020e87453f8751e65d96f8b007bbf7e6f11ae5256372eac70e90d1e6cbafc8fbf982d260fc9436f251e7e9e106158f6fa4ada90dfa2146224359b4081eb0168d7981b1fdd9ef481b319d4c4bfb34365cf65e68153a4a843b9694fae040de8ff98c2476ce9815b8eae5d80650e82458b9eb9d0fdfe1cd913f908d92f3cc37c3acfee9e44c0 (by decide +kernel))))
        (merge
         (merge
          (checked 39062 390 0x5d24a5a6675c79a7ec9351cfa4f226c3732b38adc6660bf9e46ae7c3f40f9b29f32d36b92d0c87c4ee0498886d8518533d35da3158deb535da48c1b2f42b4642403b2e387f297a4beb8cac7918b345a0492d16ac68a54f9256e50c65f41ca44177041fd5115205f47e2ebbcc767f8316fda3939deb0e137d25320c0a35316ac69e6ec6df7b166ba42e9d9a9cfd71fad8c25a4ed5e9701e3d85505ad9b01d73963a644fba961bf3fdc7d1f3c5789c44ecbe233bb5bfec07f9024faeb8ee196319eda7d2522402eee6e6efd4822af3e0b1771ae6beeb19ad532616b9d8fc71e9170cfb13b7c00589b90cfbf74279e48d36710e291e0f29400a4d9cda2639bb21eccca7a9f5f2f2d5439148cf3cad8df41a8c8462462a16405a9b1dd9f5dd686e7a125627c0614feae35d671c99ca22aeed03a3a46c891ba075eddcc087c21c77da7de777016fd7f4e7f0227055fc19f96cd69e586ea5d37e8dfd635bc209a5cffbb18 (by decide +kernel))
          (checked 39452 391 0x24b9a51ae20a5809683a7db2ae6cb2f4e87e9017b3a4078454400c57506383ffe958ddae5b81b7092e35382bd458f0119463edb8c5dd2cdf6e042bd2917582ca46ae01122af20e93b91a9eb0a4eb1324ad3c3cbd0f2a0cd6cae4986a51d7ed1a20fdda6296c6e82d8c46a47b00cf649307bd338b74e8fc1f7bbd13170b862009e6e264ead42e9092f9e7d8410ccb2c0d743256c653d3a0cd64190749857dfb75c50e996a32e8953023155a961bd499a0a9226240ffd23e5ce1d1ba9a381af3edb7a15a3c89fd9d5b63bf60e962a38f6b1c3cd6b4f0160c181493c73626c1015f82e5a089f8387663ac5b1c1663fc5f8423607e3c69d522da589a6e003b9ddd583b4893f0e28af53c4559437cd43875cd96fbd2d27e61d372b853794b0b963a075d77b33cc98403506e658acd11b74b62b6113dba06b0e3a7bb8a1af9a1a071eb95b4854af3b28c6ad2b2dd1ea22b7f6a4e3da5cecce04b43a5853f419e0c5127d5eb76f55301ecd (by decide +kernel)))
         (merge
          (checked 39843 391 0x2897a54c40c619559782d3cb650287de97d2e8fa4b3eb185e9e9544161c0790940682d75bbe159ed49f484070f250d35a92fd9bc9ec680fbfda755b18d74e1ef1532458b601ec7c0081e2f8058fa8d1f78e4860d8cb2fd2970405292e44e7ff2c663e912a48f700e433258a919e3a66f7d01c0ddd41d839a8045928fb257b63ede93b3bf496045a6d839536d6ad1216986e0bc734c266b1d61386aff8a5cea9d3478f6521bcd741573ac52e516e25f7b73eb787f7dcc9724fd695426cf09543dea3e1c07e71d6e24ad8c9fde6e3fbeb862d5e1f9b8f8eccf374df2cfdab2bfd89462475f1c5b55450fe81c77e898dfd04f4d3e0edd28dfdae9b2be9e2f0ce2f63aec3ad3e8026d1d3a7aa0660c65e22408031f3d2baa3b3b1858420c5f2d013498555ca97b9edc2a0e3e62beab96e5ee2df14308b804be0a86a6175f348051b89f24da5b1d2e03ad0f4de86991e16a1cad386f49ae29478f38554f42168d6a1a4cf4730 (by decide +kernel))
          (checked 40234 391 0x12d488c70f48504946e72a27d6ad886c5d67b8e8fe6601acb9ddc4d4a75d6746897afcc06d506d9728796cdc25f5be0fbb8d5b289150e8ffddcf083b1262d6e04d850eb820f8138920cc050648f7fe8d049a52bfe3f8b03ad9502572bd04005db46684522885dc15e13814599cfd77fe5e46ed55346d5d3d9bf3079579b1c8206cfe35b31cdb84788d8005b06c9de0af99b56f28b47b48e40127360df5cfe8e704fd897c90059e8b7013074d7b5de8ceac87b36abbf586e317f5d8121d0c7ab999b00317c8efbd8f54e3ff99ec5913d648f077ebfef53a75e2adf8b64fa0f534ffe60c5baa0d2145f246ff33e1aabbbb56602639ab6657fa4416c77074a32aaf6d5ff6358ef4a73adcb2474a53aadd0cb959a904ef54be43e835e322a5a5519ed687120df09b04b36ab1eeeaeb4fcd6563a4b79a62326aed4c8e85c28b12becf4540f5fe33ef22fb63221159c5ca2fcbebb87af65a8d074dfd567228bf2f054d87717adc68c0a47c1 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 40625 390 0x1a7f7c5cc4611e45b60b3a2a9c05393436d43db2782d60d29d553f530b18eff82546eb6abced09ec0e0770aa2fcfa43cdfa69a6a611989bd036b3eccb6e8d6f7ff133b717b4f59f2d23ec75859a71c8a9ed67e505d0824007f86d831087a9bb038ced41d37669008b6dc68e1533d1a7893864f8896bbee7a5562bf1a286aae1a64acb59643da75fc3ed08e5b7b1c27e91e90b41bc7095f86ee8a53c019b977ff025188a7a0f1ee42895ac6fa5caeae8800ebe2ec1759d620d120864bc13b136d746ff2f9e7eb47c65613ec0a07a3ce39f6ceed84f464c508f86e16c6014b87e53705d33dbedebce2293fd7496b13e9f2999da35693aa83a9aed01bf98ebf4f51ebb32b7050511e0d02f8667d0903fdc674f0b748811f5dad7e1ca1ef8c1581c2878c8067cbb8e23f3e7d973ba89e38e77c0692f59cfcd90fec40688f7ff575d91dc995fe0a1a01d7b2055ababcbfea7ee528c2b31d9754910c5ff3b459c3fcdb4a92 (by decide +kernel))
          (checked 41015 391 0x897442762f2ff2759ac02dded61e81ba9d3da3b3e72c991308b74e829f9045bee3e4c6dbe7199d2cc46b776ed87559b44c70b6600b78367ad294cc465ac057cdba3d41b3a8224f175b658c70d86cbacb40e4c82ac5503f19e3fe2e93bed407cbf42a48c6a01029caf5a7ee4abad1112717c4f6b2a67e75d4f3377cbfa77cdf80386cb99675ebf44590d6514c471a37488dfdc9333c155e907071642aac82e297e3592b410d6418374a8ef086937dbe150c77e13f5bb073366537fd68bada8c741cd90c3b46f6b83e58362baec05f84288f9dd1cc94f9288b571e651cb020f29f3e6313f61bb463a1a386c2281ed9e8b4785e70cf34894d690f5e5b57cbac55635af3320075409d85c0ca715dcfab4c0a53a8635a70a0354bb8762e8d47c28ff07f478a8f95e5e308c85240f69cf906e61f40309f5851874674c9004b5452ec3f1d0e12e6f54bcf17de434f007931b253501b96b59e411f7f77a0b (by decide +kernel)))
         (merge
          (checked 41406 390 0x9322c2e4311cb99a9b83440a4d412228a1bea3ea7c1c6721bc4df7765b6faf5a803140c7e4d04cd37eee9cf80055c3adce02b8869b0e3f1389a31400cb60a0223c55ccd36fb8386d4dab3e999cf951b4d9f9eb18d4c19c0b99de02cbe3706d5bf774ebd3a40f33d9566a22b679ba131a2dfbcb944784cbc8b2255bba7818de434002a1ca1fee2f60724d4ca0d8a7b137792cc8f921afd80a6b17bc11d5bdd731f805e5fc1f4b36f04808bca6036795b772bceef8fc1e7222bb179bd6bc9722098346d5f3e332bdc990b873283347af11484882d4521acf0c25cdd6ca2611d1e4ce511c13b6cd4ca8e651d3fd545a8f5d1a4acc8b258ad2b87b968ea13558672daa56c2361c2ba0aff5c9b733cd114d6a828b4c9ca409fdf19efe7645920e58fc8c061cc6a9cfbb33b617f9522d19c2625ec3539b37f30124c37a19b7cf11c1f8ef3e128c70cb6efeb301436a7d2d24887e2b02bafe9930bf30a062358f (by decide +kernel))
          (checked 41796 391 0xdb0fd21225ad121f48c8fcf50da9a03801157ecde82d14994009616932ab8b649ed1b4eb69b4d298731d157482a9e7c78bfb7310cc66bab2efbb8750920e6f45b49cf13a908ee7c0dce1bed5ae7f1d3b6a0fd417f39b44dbc8004e8b71677b3d20e24bd99184ba8ae5816d288693ce07bb1bbbb8f93ac225d2608ebe15b917b9c633926a0da55b6e23f622acb1c09e022338baee6ef2836fd67c284b753fa9a3f17c91ef95b159b2fe0e45f2e27fe1ee2fd89e9e2c4ee6dad5ad6eb0db124c3d65e530689540b84150153b1745b255cda97f21e6defc7d0166bb51f78eee2d28abb343f22e9e5ed6ec1dd36ed94feb40f2154de8c1cbfe06f841465e8de3ad4bf18ca6446214b7831af1d1a642bb93ceacc808a6ee2b354aceba599ea152a6572772b0fdde47a42b337d00afa2ecc5fb8d9d123327969a724146856242e254256a72903dc31f2389b556bdf77f7072fb718faad232135e6cd9943f72409294 (by decide +kernel))))
        (merge
         (merge
          (checked 42187 390 0x774b2140be7e2fcd81cefbe3202dc741e1c889e6ce3a0a3e2eb0bb5102e2be93c5ab472366e00415b89cc50c7b4a0f88fc1fc1a71e6a8f67e0728399dc81bc96c8dbaf295dbf7e9a4ca0b01ce24da6bd051f0bf6114a7c2ae44941c10141fad185b2b44c37273a476883bf9c981322564bf0b9ea6085addcb40a2befc23caa27119e02eaa7c8cf8886e05c14d16bc4d4be00b143788c5da4918c3007769651e26fb4d408e031103583f4baa9e9896a5489ede2738daa47b3d658a2f662dc11945e09e8456c1e7a7da0fd277d633c0c3055577626a7643a96d4c5956dedd31b9880ed7b73a2bc09b82173aebf8f74e124089dcdbaaf14cc17d86b77b08b598b918b6fd184189ecde2da082ac6cb977d2e34b480d60bcd25c22764c0b364e8ef7746f31e4f66c731fb77d0cdc0d0f0e9346ad5d6f03ab688a4bf2433c89eaa7a775c4721aeea796dcd1009897746b3a790fde4338ffc350e67d3ca6d1e87cc1710c5cc4065f8 (by decide +kernel))
          (checked 42577 391 0x4a8798da396d00bc6e6601db059b817c7c9bf558edb5aca7e6aae454753da1d95933bb605999bb0a2578a1f5e591f0351637a3af195045da4b7d920dd86020764686d6e84379d2293d3bd2748beb495439490202e342f91e68688ede06337e3a05cd3acc18252556ce3d3652b0c322daafb00cd4005a542449f2b44b372695896d0e52440c6f2b6b41f9813b0abc5676ef935cd764653ab624c7a94356860224031057260940a977a1cb0d5e5f3f337c510eb680be299cdaba4b9c08cc5576fef5385fa0101cd2d0b8d9449087c14e7c8fe0d27f36c257bc1b723b8bfd9643819f2ebec1540fa47618fa34ec025bc2ffa236159b0aab81ebd5f136e2b4d89ed3550fa2893bd22459d739c139881a86b4bdd0fa6358bda4572426bda482dfe8cba12a5f395d452663fabc25e847418574adf27f60ab186a50348f524c3b92b55b24a6379ea5665b82dc7915d75e6f826d770189701bb80f842712c6f057358fe3cf3bee8170 (by decide +kernel)))
         (merge
          (checked 42968 391 0x652328b63300b7d1dcef1310a019bed7499e245eb096c9ace7636a4eb461f721767188118043043e69b3352d18c37204b9f4ccadc41fed1159677201082041354ef16539d34bf8dfbc94680e2cbd7300435ecd80dc9e976ace570d570268906d2455d4260bad0ed78315f9448dc9b127b602390c4c3fed6b83ded704b2649dbcff28f1a2a7ce5a95cdddeab55e120e04a360348b0808da641179d2b412267e54b9d6afd84716314b087c82b841e79c6df07108b20446015e3e4cfd418934a15ef7115357bb6f2398bcf0be637d5e68f0ceb26e6e1ce5cf87d0c83d2123b1172646f6a9df46a6b363a8ca140f815eb2114af6262fa50cdb85d018a58ef0719a95af2dc9bdf4b8788bb77664c61ec0bf8d2dea47b03930b99a0aedcea8d50cd6dcc3ef88c4b6a99cd5fa296d78881d61bea47ac28565dee342df4df0d1535f1618808692b9190df7d256cd1c2a9ad0869404319d064c9b5e3cde19f367807b9bda5a1a3fc596 (by decide +kernel))
          (checked 43359 391 0x424d2300b5fd158909894f01a1b891471f96649dbe1bfe47db95f4b9495da8d38d7137f51d9b5e6ee303c1271decf6463f9324553b961c724d658b5625069b8cfa24efecc996a340f1b42f2c6eaadd77f184a133f92af1d4c62f95d4992b18784187fdfdd613deceeb8640a207ce986eeb336a6b3ab178aecf8b98f1d7d1ff3ca40113b6c9fb339b54d117bbd8639d13d357a92783f4290f735d35b46e67848dae2d11b8024925e05f598c9bf8520d5fcd9aefe7c0361aa8682d38fa2c9b763d80032a6fa2ebf433b5c443d761c51f7a3c59dcd4bf225b8154401093302b46c2c3e9d1eb8542b338187f4f5792156527e6cba46bec4313737434b60c4bd9ed6d00f63978264d85b68397b56019bb68ffc8510cb8f83150699b91ebe6d441d7f894d35cb8fc8851f0abd1bd4cd611fe23de29469fc74314df9f072ff5552f22521f639eaccc4e6dad5ac28df4e96343726ed4604f87b306aaba03a4e80ffd152135da3126c70f4 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 43750 390 0xbc4dadde948aa6d2f6b0663ba552694b9557ee4bd0ff0b82e94f761ee7b345d256eb286b1afa00c28839e917fe9178d628deb2fbcced5af378dc5a27cb01044c3a36f1c458107f33f41861860920cf04a9fc096d94d331d36ff7154ec4c98fc92961ddb463749f07c1c849a5db391b10b676a80d2ac8dd6be811ac6a65c03689df28318fd8bebb93c22e27d43fae97dca95e2bb8f256620f81562a562f8ccd658a734fd50f8f34765b586ad676721c55722fef4dfcb6050b65308ed518aa51dd54aea03965f901067c2d60ee572a0097c12fea708f9fa9b0416f12ca58bd59b5660b502a73418b96f72f4be7d00b6861e1e6d1e2bd7d7af344695857e5a75ea96f8e7401cd806ea52af41b18a58a44a722f34e07d1fa663be6da57d5d90201bc0ff089545dc42f14cd094e12f46dea70aa347ed0bf00945f5a1e3bb82adc1cac1d4ad37b3db4bb5924ca2e2ad3467b257c91173fd67ebf8e8bc8c0ffff9513edaa19653372500 (by decide +kernel))
          (checked 44140 391 0x26a617b92f00f37dff290dae05c4508aabe79c0923007c4e8ad8a4bca22b44f3e72d251ecb6bef474fcccebc025742de661f1b4d83ea407bfc33fde1747f08b675c852b3f01f636173a938df99ab61b0f634ce805bcd17a525591ffa6d76c01dc1c36ae567b6659301f6bcd3ba15a4154882d9bfc5b1f0a736f87fe458fca01a99350b3869aa4592cb72186c36e0a617324aee8eea62db97dd0c0b4f5d37dc5b5bb18a33e2dc92c41b6599c9da863db4a19cebb34ff88c12319ec35a7bc740d474f092f424a32973aac9bffe8cac0f9863dca614df4a6c305c1b910b201384a0479a94647f990ae0d5ee418f17029598d364f25cc9765766468ebfd15661a0d3f09839b9a04d647923911c7fdcd9929932bdf30b701208ff651782e5892b9b85faae51d55857b49ab24c3f69be5952a2e147a8a70d80afbe5dd3c514010d1e1c7d6c9b5392eac719cb72884f722e2a7dd9d9bdaf891204e857433ba3335ffb9c218c52dfd0 (by decide +kernel)))
         (merge
          (checked 44531 390 0x9d01a39d4cb57e655cf963dc05181ff83f2a2708655981a7351364adfe517dec12b1a0363dd9b674e40393cd71f448e563c352d9327dcc27709e27294f214974ddc6adca7b1cad2499ad8f1a5453e0c15580961055ca907e88c1e0aad6961cfbfea3dddbe66a524ef60bbfab032b13b30c03f3a081e6f3497e219c54b00313485f4095ad6b93cc67eead1b26b3081431e5d65c5fc641c38041e2d7a1aba3d6c2d18e0ee1a1609aff34a25722d7b535e6dd2d63c166be5ca383fefe25ca7eada1805a6fef4f129032b6a6ee1fbb20fae64443b463bdec7a8c73d6a7e7d19c45e37c1a3872d03683e24a90072192e342b4e2fcea0cf7890fc708a222e6f519b27f538fafcf0657826dea9b49528a391a5fe03fe18cccb817b55a28b8aa58ddf1fa0757db8c28131216b0ce893134b11d19a2b7385e89feb277353acfa13e219ce68ae6eb8e40df033fad1e27b0 (by decide +kernel))
          (checked 44921 391 0x2148c9b618a752fefd2f71e34e174d265a7c75af0d729ecdb6bfd879aea84161341d2a9b857bd4166748aca3c8a713b3bef16083739406f1f137f092657181aa96f95346d7f205480b02e82db242a2d2787f5ba89560e12229928dadacff408030b9d6d56fd56aaee7556fe03d8407b62542e903032e4f27661e266cedae407494fe371da42e4538cde96800e533005ae8c7acbc798b1c03e991e0fc8bbc8d2788a71fc0ef2f86704b5409da242ead56d855b624fbde16b13cacd9a8c5855696f9768eacec78a34a23147439f206ac7c704f1646005c7b0f7162fbd34297c79c7cd2ecbe6a8c0efd5598fdf76b4754c613125223ee9556c68c5da05e2a6c8380521e6935b1c54b99262d46e45d98c5a32de1f1f3ffbd303d9745eb4fbf700dd6985de23a66b1878c67ce8828393203f8dbc4b42a4e9876a046ff745db707f0d8be8a16415511754b52112ce36e09e9f903a553c3b219b9c86926f607bad468b46ba5a209bf29e01154349c3 (by decide +kernel))))
        (merge
         (merge
          (checked 45312 390 0x176636da0adeb470f6a9971c6b13438bacf20be69486edb15a69c62efa3e94d14e1579edfa6330ec771c8f37eebc28e023c6cf9dc88999cc7ba053414e883885d1b31b807a803dfb6d107a37ffabe17012d07017ea9cdc2a466b2d7d1e0153771cff534e811bc71fb89e9d0e8a07d506af19b61db6a9d043f832b740669fbd968b152700161f125176f37f8edd11888df41744a5a54414af800ed10471c71a56d5b7330257205dc9c6ffa749ea0493f80471994e52a393bec1ea0c1bc9d650b6443ba692936e61e4a2ffc30351ab3fbe9d5fa38e27fb8e6a876688991d1156f12a2c7bc5c56eaa95e882dbc5499f6608a761442768e3d1082d2523f0b7e13cfec27f3d51e9d4cabc3558b3cc732a986173609c0bbd40e1e65d0c50d74debe7f516f28c15c8c74acb84fcd88a9d3f8706a8f325ea86d3ff1026df68d1e02c255d0d4cf9d0cb016a618eed15f019b80b383557479e699e2d999fbf320cbc7ba305371c (by decide +kernel))
          (checked 45702 391 0x4be5074aecc2a3413cf5c08b51998d123a80b47abb4dbbdb047fcadeb21306baa550c0b68438f55388de34ff897d438cdbfde4a23fd47f1fc740ab344a424d0680af211895947a4a6ecefc26c776e22f7d9df42b78cd02833621fcc27ef3c1ac505534c5ad2d89e3523ac15e5226106719224dbec246be99c03b003b03f8b49590d1f6f0b65702d7fe78d67d8398b6d3a9b9901c40ade999168a111579e700f79df3a9ee20299ef4dab1dcbb25bf320958852e71d8226853bc71d85bd0dc065a2bab2b5cde5f617a9a80b46590f1a0941a44bf6b35facbaf00cfc13fa8179cd841e6882ce331d2458eb036894a76348a26288ca1765298f0bcc58b70e611220a6159190ed8bb8137c4b0b39c9c42bd39a1e9d1b7e5ab829b9f47aa13c47de80f5491bb76e5de55cd0810b9ef3c507437f6c6d520e452cd142dfa8f8bf5dbfff8f759a7a67bc54d6307574698144d6 (by decide +kernel)))
         (merge
          (checked 46093 391 0x1b0f7e9b753d3bc79dab9609de4bb10be32b053d105a7265bbe014a5afeba6c1fa5e1f9abf76ab8dca4b6912c82878fb570c42da377ad8eec522e18771142920206eaf254a9fa6b48e153a7b1a3e908abf9a215e8268655dc464e1ede2af7c347b7399aaa112af085704737c8d9f7fd9aedcddfb68958a368506a23962535637c8d6a0ec9882b8a79606110d6b600e195109eb4ff2eddaa5ce247afaa77296dfc24ca98dff8e20cf51190e278a92a7bb0bf059a2fb85b8a6a3abf80ebb7c3559cff7b8d71747afa127f57bb322c79996063002ba6ff6d957451e6e750af53bf1eb8649033a280a309c616216d1efe9d130088d1fd8b0a0b975b46fd0f5c7bb941d2cd72e01c355d0a7eb9730d77fede1d51ecd424346995e878ae05caa0d9079eeae140be9fff5a6945752f0a37d08f4024e65837fb16e8966e46da025ebda6137f20feddade2330a4fef9ad769b21fb45b0350ecc9fa974bf7a1f5c5c490faa72259622adf29a51c40320f (by decide +kernel))
          (checked 46484 391 0x8a81018f18b04c432bf8d613cf63c4eaa857c881be8f54e2f916c74c8ca06d614aaae77f3c2cb664fe59087cc7b891b14c0ebfeb25d7931a34edce6be475084063ac35e577ad23bed4804e7b2451eeb35a1a972ce9d3e9679ddf2b9744b67c87b74443f9377cf75034bf39e00d466d197de183149fdb88dba8dfea2bccea8d18a9b965e384265b2a822c78576185623a7b56c90f47d628ee9c13c1c22f3d09f6b0de7cdb819df0ecbc57ad195b25405b2c7dc810a47412167c806ee6a3e47b4426eda2deddc567608334c20eddc884585eb8b57cc4377eb382f9719b55d8dc585b29c4c8a88fb07b0576d586d863c7929bc32c59e04de481435fc820cbbe6b14505723af4be23da6e5508d97d4005b46d457b2bace4e2eaec697098fc419e4b142d5c6f26df621f7c4eecc9db4caadfd42aaad72f8059bc1613820f9e034469994a4d4a21a78ff72fe2eb42573a37e68107ca5edb2d53a46679b63f03f2ed4413981a3a192e55a71bd8188fbfae30 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 46875 390 0x390b6dbb861cb56a789fa5f965082360afd60b73f3fe9a10557515c4765c7ac87f6d120b35ec3862515af0f34a29e1863c73411a6c664fdaa94ac13f0d156543f5108f9fc724ea7fb6739ac9d631818f2733ed95f21e53d85b9d20d94c91563e05a63bb3b674e602ab52c8721b0f7532e3ccba62327b8b5a596141cb23fb906f5abcc0c0406b8b30768ce74db06c079d4d42909b216082f7e2fc55a686192974fff996cd56278711f17871030c9d9c797a3cbcb36d4e392d5aed578dd864e21053fc5054e19a811e93683ab1c1fdba1becb0fe6522fffe03d267097900d44629fb672aa70c13949e3d19d33f730684e4122e05df098870119b4def519040fc7d02b88b05627b8f1c5999777cf886b5ad0499037329f6361ea1b7c99fc28447fe7e355c8b2745de856cf8b5d935ac5ace2a156d6c9ec2a12c5c93c4771252963cecd4ef575c3fd59d4fbe0ff610342844385a751477a1fe9094289af52bff6276ced3d7dce1491f0 (by decide +kernel))
          (checked 47265 391 0x6612f32ad5ab43c204dbe2aadba2a4c81847361e62fb2958e890ceaa449138dfbce6423830ff0995e3a85cbb764123f8dd17a1860c79ef89b2661d35935f77dedeeb33e500cddcda126b9eb21bc588d4df5d32b3efa879287c15f040cf12f8e323157d9720b868d16d5b50c9df132ac179c799d6b84141be4572f878a7df192540db45990612db77756fc9646bdce9a7944482e92b9136bb2d042ef638780e34ae7804ea6e413c78f5fcb345d838be8b98d6f991805e8a724e605d217842b7b5e7bff5442872bce4551e754a1656e0b3a61558817df3ecb32abc008d7b67ad89c9fa157e44cec57407ec09026bc3256f5cf1c7344d3111fa5458b41766f23388e19a4443c06de55e2b7f6dbcc43d3111ad5a630f46ad0708bb4f18dc615e83f1a8c991de4f43b23d70b84105a4c1d1287ad5503ae3308651f0468bbf8aba285a658ee34e39ee4f4ca96aae60f7b81884fa8726e366ca8e020f13992f066ecf5b88 (by decide +kernel)))
         (merge
          (checked 47656 390 0x8beb307b57e8ea65bceac26daf180269a91a57ab28e9ecbf28666991ef022202ce90b475c223c8bd7b72f9326def6091dee488a932994b3de2b8cad90166dd72efe23280360e8ad84f09ef22207f0d1b8fc197dc926d6d335d0655074e971684f6fa6a617f2799efedb0a6ba4a7b98c6c53f6b424cf7314e04208f20296d545a5bdf08967760b0d6e48061da76c339e116ffe3057bbadcc543c62e51cf108565c5962509bfa31f7c5d72a52bcb87fa54884390a80f4c5d5eae3ebc74be2a70ae3500f45e1ff7f30c43bab2fb70c7a758128c5be2589373b85575eb5b54defcf3a9fe542d542ac9e8c7cce6b23782b184b250eb92bd3b55f38b8c16903fdd8cb65b2787154da16a8cf1b4b42f9e81d1b058d0fd61d260960a38839228b740818ea1ac6e9c303cd1471e0c3f8f616c5e8c8d02d4fac83e99e493bda91535521e48227ee98dada17d3285abf875528f6baf9fd3788eb75dd27a578dfab5d8697f4c76047d503844cd1951a824588ca92 (by decide +kernel))
          (checked 48046 391 0x6affe0302df0136e23807f4ce2697e5dbf344832ff034c1e865a30979028994430cacd2c1baff29ac033af35fbdb327d85275f02bc909a9426af44face4795d25299626c4153f61acc5f26e3b3de8ec409822cbae14fc988b53f2f63fe502c009573e6a6fdd3af91fe761f577efa7afd80a7b2d90d1371f320a957bbec23ddb79045401177f96f978fcf85c5875833f5b57357b7799ddae2394798c9adf0b62e9fd7d292a7e3c0ca62f5bcc05b96f4e69328f1a9effff41d280b757468eae413c84e96a25c6f9680d1cd87a0f31495bccc50c79434458068d2bde3dc4c9965f1f70ec7a4c6662a306cdd8d1b2fad4a63f7b2e7a1faeaee2cd94d5f8bf2ffcde00bb6331231ecf0d55f37870a302245e1984f43ba722165d23872eb8d676262328250ab832c98a3278667a6de6a7ff0d013cfe1ac146a8472daa4da1eac4f5762f51894040d17c4d0ce61c9153a6b664b8d92e85b3588ff5605742c4d965a9cb5261cb2db0b (by decide +kernel))))
        (merge
         (merge
          (checked 48437 390 0x856635310be923066fe0c18b50d37abddaa75d75e0aee943973f9a5c287631b9acf89627683b60c5d79467e2f4a33851e4c54e481a27b09653f6074401c0da8eb09398469a3f603b82cb41d7e832d629abc7612c6d9dbfc63cc13d8875b02fccf6cca773c400da0fed4e7087cda2bc1dc62245e639de01e03ee748583cd5e93bf53687affb8dc7fce55496d0806d0252e2df152462fc99418444d1b1b5085db47d823866585832780adef8c5b25a97bdf655b01b7dab54834c5d37c05b86cb01444e079f3250a20e45b34a052a35e3784157a8f104066bda43f5055b898ca6cfdfd232aea2ac1de200229b23176dbdc0b6c55af48beae6e8bc53105e3cc58b6e1726aa8e96b0b26fa8b624ba42ea5a8f437cadc5aa998f55aae083001f3782f392add3e67c32a1a0336a85f24722469b8987065ed9fffca8b807fc4dd391683208b50e78968fcac4582c5604faf74a7fc31e0e684309f86134c50781dd223bbd248c824141e9c3dd156714d0 (by decide +kernel))
          (checked 48827 391 0xc9d4235ce7276a91f7ee09e9e48c469fed48bfbd511add85caba50d5b841723af1f8a54372289470e47587f0ca61df66394909b5eec9777766a01894d00bc706d9deca6c05c8579c2b2580896ab62fd1a2d02bd33707f237ab391b08757299f9e4600d83601f866130b87606eeb4d1eaf2f921d4c79f478a7b7409dd9104bcb76ccc3f907198558c9324b2608614ecef689155efcc2409b07adc69aae51e7c06a31bf3058e49c6ddb6d555917352925990b92492c850747ef6caa2e457abc0ddf1cf487ecab1e3e5b439bfcb2a8d7f294d452657f5ec8c9bc556649e298279ade3d72e6e770dabe62b901a2411fc29232caec98fcd1995e719a0bbe70089af0d909cb8f86ca39a754f40f18b7ed773db3e6ff18f858d5cbb796f8518d7729ae7abf4deeaa2a6fdddaed812f0e628cb0221b0ff32ec99e1986e1ac1f5df4445b98472cfcfbe585652647d6138203990e5581f2dc811f25c8880df7c0c (by decide +kernel)))
         (merge
          (checked 49218 391 0x5522a1b85bafa022065bc33d161941291ad276cf3666919a29b41cf10da77e83aacbd0b4a8dd0b931f91497cb1e304f60a4458b332a8a8ddb9568eaee123b7a42389c90e974b4d376575c5496cdb6a4fde28bd9ce3e42a4df42b1f53f0143c2d71d6d113987fddac2aaafc24127b8b52eefe581993f1b6a85d6b3ca1d54fd59ea696c2cf958dcf0c7d2eca8d2e03e759010faf0a1ff2a2c6e38269dbed50a2533185c84c55143a46fd9c3eacacd2004bb784564297ca7a9c852b00a72cbb705cd17f397ef42b18a82e55db41aa087cbfff6c259d6aed513a1d0cbc873068126ea7517e3311dd58fa8a5836b57bf81d6124bc842e4d2156dee8f89da3b93cb0bfcfd0d072e3789a3b2090907bdd6b72ae641c26fde18c0ff059311342a5c64c24dbf51f0bb6015cc042eaa80f51119e63abc31e238229bbfde7c3bbb4c0707216215a3e674637c576a7a54dd212b7bde083cc7d0 (by decide +kernel))
          (checked 49609 391 0x4d43125c7265fbcf3693d97ee1a1bfa8a2deba97845ee1957a534773598aec5c2cb5e0d79847c07ba17359c905dae1469b4c49cd93fee34e4142df0b8d148c6d990dbd88238d900497e92a3f0bb51a008d5b4aaf19236a4c82b4992b7885fc5e9a8414d6a56e349c20815e2686298a91768ece60c9471a6ba2c980cb366b51cdcb613bd6d543dd1065c35fa0b6ecc27d05d7d349cfff9f73dc481934d354cd4ae404c3a93611bf60f9ba4d6e76d21f7fadeef77f0ac7c040a45bcc268e2ece152edef6fae7f4a18cff19b95959ec8b45ffc0a73785cdae5b73f823c2ca7b22a04a2aca9249251e5e26de31ed3debb60809f4cef74f64efdd09b8770d23c74a7a10405da045823d028a5cde3eeb57764c4d837dba6818951f7e62c15407d634cbe8746a5e3a91d0bcd6843a93624150e1b29c36da9edc1776aeb27cde6c286006bf5c72a69d68e0273447cfa718eea9237d0f6353114ba94cf072738ee3a3eec9cf25356 (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 50000 390 0x4aa68b84b0ac1081caa02d2752ce3b2abf47442ec18493b9f6bc84c570aac3ad3369b087d188d6734786fadd5fa09c52b363d7e8c9e6fa762aa3dec068de8b6ae7c731d1b875bf7cd62da63db805ba98412039fa28bf6135616bf8d1cfe488cbe4d519ca374c5f838b1ed1599849dd5f24a13f8b717d8e122294bb7b9478585568b7cc66c808a349239367831c3555e5b14c3881d4afadd28ce3bb12bdc9b164a63be863579061309bef4ff48c335a7a8883cea287a9243ad65e9d12feb3884e73b61e5b1b8d65748ff9935a8056b0afaafd6e74af2b15cb2cdd006e7dd2b19df6bc0ce65476ca46f65923552d80ec62d5c2cd3eb141dde186b71299b1860fd2e5cce5aeee28dfb8e3547bcf2b5901935490afcca7436621efb9d885173f46ff65c1bbd32a7e6ad1b06a5b6b2a7a178b2da04a3d7e9adeef5f87df39f2e81eda06bead8117ec5fb3dc052622fc3e8e690dc120dcf0e3f475f53f5a46feacbf8c5ab6bdfe49f64ad8393f0bd5c1c6 (by decide +kernel))
          (checked 50390 391 0x8e1fbba7fbaaf797eb7d1a5abc2cdb4aa4dcea41ff61b5277599c801fe3ff36feae1d9e028671ca25cc4a19e3a158c4d15a4eab4edc76d78788798823ca360b1a37856018556373f11cfbd8dee4acae61e5d5a72255b5c62d6c7913dc44544c6154f230d8bdd9c7ef0948874aba523954ea3a5950c4911500153f8676f2af9ecf2856b45597f1a90f6b0ccae1d851fc72b2d632cf0c198de9a03c2b73403f9b230e9abc8d4b41be3558f02eb7c91d1b005d5fdf851aba875eaeb696b9d8a10a2c1e6774c130e873f798cba404e3d7e13f839cbbe86b6abf82628d9e13550456e0598cb86eb577f471852ceaf62ee4893bfb9d5b03c4eb642a730218123ed2da92ec3bc58cecb90669e42851b29017aae96ca0e0bd97ca614d8680333c86f0222688953dd96041d16152a0d95fbcf826bc3755e5da437bfa435c6b58ce22e33a38fa7e2189df1832b23bf02771d2a5144f40e635f7b3d40b17a4b7d57e55ec2cc5263ff9a359326bed845678931dd90bb188a06c9a1ea9854007998bc7f6509ab0cc88b87f (by decide +kernel)))
         (merge
          (checked 50781 390 0x13138bf4da89c78890ddf50102db156bf8db30409f4aa7fa0ae90220c0e6b3fa80e51a52eca64f1248d5de194b9ee9fceccc47a492d7cbd1c448bb443f7240198116597b622b71b85a4c09c93faa241fe95f857816c4afa35578978144bc29d081049ccfc91e67543a0f2ba29437f247b36cd55f23f1bcdcb74eff291eeeae5486079e8ba428b907ef8e1fa508de2a04805c274d7d826c1c3e8e605499aef984472c335bff655a76c37718901b3b6511fff2fbebffa2b939cf392153ad53750ccd7cd2ecf70bdfda8a1bace8402e056cb6eb1ee8ccefc8c506f622fc3dad72bf80eb40259e6ee9344161318720de9c2eb3a1cc035a2acf566b169e4c74a6896e2965978a4ebb519abc97323dcce822fff514e6480eb22a3e23c561e9ee63a8ee9b1c32c747785ef40531e66691af40e11acb3bb6f8e88a655cf4f5d2671c3ee0c293dce3ea47bf508d365e415aff758eae6b7eee42ecd415713f5ccdd485f6be3fe529d374e66e64bd02a31f58ed23fcd10da5dad99652e11a1dc3ebfa39e5cd042 (by decide +kernel))
          (checked 51171 391 0x3800fa75c8c3813459b3d7ec3599d00910d923cd5a11f01fe8b0ff97a6a39ccac0537ed1205279cfdd5203af0f586ffd874cddc32f96844a9b3e876533273fede80eecfef17eb0fc20fd9729bfb1578e5c4ea0cfde8a2222f802066de8c6e29ed9afda97255707a5f150bcdcfc8c323e37a9f40cd17e7957db8efd414bf8a1814d5cf0a6abe9f29b000d58db6681ed3a61d0d4d536dc34c27698bef3c282c904c355c8e76849e9210668294befaca4ed468bf726c9ea2dbe2c27612ea40c668f00c8c09c7418170e06627570d6f8bd4629fd0305a2c2d3640dbbbede52d0e3cdacc04eed3f5bbc43f4300f71abc73c4a577294064d8c46cb66a4168aa329c35d8cfd97b7f06115b9227da7acdc14fc960d396d78d91ecac0eab269d6d10667ffce5b6b404bca3297f0b3cd38fab93ace77cafdf692ddb53f2bececaf69098228d4599a7ee6d8ac9c5fe6451e6753f1280d3a858ec535713bf7accc4f38d490343cf4a3d676db76ee5f7ca533d5ac84d47f110907fc63db043463744636d8e135a589e2 (by decide +kernel))))
        (merge
         (merge
          (checked 51562 390 0x3c7a296707ad3ecfd50330d6f3311037944f8a382a5ab004e922715e657493a365761747e5012fdd5549c24ea9d663e84ebe104f599ce4b86b4f70f7ae9046932eb076b2846b7e6458cb615b66339eb87fe26b3a80437c3eb9ceaac5c1e329de9e6faae67e21251b6a19afcfde2bbdf67af9032f6a62e420ea2e1d846972cf769c6eb6fea1f82f86cdb846e731a90cf07664b57d09d21bd8a6bc0e4b8ac8c6d53b2b97047f4b83876e80908ed2361b0c363ba787feaa12cf48f7879e6b46a33bbc17a07542b0fbbd320838952ffbb05a0c1613f2a05b2e03b17635ef6d195014b6fef142026e762389b56029ba1ad22602f6caf66aaf186915a16948cee2765774b8cb7a96cfa4b9bb641b252980823ead97162f3e5509f230a9c7b096a6f662923afa4cffffa1572ce2e96bb462b833b977c9902a8df01c6fe2fce058d84620d3988c238b0a5849204cf4cd22b73c17a5c7a780a818db48e83b09161b1cf27b9d8fa9f16d7c74f3bde4eadc393bce93ee604c26916c7869e2 (by decide +kernel))
          (checked 51952 391 0x523c1f88f9d029edc68c6e3b14c2903100ac5a6065ab195d90ee154fe3abd91158e45a682045246e3a1b8c797b1c3ddc1e2539aaf3a1bd3a25ffda59225d87ce25a4e9c5789f10aaa2fa805162088618def662c7fef8bed47ed8fe6047dcaca016e65b2ff246eca66c0280639e29b8136e5710032b2b05c8e488a709dc73753efebb3c49f408dda66dd6e5908d2b0620bfa4134a37c22b3148596568e380377123935b76876e494fbe546cbb7e129c5b440347386d29e146a297dc4ef49e971ffae51d45504ae3ebce405d32f6b66e22c8583d252e2e2bc264c0cb04008f0c620430fe11d11dc56c8892de801ef2eb20054af8a18b20af0ada0d0aeecb36b94bea7cebb8ca7a3cf4907a383557b3f20357df83804115647a6a70a51f38dbc1e4fb40205f3ec9db5e8f77431853d3c61884ea174c17c17116d3f358fb52ca6f9bba2574cc6da45554a1ffe6f5eaf704bf543b6c73e423e37120040b51a0bbf383c37a2ffe74a2b03428 (by decide +kernel)))
         (merge
          (checked 52343 391 0xaeb097cec6d1441a5b3f86119fe162679fe0be1a920da8bb8997e37cf153c05c0b050dc6540337083fc72446616fe1bf9201f785dac315bf28037041358137d4e3f301d70e1f0be8344fb5f5df6fbc0c0808bd40d1a6845944a53236a1b3be6df1ed4e3c746df68501d3ee22b0e5805794e3efd93ca3b5f9ac449b2042fe7d775cc24f3cb749a1d8f853df265b215f183cfb55344b7a387cf48ff59c6b923ec8d5c6c6e2e7b6ed9eaf9f2331ddfb90dd58251e0e9a4bb045a9c55e0f204e4699e0b400b7e67009b275476f78d57d763c2c0efd45114f1112970285a8bed7665b6a55b1e3db3b8980229d4cb483139f4f0af0213be7de32d09056dca643fb38d44bef8ecbc3fb2f933be1fd909a2892f785dba6e6c2b1cdea7d58e45b3ca870721a511c6830aeff0b15fd62e999728a9eca451e4b16ef27f7d4a5be9f372a512f069fbe815e0c193c0cabd7aca22b1d6b7e8af0a1c3106c3596a1dcbe82f9d4437a772e59d6fea3c2a8c4c0e7828099291fcf19fe0 (by decide +kernel))
          (checked 52734 391 0x77f6a200266723117db350342c9166d6e30f31d4f93e06bcc5cb453e0a83a04456932f93bd3eb022e52dd070624f9b08db5391701bbc8e47961954b2d1ab9735ce5e1ef3806596002afa148cfb5d79722507716c2a2957c03bc940b47bde26626acba3e9c6ea02282308d8f5b4aea2513cc659f27b8723411cfcaf91cf1878ef086b5cffb723bac34baed0c8528378b8824cea25cf85730b22d95986dd03759b9203e6df41facbdc90f7831f7c215e2fcd75dc580defa5e32dd76fb9344523edbd673a3b2780b9718838c4fbd133ac4b4a1803c5466939595b22b4413adb65cfbd9fadaa3d807169fa96fa63fae4298b9043a74b6483fc48af31b38b764cf27cbb0ad15b08dfe25b3d892d768555519ae0133e1ead783dbf99f28281509761e77f858883598103dc50d6ac4991711af84cc72b07935987737126bab441013450dbd42dfbe40b9e7935d9600f79429f1e0965e3fdcd6ca95a1665830f36af7463f422031d9434f71f013eedbcdf6fe213dde21905330b91b1fad879bed6eff (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 53125 390 0x383267c2a95aeb7c86eaf0b3bdc9f1dd620d41f2d2d4c443cc2bdd59d020c840d0fd51517512d146b9c3a80b9976cfae228868d426bd5fb209c90182f4b671741c3b2e814d1acc0227be4576d1361a34d8683f49ae3c92fd410f4a4659ba48e5a06e154f72b8b5af104927d7b013625f85c650bb637b73493d1ee89821e494c5671d2370c145f1358b9c250bd037763ae656bc7e2e009127f2a03d09e80c209c728759c6271eaddb5a6c65b19acd4a68dd5d1e438da8a806e91585188b673479606a50988e139b8143d90038535060933553c022d9074a2750c232768a378ff666b35cb49b2dea4fd3ec5418556e5bd20ad45409d78f2d6fb1297c92fa45095e9295f0c034207276fc458f40550064241dda3f66555b9108446e2bf634a1da46c1933292b2185324e567960142934e1320b0fb30c816630d6c130d75c8eed25b652144b8e1585f14cd0939e27b0c55c9ca45fa3138fd67d6b7478a194cbee67d5b1a510ab76f6174d418528ac188adeaa60a8652fd03e7795af514cad2c2e540921ff5a1c14 (by decide +kernel))
          (checked 53515 391 0x151ce4052b5816379ecff8ce9e0af80289c53c3b0de07c1ea4d2c1cb3fb8833636aa86c95bd6b19cea315da2e6d531a672ddc0d1c127e7ed242f76af9debb7d120f69f19162009e4786e10ab2d7674846e02401c963f509534b97fa2d2ddd6039ed2222b069eea4b3a4bf6bcdb5920c8798ddf096490a81ba171a65689906d7747680531d92e33fc862ade51e3b8f90f1a7344c89edc9ed29177a0b36913fe67343e105b5649e1edd3a5d22ca9ef030b105f3c9ce9a07017e269b2690ea3db81b27f99e2f9a97b13803bd6dc19a6b7007108ddac6299c017e4e2cb9fa88b0bb6138aeea328d13df66db554f21682511c46ac083c522e5b5d77a53cc3aa00722b7dca7264619829c964d92b57b231e56ff92ea87190fa6e2473e29f2faafc274a26830b443bac1043ccd9b1b8689c9257f4a21cbc81564de58f2899f72ad399dc970f8e604ef609a18405af8147efe05f6e6a80d93368335c3c8918c622c511045cd44ff55e7ca7163d996a93d5b97b943486fc3378e4b29f2d173b91e30af688b72660 (by decide +kernel)))
         (merge
          (checked 53906 390 0x1b98dd68cb73dda123bd88eb008e6cf41705b94dcfad967ee9f3b8de43d0480aaf3722d956d11b2dd6f782f71c1741009997c0e18d8a07601a346ea5ccea808d5f42428f97b595dd0b31d795d5addc5cff74f459b4b23e5d9ad7f8a24a36203a3ec8c067cbb47edeeb1d4c08ec9a275f159b630ca5603d0e3779788fbde7544263a5b8b5c23e8d2c3a0f8f6b6ddb930fbd425ef3e792c5e0923b53a83bd28829726dfe5f9bba70e9dbe89257ab9e258790be2850e4b3844eeff1b9d392872783d0cc8335390bf4f50c4a244b847823313198d6f563d168fdd3c9937bfc5ac77e0c7879e7b7ea237bf8cb3064fb678aee97257ed51029c680ad2d1525124550b1fc26e9cd607fc29fdfafb5c6db9795650bab391b57affb91b009d077decd7b6171329b72bb84e3b418b6911eb6e871b47a1d5dfe84393d16d3a99fa9be3d14a9dead1307afe29eb7798e308949fae75b40cb8667be1b242d533926b3a8731b1d6ffc329db264dd47e3876afedb63a6b6e7111ab442590 (by decide +kernel))
          (checked 54296 391 0xeefc976707ddb3fded607ca0c2f8c9a2aac7657a7884643a112c38b0e14ee30a39be82a1d0e4fadea4eeab98b8d8fd6ece4db4f8fd2117e7142e6969e91f849e1c0b0067e3862dd946d4e6ef0b59fd4b77e29bdfc99991559af18716ac2844789925e287b512e414d891bd1bd897dd1ff07ce6b21e87fc4116e9149bd490bf97846ac5a3de4ead00808fe1520e34b7066bf9ec55b831b6ac8a6e9e13e0e8daf144f3d74e4441bab01ca4982637974278df695ca88ab2150fa5acc5aeeb74ad1c5fe929fa05fb70bb1d89b5652f9ef7ac167d2f6862bacef98f1d4970ecd8383cc1d5aaa7cbe09a8f81330eb01d682e6f97ea8f58efe7376502fa94aef0c8e7323db7a1ad5b404066eef475cf0d1d38e7537c53960360c06e04560d243b5ed178e162f742050d3f008e1aa8d4d204848dd5221742b260f0e67970c1c9328ab656bb74b88183d070cd1e776172459044081001cb59c7ccd0c069e96eee284a8583aafd7625b7ebec4a93948 (by decide +kernel))))
        (merge
         (merge
          (checked 54687 390 0x3aa13e6dcdd03719b856e32807017e91f873678260ad34b94d6cf8031e910a5b3a8815ed2b76a0022755716e095414301f843e270d0ae83e69352d0fb39a326c6d107ac1ed3b7c5c7f359961f1d28f892bb487f370b66a63d216289536c8b7ea6c0dda697c5f6efcd1eff863e576cdc492cd7d895a0ed7341d77337f83bf8ee1b07914af0f47928ca38666337c000ccba4dc08d2152b9062a5a09f00c9e8eb8494c53d45e0e99a7eaf13ae276836b17ae22fb8b6c6204ff1c21a6569db05e685853c45a2dcdeb40541054fb9ae9d5185c8a693d791c09082fcc58b305d37aca05ffb0823d52b486b8760ee289025d12b1dd6c8abbd2345ec700c441ff298018f55b82a23ee28eb348cc4cb646a22fbf12b2d28e9fa9bb1d37651a67402325f7395039f4424ec88430920f6c1b3d007bcd2525f75caaa5df24660929ee6bdb34501b13ee86fa44da7ae4bf88fdd30e6d576f233616b5d3ac435edc15115de82c72d74f0e218af6637968a7212b95ec7131f217bc292274bb0b9c889b0 (by decide +kernel))
          (checked 55077 391 0x44f7ecf59a6f0764e5d8ff7a514efc554da101e2f41b25b2da34c1087865952ae4f949bc1fad60adeee15655521ce38d3465456ccb58b5c5532ead6d6e6999b00c131c2637cccb7ad1656523cedaf204decf82ac333dbbef2a60583b340fe808155f807a20f6e0677be39a65b99b50942330ce346b74a4938c6d3c548f395fd54d1d98f181e094ac41eb18b3c0a7a2619d4a6d9d7df62f26b063750f7944b23ca6498a56194129f360141ee497589b8cea85e3a0f0946d083a2176d8b2f2d05b0795e5850af54381cb01f4693c7d306db8673815e22d9ff42ff00491008b05a0c4e097a65e443455f02f154d81f59dc1fd35be0a52f5ad7340af10420555532d305a9ad9c135206d285f021ceed612ab1208295db5613f171876b139f539a6e8c0b043cf0fdf888bb378fe9fb927ae0118521133e590a03c00b138c86367240a0f43070c7c82f7201ba19b1e7db3076f2a37546d2306efaf714878517192f9815410456d88600e4c9801033bd5fe4a51e9dc8054234d0 (by decide +kernel)))
         (merge
          (checked 55468 391 0x2e156d8476885c182d1da3d1d97270025d9160a3480440e9c024107169b5d993f3584013b85adf2188dcd2ecdcb53a02b0c25bdc41eb5151c489eee7d0fff4f19c1ddcefefad9ec3d364bbf9abf493c03e069241e5f6b4dadc70eafa1ac7a42557aadde53f4b4134d06c84e99df7237c5e353e1be95d6d254e6b93ac3827ef90c54e4ca1e754401b54e5cd6832d3937d2f8e99d01321444a457219be93f6d00cc30024edc4d89e98d3a96858f9b57f34e7228b229b2b47956c937c8a263ba3be2c28bb15fad2b26cd0bd9ffdb708a886f18cd8ea8710183baf9a5d3cb10b4644047c52fdfec185c2ae10470823e79c842a1826f4d9919657a0864468cddab9cfabcfb23eb40bdc6a172593f954462aa5f951a980a9fa98332e864922cdfd435b863a2ba37c05c1880807da2db446988a6cba9c6de8bca77f11ec23134ec331ab768f7b536d941c83cafd4178351ad2818599de2b43322fde7670aa3baa1a625a01f1b39649d784059bf524f447f950 (by decide +kernel))
          (checked 55859 391 0x2d41b7fa9510324b963dec715bc3c39b7ebe0499249ff0e9085bbc2e0bb0973d69043d0a2407e8db770dc43c371829a4614be6ae43853239808f610594e9d79f6aa5fb1d3e566b8736be8dea732502fe0cdb93fbaa3524d202bb23c75932f218dc7027b5f8683938bf68eca9a778f7e0fb4190826e28a210210e004a2fb80b7cfc0085413b9808fc4caddd9731cff1e27465013e352b77feb14aca9326806c6134e1a1352bd49e3bf1ae97b08a4330a46d70753a70ff660a1e6c23cf46ee3e2499d1483ccd87ed93d215dd9339b36fb96ef9c69d779ecd9f482b8ed8cb6b514b0fef3755ca7f0e9869dea08810f4f0bb7970cc0ec94ca4e5ab0a8edde472937756169b02cf44a390576ff76ad2bc6a74e76928fc54eb0cd685a6518f9fa888677f5971413f1bb236c1b74d766f3c747b9be63baf65b5c304f7d1539b899f85e1f8ffaab7450320a64f0e110cf86600f492047d66c28bafd313884d1f91e779eca063b34f2287a6bc96bf9d09539ef4bddca0339e4c508cfbf6b7cd6d95e4 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 56250 390 0x193fadbe0547ab233e613d936b136402a0e454e4d7cf6041f278b34d5cf2b2aa6911942f37758c075b59c4c9e645d1530cfc998089ddfa1750cd939e390c4525b542867d076f3b6c2a9369f9f3482d58d6eced8f2233c49a41587161f7dcbc31f78698434b0b2c8063f806a801327b447e1ef9f6931f52eb5b8ec360616b599b6020ee28863d9c334c7c9ae3e103cac65d9c9ef0b614f52f70ae23d119011b52d56753aa1290389aa37289e378bb3c0a2f2d7f37d86d2541e621720900389448b8243282a02612e5feb4677f4bba264c29b6c889be4b43f1007fb3a93845150abb525af5a9a0ba3d974fca6b1c9d23743dbee3ad030b040f73931362be10a83c9aeadb1667da997b33c62f7053a74fee3a80cbfbdabc7bbd151ce2ab01114c0891bb1bcec617cb542729d3372a22874f87fd415c877c702fd6ba3de8c81a446741c0a6657a86748fb2be9dd5d89abb99b6c7598117053cf9825d0a57bdaaf13f41be7799bd58b6d8c2314803e1501bdbac1f4a7a63a36146a07e9c07b5e63cc5fa39d8dc417c0e0a8b359774b5d3a4 (by decide +kernel))
          (checked 56640 391 0x2dfe3afdd2ca251cb1d559091db72e6284d8c2aa18095782b04a4f1f45903223b38a8b650e3aab14f565532cb8a560125117f2daa5cf68c01e623383eb40da7322914a2a29ee686f3a5e5a9e88f59fe23e6e0f9b7cf9e95c48897fe20f28e7ec097f2c3b4b2cff12536fc2dc7ff68092aa7ecb536a084212c0052cf2ecb095888b903ede41c535693bf6acbb40e9ff318b2b5e36d8d60ced52146b0991cf67b4f6ab073839600f56b91bd3837593c62ac6f0e0d897cd20cd5d0c54481f65d602c7a3d890f8ea16436867f09350b461db35016d89b0cb78e850f2c535af3ba543353f82be168d4cb84ece2ec85b6bf2ecdf138b028826a12bd9397da438bb700564adc8e23553fb554b26ae6bc3ba70164fb989c2fc3e8ff4dff4320fe7a642061a49f8740b59a7044b69a3ad931564613830b4e85fc96ec11a8357e07f3bd272bdbbe03f473ab5c5f635473b1a0c18615597de755eec064d834a631c7df3c041dc56b49af58c34216d0311fcb509744b2d1 (by decide +kernel)))
         (merge
          (checked 57031 390 0x15bfd18984dc27e0835a127d832ebf987ba0e16890fff54124a98e73f7991a7dfe873f4ffbff103c0f6577c754aa728bb0227982191c0cb91f64d153162ff0bd11161feeb09cc11db40a7dabb02a5a9ff43ba3f676b77d6aa13fe8fc5387c398b8951f6a20920812a222f229eec3c32585c00f1a8bc20079de3d1541d03e2ff7030551993e6a10d6e8236dae5a7441b865f89fc359a958a0c4fc63088380a406ea09dc356586ec11761e3789b84fca1b3fc9a7e70c41ef79fa0c2ee1ad6c52ab5339885f1ec1f22d73911a880f1e784eba3d224e68e161517a6f762433409d04039fbbf6953f58182b81d0e706c838d1adf5a44efc8203029a547e327404c8098b9fb4cfc61fc9e6ecfdbfe0a76338f7de845fe0047db746c1aedcbdab6b61fe788cd3292686da40226f355ae5fc5ba452a4c9691f7dbd8b44b1138a1e174c62b0c4a198bb4be1883254f4cdc023e73ede5db85df6bfc06c50aa73bee85c61f64c4cfa82e21583230 (by decide +kernel))
          (checked 57421 391 0x944f5c3ddfe80c9324e405e5a3512b0836e3f75f84690300cc2107dd3d671990772988c8a6ba4aeaed2c42244c1a4c3b7fb63b03b2bb966d4831ba7523301dd2727dd24b4ffc54990aa6e2220714d63d5543844aa9f38bf84260fe1ad67c0b3bee18a0738da7aadc47b4c136a030c6b653086de12efbc0afe25bb866033c7ad25ec0ed2e2bf05d6952cc891f18b605cf557e0e1f0fdb43d8d15118c74034498cb03eba6314c93986ac0bbab322264ec66e59b1fa4ea7d0a0894347671abe8f3e99c8b36deadb5b1432c8bca5ed6d92d36472833019cfbe8d6e2c91e9fa1335f1768d656e0c805ee56309b94f00a81acf635b59e270a06fd619510ec1ee07c7e327f5ddd22e6bf0cd24cf9cafd5e7e073c4f0fc679879902ab5dda6b68a3d46632fe08e57d08d884654d2281dbf8a8cc001c426e5bb8c40f4bcd0f066a95dee990164e400797924d795d262bdff7f261133d8bf777cad906bbb07b8514582a46fbc187cc124b970359564099cdea87087ad871e2266a3f9bab1f27d6102a868c08899 (by decide +kernel))))
        (merge
         (merge
          (checked 57812 390 0x15b45ded1aa5e1fe520d0e0d491722f175bb5a857ee6ab93c2b0c16bd5f5cfd078b10267e0100eda0b298938a797fe6a5b2b497545bd232600872ba3febcaf5d8c5ac3cbc530f2f4e501f4ad0b5c91a7176fcd7f90c6ecc1b7b381915b2bb80b0bf3f31d977000321aac1f5d81ab010ec7844992f0e2ba897b2ba74fe3fb04beb0931502681b28698957ee1f2d212e5d8261e8334e9f5b2d7d571c448f4373f428d8d774a6425512f21780b4ebc538374ff881ae06e98f799e0de54c9f4df9d70457a477c16e66e1f73a693aaea69517d44b31b24bf780ab7a71be5aa669df4ee48a76d48f2c00783fce102f37a771c316a3f8a3500ca870050678d2408dc467df34a6ed18653d2d8d4e2d39e240da6539334601e8ed7cae314e48d7b0d1ad19a93b05856dc45c02ea166f3ba60c94aa62666655d6cf045e87842ed5a67e16dba896eac2a683635dbd0e4549b6d906c6a1a2dc8bdcdced4c7ead89eb4d8436d6dcae50e86e4741430df8270083ff28ad400 (by decide +kernel))
          (checked 58202 391 0x5ee8c240803f5c965ae72f5a80be3f45c840f3ff4a8beb4d2f42c03010a5bc254c661b96c8bfb30b09e381f2ab08f038e59cc510962d85ebf57620b24f5038ba338811cc8eb834e836a773c0bf06c45c1b714143d1fed08cc5a660ac92414c973f1573803bc104f7fe62fc3088a484eb3bb272e1cfdeb2a9599a9a38bb4ae44deb566890bd8266e5f95f8d806d85d2f95040b841160112b5eb56fa8bd5594ba75ca623fdfaddf5550c7448e7964c2c0eb9dafef602e2c35998e03c9245b640092ad1dff0e4a109a4430cb29f00d821aa6970eb753ec93027b42b81942529ce84526e798fdb53f991821811b45c0fe986d26fcd9749cf4f017bbb3f7a740058f55c6cd58ae7b4de5b9d22c667fe2fd5847675f89376ac5c96bad79350e940011f43845844d371aa841deda4954e570e4431b3739c818b7748923b56d4f34dc9f3e101ea06226be09e4af3b780e5c1b9d81d485feda7397c0d5c56e69313a9f12337676e8574a3ca0ad43a1b46464e3eb5fb680f669b3 (by decide +kernel)))
         (merge
          (checked 58593 391 0xb339a343265f6e2c2bf5578b784e6ed03d7f254c7f968c7128005c78c07add97ec92a457aa6e3d690861b15c79d15671a2559328a34b93db63bc528348dc4281d53b85a0e5a22001720381bed9849dddffcf5dc7863e5b18369d2eeb3ec2802d36a27efd49dd3875426037189d59d8126cafe67d766ff6d520bc2eb2e53c39effdbb5d7c20cb69f39020e959b04def1ceec5694ccdeb53d5f9cc1590b9e459b26947ab49776d2c35ce97fd52f65c8e5b1283c55bd4c3984c57e835005c18c3be303aad5138f275f66abcc9b51adc6c6c206077df068b986290a04f03f896200c67ef7d77f338a9840f60b87c0748b5020cde0a3dd0dbe127474c14898db6039bb2ab0aae1f9cca1ca134d0d654e407ec0ac11fcf0d14b9fceebcb2e5325525c66318a21f96b9d95267d9b1a0426263bc1a90a7e0251a65d888a1415fbd58d606101173508c6352d52608b6b3a6c4a511ffe948ccb8c2cd0af189381b7e4e24af3f2b6b9f3aa2f34959c170f07eb4a13a20f2082bde3e52a214fbdf21e825892 (by decide +kernel))
          (checked 58984 391 0x1b74d48493922e47f32cd5da5100224c60e05992a8df4f58b8364bd080ccfb0ba00aab7401a4b1936af715b3ed48f8081834a8415365568abb70e3a3335df91eb734911e1fd80ce73c47c09ed1a858a6d897f6d3bb470a6b66a0d4eb75c2a7f6a6e31bca54c2550f274e8a3b2db5a1965dbdc0a24e66b27cdd3df25856cbe66c03303f4b15efd95f3bc287a5812ab6a98fa1dce650cdd0dd567433c892da07682c4c1a3e28756311a8dac2515e3f7497d3d92b4ed29c89ec832b6b0b82a9bbb829270f1929381daeedba04dbb6d2a7515f026cea76fd744e3a4e0b8badc016c94c3588fc368c92bdc25dfe27b89bc26cec0892ee1d5255ae516d0c61ae8791679e8fe9c655ebfda55eaa091fa7606620481f462f8cd21e6f6bb378a166f2e1986e7e8e4b985b924db9efafb6af5249e6f5000d675e4cfff34c2fac556f6dfb289dfd4386a0d0b3602fee60325a1e896195979af26647c4fcb9ca7c59ca6cc999cf98e604b73bac41b934c4fe01101369e81802946b8ec06 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 59375 390 0x31ae5666c58eeb8aef61de3564afdd8f8de290da4e53b4b7b1ad6184bdfe80dcb2700afc6a9223d6cab05bbf29947f0b2085216c02463d079316d3ceba96c6b07614a00e3827b602fef74dcc45a0fbd42b0c9be3863266de19b29a23ca830ea07b5457c5aed0ab1825b1e9d8a0e9fd586cd1c8fe25e8e320ff947fc7d1efd58c477b05f20ecffd952fa474c2ea22b23a4a231e877d5d6ee2b4b5d10b53ac628658805f8985819edb4fa1d2b1fe8b861a7cc2c22d5aa7fd44169a562b37829a6bba8581bc7a72f1c11830516ebc43122808e1fe12edd7278a77bb26fb11c0e250bd59e4821854b23102371ad05afabff5e918a1371441bd471c4f93f28d673e7c00130c30a5da4983e5063fc2097468f9c5c540855bfd5c776aaf8141a779408fe2c59788e5c449db1d08cf2558465ef3021fb84ed1bbccb40a3bb34dcb9912877f6518cc1c17c7f9a00bfb3615c12c2ed7e045ee7ef5ac4a4d7677fb5ea9c746805587ca26 (by decide +kernel))
          (checked 59765 391 0x54ee665e6bcce2ab3d3241eed3168f3916aec8aef6d93f5d87518af7710400e53481ea1aa068754a119a4cc02f58c74ac5ebd548942a862ba2e706ae5157332af7acab6e0eeafad6520ee1229e8c7aa8eafbf6f1a5eb7e65cee2e181bb1070a731d19e664de03411d3ab227c1284cbae9e944b6a92ae87ae78a2dee16a7e42999cfc59af4363de19621f9c199073af463a6683905f3557b167b183da1136086f3e3dc7cb65cd2b38b35d0b03e82781e114b03c3ed8ad590a76051d76997b6dfc66440addab65498d3e2c3fdd3681a369ac1725881cb3c1a2ab183245d5ecefabe8f03f7ac25ba9e7d8874aebaefd9796127e6f0ffa42066694d170610da06f0e8629f9e0b8d61b9af1cfc1ed34015516a8b64d6258669214c32e98b4399327bd171856674150337a5cd8112f8e828e77e3816d9b25f305d3870e5811220e0d7ae2f7b012c9bad4454e075e1b5fe96dbed19997149f064759d1c547ae5358a7cc7badd12797810b478387c6229130009483127b8bd5e15febc1d7fc7af43d1fc6aa40d1ea07d356bc156e772614099a5b8ff19 (by decide +kernel)))
         (merge
          (checked 60156 390 0x3337ab78c72f78bbf52c7a1c18f267026a0e9c6cb5b9d52bf76c2e6dd41ddd3d3eb060107b8ef4f07ece6c66266cd22b648b05068fc637f39f8e3aa0d0cb4db9c176b06fe5e1fb95f1ef4cef8ece39a7c47e1fcaad4e04a56af02f62b2d39606a029ab7689fe5732f315e78622ac0e2ec5836dfcc1682169210a431fdd6da90ab3a4deb98ee07a1f2428d447f793da45c3c7c11aff2e07a0091152ce0457406833e7ad6cc1797f2b09fe112f0aec79a306db281223c4892c6e7484a7058699f21fd00dedf662af536ebed0cb3789edf09dc280978307455be601a648aa049c07b5c3e221a86efd18fda7ed6ddfd6bd4c0f44dc9ea72ce3ad17f14b115a02b558462468deeef1dc8f2df24a23b8143b70ec8425491b4b5d4593a7ac7ca4af4b5fd206af44464be6bdcbbec980e3ecd3d353fb07bd4a99b48d036623c80d344e1d96637bec0ae9e08e361f4f5712f2d6ac065eb0660709f1fc87e39390a142ec66687a0e1e80569e07ac24ae5afddd04f6e38b0 (by decide +kernel))
          (checked 60546 391 0x17679658858d60ca35c8a8baccae09bce63da98190d068797ee2d4a7a4c0c6c7b4a6e121b92e748d6902e5dda17763c09bf7370f4a47b5a80d36710e8378f1c6ba4c05250647fae6831fcb59bf419f32b985b00b018633350a7af5c5572adfeadeecb1a4c5b002a5a3fe5655b41bc741167f732aad769cdf13d52989f213afb3f5e3aa195b1848239130cd91efaa919fd834a36cb945ed178ad8c7d877e1c36378c71736560eaf85e45ebda237f4e47199843c522c8beed38251c644a71a32e0dadcd69f9d0fb33cb04be860e3c28bcb538b8729b6a8011f3e671fe5224b3d39b3a56a77e53fbc28bca799bbe5cc9ca45323a82b31e0233910243b83441a627848073229c3a1b8e31cec6c545e30722ce386d315879b93121bb3459051f055745132e35fcc522b9e1625489f4229f4db6459738cd08566a148cfd5c1e7db03c7f3631325adcf84d297bc518c43c39b64e9e36d2459e4d56779945d3c35776531c1f96c79c2ebc573111858c856c5b1008f15fafdf4ff1d54b877e10ce6785df8ecf7 (by decide +kernel))))
        (merge
         (merge
          (checked 60937 390 0x4427941b86b69459e1ba3cd4e953c2a41a0a35fae9bf5529ba7a5e1ffdb7fe516ae62fbe16b8d87fbdaef31d491f871fd440d2947f0b0060a58c2fca7e41ba451fec091b0caa715aa963b8d93b5ddc9fee54a8344de340e843e718c7d02d83ba6c0bf4f579f0cc3b0037e6627a70995363c45a65359f549e72efb50cf3c298372fc969c05a27c20eefcfaeec54912fcb27276308d212cfab78f77802b7a4f7a332c92d359125bce60ff15c46e00bd6f6aa3847e0716754ca1ffc1335e41cb4ac5c24853fdfceeefbc02176a63b35f832bc99540ad13675e4c29e74ca198cd13a6a1945ae4af89794b71e9d2e8f8e70a845a1a8e26b7fc1f11c20dd0af90ab35ce62bd75346f5f98af4e6d136f727bf9959193bd4d404a98925d9e00826053d4895a9c3a9bf04fee33a3e11cf0c5d4773070add8f49c1991aaad68cf06751c91c9638ab74fe5468e6968ab1479587999cdd8fea0933238081371e82d32fdec1cf7f7e805d0c472aa3453c02e5dac6403d32dec24ea0353 (by decide +kernel))
          (checked 61327 391 0xf60c039d6b65391fc8c87b8c323b971aff073243bcf4c9319023015096872f02c0638aa11b3937d76b6a54ccc3ac9207e2232ea83cf34899a8983bed228ba65495ffa489a8bd6bac2e32ec43180a2bf69f7cb3872ef63b1f3d4fb09a02b03de9a6d52d8d0096e4de625cea52636e1ee3ec6795d2e16e15ddeb461deca47cf5db89acb7ff895cdeadb30c7547dac41e279b07a9c07bb0a9295bad2b88b18cd4bdec61ad2a08496d1e70e772a7f2f04924f3192c9af37e56a5ab5f318739b4281c4bc510c9a2a93a507d9d11d4013f6a590160e1ce16c9d03dfc43e5f8055a112b04cfac946c20ad47aff65430e386200d730a27f7ce6c96779bc8d22a04c09436c163189d9aa0b3a65e4d0871a1ad5ad5b577dd2a8d73d5e95354a87b833efc69f0791425e978af93ccc09c76a4b7f222364749953f81a7609a1bd8587ef83c431b8bfd5ce3a93a629a9aa4e22cd8848b8ea7b9a53fc76781fd4d59eb64092b76c0f7b25d4aa21b97d5ab7a1b64627b57c0b9e8fa5bdafeee98ab3 (by decide +kernel)))
         (merge
          (checked 61718 391 0x2cf89d180f3067b64b6aea039c47c41062335a704352a7496069bb973fa2fbe17befa58ce480b55ff30010595e9693eccd5e7c3fb533b8fe985cb596025e66995f42411d30565a59805510fca0908682e1747eb6068b2d9bcf11c5cbe2ed43eee9078bc1bbf6c291c0ae47fc029340820cdd25851b82f6f00ef33be2d00b8e6284acb798fb738353abcdebeb01ad5816abc884110c3fde1c8720ab350d0bdc3dba5e591208bed7e09c8e03782b172f9216aeab5967a2869f96b0a867ab10ba85252fac269cd14f7a5663b1b80a253e422e78373dcad13a818f1ce14b278d64eee9519131451d1eed09fff4a954134d470e8766e39581fc4655b7e6cf350836b590cc9c647d6448eb0d0db327ac1103087322789ad11bb2101f88d5eba4de5ca1b804dea82a5550ea402f06186e7d68b1f49f6809ba5d71b72f486b08634c8dd815cab8ceb1b9b8cafdb5d5c622d5267ae525331400c290aca0d9005324c6903fb1274dfbe02c22cbd05ab8b42978f29378aaea827eee642973 (by decide +kernel))
          (checked 62109 391 0x3809838e7905936a968bd7e39d6dac3350c3a5e9eda9b4fd9db5852cacbcfa11bf48a7a4f6366aa60047c55f631de8d499040a5b9907a837844563313c402baf83520fa244274c774e1fe32552f1c776a810039b051682f782060e9e7d089a8530c1d199fed90146d48fd68064d3e647b84ba77cc034c02f4758ece919dc6458e20feeec4a6097733a515a438e28f83a2acab816c34fdda23cf88daac14a42c596664e5fa6cbe430cf69e62502146798f1e9eb86a2bbeecda7d8d9377a4aad4a7b9f8d45d491e977600631fa150d111ce04150ebf4654151bf8cfb9a97ff589454aafdb0419b939f8554ea5798c3edf4b9c002c0139d6309425a51b3ce927dde345a122886f4cbfaac86507a39a3c14cc435b932681d3669426d535cb91887afb6e1a226815fa38e056405ebd8cc60e767d7ce24aded8a9bee68fea9a8cc48229b9e1e51eee2f3d377d3924f3f9aa1f3d56ce2ef0f128c8eed873cfb37dbb176e55b5a63ee224f3cfa68fbf32fd7e8438c329dd0d8fd6eee3c1f42a1c9bc2b0cea2260 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 62500 390 0x40f52b1a3ae3e2ea872cdd52d2c2e643d14a4560bce3796290649d9fb1eb8232a5ecbf8db89d3672c30e966bbe6f5a2330ce5b8333013c611d6ef81b04eb40d12425ec39625bae97e3c027ed8d478ee15ac270546a568704812dfa0e8166a88be22235acdd1b067261401a4d947386b4aa30cd70f533490535f194c2a621c3ba254c23e2538efecb7c0a724f7cdce58a239e20369df5f99e976894c980ee905ced43116c65603ec8052735e855b15474875994ec37ffcc5bd6c82bb2e4392f9cde95b3d693ce7f9a8538ff86232f434ce5c7a21f9b9a8150efbec2684fbe161b7dc49be3615857ca4d247f3f3efda2b835d6a2b1261b7322ffbc7529897fec195d3513fd4a60aca067b8ceb60b6a61ea1c116692366d9f69f683a9a82515b5aa5ebe7518d0a2323f237ef28e0a8beb0d3645df6bcfa475d576d832858279dff8afa55c7476943bbe9800ed2ee529a9d56c055f6e71a7c20193f1c41a699ac5b7c4f884f95aa2d57530 (by decide +kernel))
          (checked 62890 391 0x95f57ea19d222da60cde6b43253b238cc2b9730b7c41e50aec4f237d2465328a176ce7d863c34ac16ae65d1486e984d41fb361cd483a0519f70b4b6ad86d157a08e0beef4db75840271453d349668e5bc5ef1cbf948235a221613a80e5b7d7bca50d111945655ee3f94419a0e65d9df407d729c956ad887d070f09372ee6c2cab71cc47830e117eee82ad1d47c1ee7e851ae46de7326bbb2d437da042bbb95e9975438a1fb6e169951853e1b0150ce494f3d1fa0a47042627ab7aa1b37cacc2b2c9342304d2f971ae9d57c6d88e08d9d5d1fdbd808c28e7146f3f1165a53238426fe540a8614ba7b3f8ba83815eca53efb597eab8abc34792959d068f5b0084f1816a9b6bd3112fdbc6dbe24f4cb4e5ccc1d0cfdbb07ec94be4bfe09cf276e81e3a912ab6ea6ec528b7c17a0a0bbeaec98e5940c338b69927cba621f987e551acfd8e2d3fc30375794c205813f50b68551798bf692434f5a283739f9823df01f01d7ab739b995c72a2043c1b4b02a15086d202e91862eb06 (by decide +kernel)))
         (merge
          (checked 63281 390 0xea5562367d50ef86b813819318f28b040948b79ac48deeab26bd86134ed1579964ded42a638c6dd8eb9f3770f8173e231c6bc6cce61278fa8e966358acdb5860037a68dbb080661b93ded3d6fcd1ed5b079906c74cdd92207885cfc4bbb811a6af99b1487cf8c3154eca0b12d0be2c30fdea0430fa4a3c318469afd23d2e0c02ed37e76ab9d63f557a9fc95915f4ddf954935dae0e0fe22ef56001e9b51f4b4ae7d539e9838275eeffc2bf8cdef42bc2aca3f91526a97f7439918a7616ff54bda4462583c09456821da4ec6708788c5d44a1ed683c891d88a403f35aedc14d1d3bbbac57a35273fc5ca4cbe22955a86c4db8e2d3ed41ba8672c397979b4048f5fe156619b8b61fb55e5f4666bc108ed26635cf99e5f614a2209e0fc111c052a2e39091f658d568a2b12846aa6dddf541b501d89d73278d8c5e0eeb5f87c14b0bfe0ec02e0d8a00cdfe1f7a7de20343ce80bf97d0d227ca6da8784c822f44ab4937e1c834d49374c4f5fd179d57fb1c2e78db4c0c0 (by decide +kernel))
          (checked 63671 391 0x6569f6c511edb4a68f5f17a1813ed15d2819a3f42d060f0771b2c916540d960eb7ec5a30e1f5ae19bd90717417dbb1ed978ca445c7b5b24b26fe587fb4217776064d7254c6db3477eba64f497cac1327aeef837021099302e1d7621f672f0e2c3a1edf6af9bc801303b524afc3460ccfd50d902530cb04e59a73b6b9c05d00829f7b718141aeaa2b9278999a0c3e802ab544f8403cfbc6e7004b5910f8246cc536a2157991494571fd92124b8ff20fac69264492f2f799cafceb747d0c0852991ef920245e574b32837343d7103232761e0d5c8d77d20a7f4dc4cdeb4a9143d7cc427c7f47233ace0e9198944c11ea0feeb702bced397c5f5f1ded3ab2790592bd63b22ecddc35a2407b5598c607d1f687b698479893b9b1c1b105a4baca400abc4d398b2e0038a673603a5e30cb3e16913b1de0c8660847393043384cfc48a8e071bd9d080d801bef53f80f825e0151fb6229588c0f713304f7d819b81d86e3e1aa4c2b2559b1289645e33c814a474333fab033412527a39a659fa4254d054e3fde00 (by decide +kernel))))
        (merge
         (merge
          (checked 64062 390 0x4eb4ec4622550e52b52edfd752f06d8c1bdc31ca8df54a7ec77237465d99b490c07a412f352a21a9166153a2e211198b9fb6a710791c802b8ba6fb83804b50aa6f2c5684cb490d9bf761631dbdfd5161f1bc268b39b5fdcc19e3385c3b573c464675f8c32ae12bfec21dfbab10c7208e15253b94f56db51a6f770c76bad807f2e07077063cda0432cafe8f355a057b6f43e52ec6cdebb5a4f71ddadafc80546c2a429cf8224bfb7aee1852df11a1cd413c4e662f1adb881426bc8478449019f0c6b7969c2aceeb0359193cbe0cbe54679651cdbe6376460faa9991526e6d66c05fecf0e83354a1b9baa09fcf97aca15f08d3b5f404e36f893ea241a62ef92d63c10b76808fc1b83ad85e6ca1f5d97f0f0f40cb50b102e1f8d8ffbedf60896176f9f2839eee8e4d829f83c6977039875e9c7575b93fb9cd9f14e5264c7f07402ece05a49cca4a7c9cd10b309d0b312d090a4a8baadbcc74fb05becc5d047a134950ddcd8cc09f4429c884e8fede37ccb822a331d20467327a88e2cf0 (by decide +kernel))
          (checked 64452 391 0x18ea9d420669d422abbdabd0c3ea383d14da15fd9ce40ca6b6882128120881a096fde8bb339dc06d19f73f2173836f4852489fcb2be5768dd07120560911dae3d920c41de6c4e0af6c5a3173c879032256e24d7cc2c41944b427e8052e4761233eaa4b595ed81fc98648b285695d8fc9ea79cf09af00e3ce1fffdc6fcac3587ac208f00c56c7198a8e3c8e5da03a528ea8ecbdfe1438fbc72e4c00a1f1a9467877e70ab5add950a3e349404cea3607c5d7f4574cd72207b8a24f92270649145b1c6138b5616809999b3c76845c4e3d94aa2a8b949846397956bf8b57a912e8c8cd9f1f825e4080029e2d6c28ee80a8bea5c9e24e8538aadf9396156fb5034ffb7d3742cc3a08dc60d3a149c2856696d3cf27394092dfbd5982ced17ce6a1409a82fb1750e374e2f2bfd1fad77780ff09649852ef829b7efeab8f6e716fb2ef0b20d3e3895ec9717a53e5ecac5377688bc81830279366001a1317eaaac47e08c2 (by decide +kernel)))
         (merge
          (checked 64843 391 0xf689c70de71ab754bbc318b2f5ae03d17cbd1d17641f0466c71d85e50087a21025931e7e7124ce3ea11846cd9f73974d47cee7c874efca0825475713fb44eafd1bc2e889182f177cb9d78c8be57b119c8366f360fc6cc436b684ec7b15c53135fd23e4c1e0be3424b126ba8b966be239f0273df06bb34d5ea351d75bbab83049bad4ae1ff86027ff4add4505d7ae47c9322279cbbe2f471c7dc644240717c62de9a87d630a6bb6e7cdd923bc5fea9017e2fe31ba82cade621eaeee567c3e002c5feb5ae82abb591b5cf4685ac3e0a13868bf6fa697e2c94930f761f020875ad9265d89b258a08a07c3585f4304f533991b21065212bf09ef5565f891ce7ac5770a42a0f910cc20dd2ad618b9aab4beb640e31c91615424398f2a0553f8a8df98c12b33438be04939468a4865a74f30701c08952a5dd7542e7e934fc01b73c956948db5001e49b3360918ab038c0ef7851c36c21f56c4ef3fd474cd45b3f1fef478a9c48a76884bd0014c832824d6f28ae8bac5a043219583f557020ed9cc27a1384d9b88c0 (by decide +kernel))
          (checked 65234 391 0x12e39c620e14f096d6e45fb7b60339a0a51a4a54fe48b97c30e1522e3bcf6cb55d07c3358203e467a6d619b35b4b0a010c3ed04039559e7f94e882c66e06da561241ddc0f722d9b9c8dfa95a8f08327ceeca2aae5cdb3f16b1a8294cff38563e5fbb6d2af719e5580a5ec81207e4867eeb3479802afbec15baf97062afc8f692fbccc0b34cc1688b928c4bef22627e25cff4d73d406740f7e86bbd68289042abf08ca7519090ce99a4697a639afdd020b7a48165bbc35d6b683988861619486ac2a2a1f9c620bd30e1191010b73bba52ef40c1ef904f359e74f442ff6dc13119fc08d3d56e556e6f08287f52c28beea2b959ed917df2e2f504c594bf672ec1050d05ea3d618d3918c8c9fd29c5f56780cff3c64ab9df81e3d46113510bccb47d99bfbbe5aa2114487f2e5229d37440743153b41820e9bc2e2415070614c20e5d6414cafe6cf8691e96d9e89b4e426913d1f442cc2bc6f97a0012768ab42ea6628ffcd4eab260f5c9f7c7b52e220 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 65625 390 0xd7ccd39277bbdfedf85de9ec82d807d1ab95dea22adb647d993a2d8f95f7bd0b6f3298b72fce00fcc7f37f72f3f03de1f6ca51e3c922e10b56900f1516491d32d49d4c52fdd0fd8b852a4d9e9d8900d3871041b8a3e91e8eec81f6f83917a3b8f5896ac0bfea496e16dcc7824c575062838a49846251b51eeb28d0abaf3a32db3b5e22db6fd5c3d25e8319f85a52d0f81b62e9ac6cf9625f39276c5aecfec3b0d320f8675217ac6717660be2538ad1e22711e66cdd492ca94635f67784d28a8cd4653c39c7c0cfc126c1928c42fec8d7a947418caf4a84dcc10df2a77c9980ddff17292f50c01278240d9aba8b78bdde8b3ec544b1e68046d2adfef54aad0f50c0e2a9b79469b5eadcae2934a93bf2f70e4f40ec506e725efcb86c91f6beeea93c6c51246e8631bfff0fbb1faf682ce2fc349f33c54f3e1c702bcce622fcc272fadefcd4cfc1248ea241d16599ca55f98f3f943a7a5437d0ee4dbb343991191c1c64bceeb15c8f5be4e5dee0292fd36e39f44249083dfd964ad7c544eb8b9c6b646e44012 (by decide +kernel))
          (checked 66015 391 0xedf8f17e819718777934a22bd4f099c6d7c06427591eaa7ee0fa51b5d3cd25ff7eb2d619fd0e184e5c8de7f805e336f991feaccb07f828a0b66ee416bf8ea6f57552e97aaff5475ea3a161068587d86f177173e326b23d39263815b252ac70bf0b607681dbaf697fd8bc065a407e0a496e908a9b8423c266243fd284be91298eac324faebbd2c647c16f6960d13dce77e07c9bbda985a5b430df31f82460d9850f66a185a74c2d0dee5b66d5c6300f8782d04094c765803795a1ed22631c0e29f98ac2cfb086950d6d12f52434317707eac5d796dae4ff7061118dc413c2f1c65771022ce5fcf41095e487c8242a1ed820dbfa96754c5f6a80086121b9eb23514ec71a961795e58747ec581bf7911b4ba1549b0607c380abf7f11fe13fa104663f472cfd9ae06e59532cccd0c33b230d392e49d9e9b953d68342c708d1f3152fb7e3628fa58cfbe80c9791e01037639855b55240840d56a32ec11dca7ccb60c520f008f8a822007c3bc60d091bb96f20eb740ccd2c2 (by decide +kernel)))
         (merge
          (checked 66406 390 0x35a843e5a166ede8d974f14b9610f028f5b083c0bf8ff99ce2406b772dfe813ba89059d3dd9541a1b97781c6e43cc6d152767837293e6edc28569c5fb56a76f20b6ce770d821c4f142a9deeca348b08d98be39cd8684b0e0874d6dcb1c2156376763a7cc79241e813024f4c62f05895f0dce47bdc013c29579c1505b8719a6898138c82cd6832edea61b820f549537f2468a7e72b4a04c27e2d22638f92bd809f3d1c732b843ae564bfcede25d4ecf0726244fc5aa268fcad8c1ca86c4530e5b4e2c117faee887a7bcbbad0911e8a20160f124c68372d8a7af1cd7e274df70139278ee5545250f58408dd83be0e7a09d63ee6cc835f064c1e51db3c87924d2545564400d0037ab3faabff210a309b68a860248e819481b24e68ad395709cc588a4f6090744c679735f997a7e69fb8705d3c8f7ee75000fad3e580dd5186ac8bef346526fc053d5437a5880407de50ed653232b3db0306987b773be653f8a760e38343d30d4142a9770786f9c275c15963b98883b27ef90c2614b5f83b1 (by decide +kernel))
          (checked 66796 391 0x1d8cf9b3bdd1f166df7b77de4011015ccdc04b79f590fc4d8f6fa76fb54b3117331e00e863f91248ccb216367ba8389ea6fa99fcf8a94a4c418e187d63e458ba87292fd5022b5624a12f95ab0842190b97a10f41613e02c00020d47613354269b784737a61933ac22835f65c2d2705a2b981b7f0e1d32a9361acce18e24960b78a3435562d75057341a3bceba1d588303fa23f01fd20bd4b07faa3fe83d119f2ac172ab88fb6271fb1da42621890c6f42ef63caa8eb5d97c4f68b21ede34370670a4a7d60709b0a242805d7d1ef7534d68cd6b227061ce223b922351ebae4661031e48caae9fbe33aed1c2fac433e8f33e1d2f355c17c52cbca6638885f2a5ce89700427eb661f675f48f61aed1edfbaded357eb2f45d77fdd0a4227ff8cd42c84fd2cea1c96347afeaf6947504c312948d67df8bfdcb29a7bd6652175ce9b41e11307f266ef2931bc43362fa2cef80cd5fac1e5578ac47a5f4e76ce5987a774763fe2e83f5d313c6834 (by decide +kernel))))
        (merge
         (merge
          (checked 67187 390 0x53a3c5cd0decc42d8e631d1156fb80ed56b64f0cd147d51a094daee6b98927c3965b220a3dd6037acd29b8e468725896d7591c91af579e971a3c809cf53de06ab4a04d6e8eaa6d035ee85d39c86e0ccb9bf3dae93e3698aa29278912ba1a195238cb38d7483233098c4ccb867b74fe1d7ffb1475e2c84838dd72fe9ee647c25bbfcfef794d666493b946903a290bbd9b4d128f5cc512b49c21da36393c85017b950694bf4f93c4af0b600c5038b1798721c30fd4e721177dc420a90d6de5b0ed3c86a7013cb58f9a64396b8cf48f9d4a703905e9ddf0ec4b297ff0d4378892d042d61a360dea980ff4e91c111fd97aaaf28f0965aef975cc0e91e50af31c04de9e661d8d22b134aa5da7ba1b74fc538e710ebd3b46016b54dff389ad34617210732afd897658ab65449d8d9ca33818495481f0c5b95d2a8d39dfcf2a3c145663521ca1d693bbe4a1651c5f9333e11981f021246d607de68f99d25bd5a25f29f27182dc56e82ec61b8b47d0acc1ebf37863261d33c674c (by decide +kernel))
          (checked 67577 391 0x56fe462a097f9e32fd629c32b7b93440444f58d3daac1fb7c9023b355c73833539e6067605799ca945ff36352e6a41d65753fb4d1f5b5c69516d1cebf820e71bfb8857f327e0c096ff3ccf81058edb5482eb790b1503295a801ababdb4339f92d58580c4e1bea70627138c831215a4bdc9dc329fc097601e37f9e0cbaa89a62bc61c585f9a397e93f7f54761c8662b1b7f227764cfdbb69e5df67d423854362b63fc293d6a89a1f7f4fed8ef78da62714b9b2ce57f65932a8de60fe96e5f7c17412a823f27f0404ba65b991b3eda9b06107eddb335f65e00624bb2c967a05d3155ea5ed8beaf80adf0fe09ca5f2086db7fe61d61f9b41c06a09a6e95a33660764368e90753ab2d2365f3a8dba3d02608bc4b33fff1fa5da385712c968f16f02318842a53631e748e5b46baf7fdf2b58fb32c47d734eb0516a6aa2819aa594221af6fc4c07e175c76fe2dd5988c8fce36a43c90006d2cc61942af003a6ddba9e381c9cefa7da09e5574f8e8df686b59b22baa3171b1bdcea09cf735085c4f35bf7db0 (by decide +kernel)))
         (merge
          (checked 67968 391 0x48db015b7541fbb058d00912e4f665b20640a2a9353c3e474e02b034820adddc9d0c0d8d82bb480c79915efca5680be50f61352de5b4920c9a5e95b8f794300d9393a5da273d75669f3dacd831ccfd94975f4e8e92cea8e45600ae44c113a78b6d40ead120a662dd4c28e08e17f86cc553605f7673d4674827ddabbfe55cd32a11977cfa85131fdc4c31ff24f6e1baca6bb1965744d18f3689202abbbee1f2401bab1247b41e610ad3c1b53e6ec079578ba805a0a5275fd0f61dcb107435315fdad5aba70c65992900aa4fc63841c4b8ed8e2731349f26ac723de912528fe0cc0fb550266d8062c1632c1b467037da205d457309e8ca470a05a821b1a2f87a5abaa180aab6f5bb3ed45781a0cfe67513383ad46d0031bca2315d31e34b9fc54e8d8064d86c433002c6897dd2fcac3acc5801b0bf367725e73a5bd16558da61659ee18901d6aee8982080deeae7b3b21eeaf7969c9eab3a30d76f4257744a656a15caa8817e7b641ee923bc2d2e0b731e5103235c6caf2 (by decide +kernel))
          (checked 68359 391 0xa5947273435ee8cab35e77e045df7c96b7e2afbb138d69dceaffa9df55cc548a0a0d05e9001ee89f515081002d931a7f3b9b8082bd4f00d9de6460ef7c987f771b5f78a0d38cddac24d60825fb770732a869cbe75400be432457762c7338f97eb774b4306fbe3249d9850373e62d6a3dd34145e4143c041576617bb1118c32a3d0c9fcc1800557aaeccbddd3c01ea68d8fb230245d8a7de9ac0a497d197621d74feb42388b2b634d65bc47a06d3581280cf8da2ad127cb2d808eea7bcf1081ee7bd3f5b395b85356378eee9d046c64f52cba32ccbec23da71cb154fc4f24940dbea53e7ddb2644672bd37d2581aca6aa55b6bf3a354e5854e890c74b237b78b0c29f234aa2706b882274849211667b71bb9679bda4df6032a2ebeaf510ac568a2ee6e3bce243e4205dfb8fffb24d60697c68d56ae13be399ff258af93b37d6d6d6ff60b5e321bf2b34fdd264a07cfbf35d5282aec586da077182bc7e70532b9181e3af66b4208ebf24af6135311763b693cb5e14a33b6a5928eabda7fdc5542 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 68750 390 0x18d90459c15b5881acbdfbff134821a404bab3b379ce784bf610460589fc9a580394a86dc5eacbaede3c5e482ec889e204747870108cf6617a84fea84e0131048961cf2d3271f5528420e40804dd72ce32e2d1467948f3a638cdfd00ea2e6dea5e6ff8adb88a6d088461947ac3182c5e3f381e9129c4b974036f56b4921a2bb791e656cd43211bb896d1e112f5ac006a7d7d8a3fa9c65c0560805d4310600c3777b56bc886003b1b93cf68a333916156f53d96525f5f9935979439c00f1c274377d61bec5363ab62582067210fa8b180c1279432983674319c027c3b700e20d6af43e7970134c66d82b5fcf3007761b2b38c14b06bcf43f123d1fee8ddf4fc625ae806ff6c333c83fbd7e7175b57b81973b296f5a5b508eb1f2b738783c3969d39022dade2b1f27d85d89f22e3796395af04cc50c50295a90fb3b5c2c5b7b4ce938edce2d94f63239eeddba19ec6b3ed9743299ecfc80b59b35854115dc24e9f6407e38875833dd4cd5ec0024b9e4bd453a75a0e1b22a963c600fbca4b107cb40 (by decide +kernel))
          (checked 69140 391 0x625d91615a0fa3a4ff0bbc9dc436f79680d5b75fd6ddd7eb140df443533a5998bc525dd89b6d711ea1bf203ae5d6a75096a56546c1e275a7d188e72e1adba2692615d236d153fe4a8140ef5e35c24eae35725a28a955a39e92caafe93462edd5b0f942c0fa0bc9482bcf8fd9aca4d70408042df8ad2684f9c459eb2909daff50b527ad8c220619076fc21ced8f96876b7836bedb8b88e1fe0b21aeb6966a7e0f9c946b4d3ec44f8a46a4c71a129c094e0f4dc309207c2a2af47f819b3d301adc98c5d728498990685d8034d7695c4c181a02a35c2aa6e61fec561931af4cbfbd6d2dd3516f6553db2a3e49f0f5894dde656158e09339b9ca8ca46cc1fcf13d079a2c0dbdeed7afec100973073e479622bd8ad178bdb7c5aa5e9c110498cb18ca56570721494e7c4a18ba0046a58b7d894b719749d58de94b8b735455956e886af50a4a53ec6a3fc2b75f45e4d8468d6b6c9ebdb9761acbbc9c613d5a453545d64cfb3ea21ea2ab5fba51abbf12a6cd1f1df82811ebafeb9ceb7d18eb64cdd7e66 (by decide +kernel)))
         (merge
          (checked 69531 390 0x69c360b2769d30b1988c6c979737ab91ea7350dd514d716d0dc39cb5badcb043036392743fd4bda6b54bde77d880147e4ff99f166b8965030ca5d532f732e2784f5a34966bfea4e7ce1838002bfc69814c9235981aae3c5b421e0f47ce9596714e0856e356c21be7df5287a9153b89eeb7879f2276523b85856b3912a7fedc3c42f4c9b2aa7d2be1b618283d348372f94f4aade691748e837dd8af6a5e12fd5a36cbf6b1c7dcd5c47ac6afe719537f6ffd7d39cedc6e05c7f483ab04c6b88adb419b691bfcc6c8efa1485282fd21e58f7b86523dbb6131a65e801234d6f5e34250a4144477f49d15d43dce90232e8505ac10462c6535de9ec1e68b02b7ee6abebe299cc024bfeadc8cab9cbd69a8211656164523a454e181b43ec55efbff03fc560dce63941aaa98e0e443cc60e65a2c8c1ab0ce0d3a2abe7b133e6ba7654e139ba519b957a611d876000ae417429e48e29ee4386bd700915128f87bc49f9c1583558b1066910f779628d19630bae8dc677f953585576d2c19bc6eb60d8002f9c055f8ba2 (by decide +kernel))
          (checked 69921 391 0x26c125b5314b86fda538ceabd8ab632a5eb70f138a30b7473eea678a7218673f289f59ead4c1ff8b3cd990cbca5b7848642377516cfc70a38a6a9a7d4b4c5a8dfc784789cc71965b6abf1efffe2cc9afb7ea52a5e6c26d602b01516a38e54078d09a268d9a5fe6332426c3afc8d116a3ac1bbbdb1a5c8f88c95b90d1cf7fec7be04c13f9cdbf2d1e149156a4b14ec79b814a1a9eb82bc33aaca094c07fffe2b292144c915530ff251c21704ffd249b1deb973e2c52909e7db2b41d1fe55b27a3091a09436e9f1d50b7dc0302573f5fbb6054ae7c1657d2e47619c33c0a8fa9ae65b6eb1adefdd2f257acf40524acb77a70a8132c1d721b50540927a97963825f7c7574c03fd0ca62b7c3fa451ab26865a6d8b2571816e50cd1511e5663b433f7ea6ab9474e831c936c37abf716bf559fe18f1c40d4b1d6b5540076ba380729b353aa74a4c27a54aed633e7f554f3144bc4892f761116d845648b80f12d985fd1d137ca079649a6ab9ff14af57f0d8b78b473b82903028 (by decide +kernel))))
        (merge
         (merge
          (checked 70312 390 0x30c9a188e7b0e80b525f92cc79f63ab63b3712303deea47c492d2f0a43c71e2baacaaf3d9099925e339fa9332d79af66ceafb4091940a4168516845c293e8438f753035a72b552e70c9998c70b9b10a66cd027e7ca5ab640d45e8d2a1a83921b5e4abe281d8d39b145af85ef189fc840342a3696f62ab919010d20c610ca347bb5ff2b93e060414af5a8e132bd8ba85b9d92ad99cb39ce273f89335a4bb01cc4765f7943a3da4c56b8af32d58af87feee03086a4753890555e3bef19d9f0953a214ff75f550f98cbd00239bff831d11159ce3dcf0d322b6454231893ead1ec5d1e1bd33eed99be80fd0e89d2bca7f64a344000c9ac027709cbac17962559149a8bdcad0d04a772fa7b0f8a49a29f04767badf838b788ae10715ae894bdaa59558fcb340b7955c5fff73a83cc1cec9b5f9e6d0c10b2a9f927086996b28008eb5931171db3000c85d53412ecba3b591170fe1666c21ffb633aa24cf2939e833f4e12729b4ac7fdaefe4a12dbf1e36835a02e4 (by decide +kernel))
          (checked 70702 391 0x21742719e95dd0d3361e791139334e8fab69984129633ae955056e45d36ed975bfb723aa0dcd4ce2264cd0a45d9b6fbab49be248001ef84f53f8d5be5cc936e7e33c325d30d1797be4684095ff883210525224978420d5eb066073d4acd6e694541ca0a0e22cdf95271ed12bf2628b8e5909ce48d2679b0744a65f435eb1832b806825fdecd0aa11a47c65ff5f5bfad8a681f87c46ac2768d86aef60228e2674ad85844dfc5f770a0e56e4026494787e88c93978ad01c96b5a87acf223112d95653bac80b34d0fa146b6750cdd245d33ddc73c9d971dc2e84440b6cf5b8438acdabb3332eea540dce80c2f0a2a75e64f26943b969f287fdd6326e6404f3e7008bc888b6ab74ed86bd1e9d30292835d64d2a825915dac8de528aee4e4e288592c2905bd3818cdbe1551be8a21e4848e94617349414b109f83b073cf57c0d9418841f714233b855546494d2e54d8133fe3818f7123ae5a7411b2c0a4e4cf48d57de722fd8dafdaec6cdabe9bccc08aa77e03c0250d004f207390 (by decide +kernel)))
         (merge
          (checked 71093 391 0x1be7e554aded15d860f0fbd9b4aca5f440e54b09a574af31cea1e8adcab3f5693dc7f9d97215e0bdcbfdf1a2944b4c065ae38ca6d4a5b416ad0efa01284be569df6aac7bb4749526ba41a1e7d8e4105b7662361c4a045f6296371c0cb844bb78dddc8de6d350ebed63002712025c45704c67a60a12ea5d226456eae9dcc31b45c367b8e49680e38f70fe296860b251770b2614f0f789f1e8c0912bc8406c4cc8ebd03402babd4eddfabc4d348e0d4985a6359b775adc54cb87417f8fe5266c08482065148d4e17c947ecab25edb9e9042ba56798c62066c069d6e974b0b83dea15583f847c4f7efa91784079892434ef57cff2fd66d4a2b7a24ad0a920e198edc60eb68a4ae416452552aa96a2049b318e7fd7a7f27e09cdb07bc0e7cc6cc09e2664e7fcb6ea3bc293d5bc8c81b70ac83ef91bfbd18ab88d7202cf54586c2c3356aeff9c05b9ef8495ce83c5bf48c07e8b7858d3c217813e1de7227ab82269502bfc86a030601351dbb7bdfefc987b525e5d44623b95b4fe6cca714ccc819be9a7c49213f3e9d0993ae00c69bcf1 (by decide +kernel))
          (checked 71484 391 0x574624fc84de5cdbcb778e811c4ef71bed25d7559a1f8b22427ede28874c544779dd424ebbed9af85b618083de3a1f03504cfb1f9a14503a0763f120d5c51d33625cca29019aaefb0247acd96b17efe5373c504608fd466c420f19c5efebdea161e98445176a557dc1c63a12ed835e60f435c5fd893a39e8d3c4433945b51def7fc1f2dac1398e54bf3345c2b303df9d4504a3e2b13e1952538187b209d9379da015ab110299a49c823005d634ff0ee6476cfbcb760a282212a623df33a643a8daf53b2679be7a35a063f30a47dd4f91ee3a7aa1057f2fedca9970b0013096c2dfb5b2ee8ed83e832ff16101fdede29103bf49e07e16440c9026b818f47912d6d318f275578c825675309bb99d56307d5ac69e9551e6e128720855beec835261eb7987f23805649fe8d2611a6376bc4421bc607b691446369b9915b0e0f641f0432d34a0e4a8997a6e70c36b69e793055ce06d16ea53b2fdff0ca615ce44c04daa7b589b938e60239fe95db176a862eb7a0cedd499072d39a90f319c94576fbaa4 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 71875 390 0x7d816f3866aec44f368c13b5b2e0746ab3380af48e75185d8073f607443e51866f3b627c7290e8cd23cef3d6adcdf715c0f034654fe8b7f69aa00694ee9a85b05935a8f30425cfd5e2607bfce85abd01917ce6d27c83698ab6df73d62bdcd076e6428874030d732b073a64b17b2143a888c58ddf8cd3c545dc42777acad57ad311547e045417ca83d954080af9df592f1a1f081b8811bbbd61b146dd32bb4645331f98042d75106506148dde0fbb5338ad1bf59e8e95aebbb704ffb35ab6d1f9b8f11faed24e987513a5eeae9af2f1ef8b2af97a17f6cd08e54fc3892efe42764d133bce8bc15428950080fb5917ec4426076abf24601fe30091a5e07062de26fb295faab1ebd4040e5ac8299b2eb10cc1ade95418cc8464ca23029dba7b8d906a7b59d94c5ee2e48bcd52d55471c0990168ae5417c176878f03d6705a2742e6de7f0245d8d98b97fec2f339b55a27f43edd30d00bb8a7b3736737ff510608bef05ce12ae16c6039e1b85db6f02dba820 (by decide +kernel))
          (checked 72265 391 0x4acbaf2b6f2d08ba12de15d439381476915f3c4984e1e99d4e8df3896eb098dfd42ba5a9fcbb0fcc144602dfa99ca4839f8a26fe478a9f1f9289cce1608b90c5fe610ed0a142c0b9f73f50bcff9d970a83cfc28851f504bc20abf7d9a73478cf40fdddba1569b812383495568e45de93e28b17b17941105f493e01691c05fe19e2333046ae11b76b652cc86e1e251e147290b2c3024327aec5a83762ef85491f3c444b9a1e34230a7008c83cd11953bf24be1247ae3cac8545b377dbac7bf102429ce630c0cd8185b429b61f81f79af5575578e32163d3b388bbee034db5f01bda55588cf124013200a89ac68273890a1663773d2a8d5e9ed555240df78ae4785278827c176f94320cf4c044c0524db10ff81806f5219bdee13384745e4a7ffb87a43f83d19085d03d6d4bd4c5997051083bc6a007fd71a2342cceb92cc6a59a71911eb028807160744a002664fea5b83a5fa9c0f9903189f70d27dd9e36ac1c37156dab41dba2f17dd223ccd9f9c0c216318cbc165a6ce09805ec35a0 (by decide +kernel)))
         (merge
          (checked 72656 390 0x1ef19126cd8da79f3029a7fa679e489daa77fb3e37a5bb81e423cdb2cf8884ea6800cc95d34c919b8c2ef52c6c5f5b1ee5dd7a049a09650690f74d4f434cd84ea5381af08fbcc1bfadadb6ccead0ef52f042632d537bcd4843a435de41833323af1ae5633d60c285c5301255f2e76032262b6d907118274d0cf75a988197fb4622da9051f160e8e64d71efeb0b5f3c2eab9789664ced6162d526fa4d5381cd3304c328d8a25fdfa185eddeb4ed75194b50342487d5758fe916e1be0ffd91136518df15036c4d24b9d46c6da7768f17736956b3fe7bdf5c4a261de46dcec575977c05fed3e91be8be8df07fedfd7420a3a2129e960685ece13c3b1a05f1139e897e3cb76bcdaa344493f691952233b86e0a1b2d3342f0226c41d92cb3473aeb76a1b10abd12c1f905f7e2a949027bbe9c8867474bff4a4cb973616697ece0ba93c6093c9452928b2170772c917c972e86f9fdb6c0bb93caa286b5c29af23560de1cd816215aea3978e666823c71029692c804654a2d4c581389a0 (by decide +kernel))
          (checked 73046 391 0x23154fcdaca94c0a54eb232ef68d2768f4583450b70599c0d45392f4e2c6e4d4b1a0f59e96060d63509ec750cbb8ce41ecb66e528d2480b54adf1b8b812ea8d71bc685ce4ab994734ad35330077979232a5490740c0fd9302d9def87d068dd6494d0e3d8b66ec5a650d9e484daa44c63f142f06a94e2d57bd2042c2c19e9ba6a37a21eeb5fd8a8152f0864244de68ff47865ae88a8e72205e099802f223d576e0cbc28fc2e9cfe43c8274d7567a647003cc7d326d0350d7f2d6d15af040886f232ded82fc5ad64ed5fc550ed63623bb0b978183dff30f083ace5806f755fcd2228a08ae46100f5074baaad2abfe862ac3132e653669101d5b3b7c3f897d282d8821cc6c6f357c644e1cb58fdc2fc2b9438f5932896985a0459070c549bfa95e4d9220cfe9a7b3974845c94654686a86d32740c1e0f5c8b9fb9b47b2d1e4056c928001566ce904fd117f3402f7bc8e2a2a995af9d69b6cacdd2d71240f997a76c443b4fd3a23dc7afe1e881be67a619fcd195b73 (by decide +kernel))))
        (merge
         (merge
          (checked 73437 390 0x32d8b7448f3d5221647001376fde8165f9c8597ef740f6b569061d2fa096d86c06c545dc2c4b4ae17639e3c818800bcb0fbc3c6d182b4d0348b32bf6b5b917685d01c7d14729a34603dc9102348103019236774eb756a405d95e61eedeba4cee072518eeaaed9ede65ec3876ed381a48c4d9311b35c3b7be43059ebad08a3c11a85b665aa793add098f9b13b7c2424cdfeb39d80e71190d620008b2571b24ee5bcac6fd33c19a489c20253f043b1d7bafab5c281b6e6b5c556028a1e3093b2f96ccff57965cd3fdf6f311cd3108c9bce09c5f9cae9341e6aa7712e36870c5e1fd6ae754d65bad76b2aabb51e5afe0fb122fadca288eb31851d3e22981fc46b8d469dba739796f9468c9ee31861a4eab000372fc583b03714498a7c65ddded400300a4b77528eb31743b87bdcba97ffeb1439e5227ecf1a696813b66e20705eb12ad2a7c59c825d6a474a003e845296234312e329a7aceb00ca1807e42fef7b7d65081cd5861804279360 (by decide +kernel))
          (checked 73827 391 0xc46e14a8d442f4122a8aedec4fe5b387f8c3159a0c992119411c9070082cdc08190968d2dee8a728e57017526cd3a493b0d67e700056be7a64a3c32544668f7c3ebaa9c22db8a85bc9b698d75c55686cd0a9270e69f1a5e2b0cb9c3518ccfec348f429c4f3b058a18bdb7799ab5d32d83ab457eaff611bfe1fd41ba38f0a0218b0fa81f45118653b405111f5babddd79dbffba8dd6e679b438a24f9fe04c90543c0cb65d80954d6ec2075b40ac1512530bcd8752e1347cfeabf98108758245d46adbc0502d36a748773f95f439b5180ec65ccf37537129ca3dc8ce69f181b95679581dbb37af3f05fdf15ebe2a91fd9e31bc352c87b0f1db1dc4f39a389b39853961e1e28cdabc5b7c4eb2a1777e980ccce0ee2fb38d0f5a433177a7ca03cbc3cebc8d3c8678117eb42d50005f1f9013058ce075812f616dddb836d37c0ed2228f71b50e2ba39f598cdc5fc27c98b52469ad1842d4cc0cd12f7cf2f1aecbdf8404f20ba090bc3b8315cc0578852eef4e79508cd57c0f6d2251f08 (by decide +kernel)))
         (merge
          (checked 74218 391 0x1f49f8dd4e4bd216793d56ad3c6d84697b78a580975cdebad6590f32c449a98b97cc2e216e23cbac51b5174729ad4e973bd416f6a7677523eb85723c17004aa1dce730371938cf6d009fdaaa93a79dfde79e0e7663260c5f3d5ec189a91c4516f4e4f2e254e73c31133db9083462bc9183442f37878945f0b1c930f891b3b22e4af993e5a5dc23344b50a186edef5b2341c98fe6100feb4bae220a90580790a31d270f046e15930d9afe17333e781e49fc3d6f922bdfef3b1baad9b65f6a93e93d8b81bac5a8c002024f66584d84d223916d3024a3037d1e2d78e03aee779d9396a7ac7d6edc929b779146742872d597509bc2917ffd2c52def8b17367fb6da426723b4982b42b6ee7ec34984f6e7ece96c03958fcd4855a354f93179d17999984fbea9ef9e7f2721f497805e44b28f397c7955b75b8be62419c7fec954d5494024c8004a661365ee2fd8a26359f0e8f44b873e778cc32f5594885400fcf0bec3c1fa51ddd392a56d78ee68e50b00a0c2327d45c00c92e9e77201d9039252c9f8051 (by decide +kernel))
          (checked 74609 391 0xf04ef6339ee5a773c5be72782b167f6920e94ba3e5c3fce05e8ebd01cb1a2800a71a71323ee6be0d356e28aae2f94ffaa513e7eb5ae5b4c93df1960390dd5feccc3b58e21f869cc7d69815c04630869cf2225b7459ba5d099e708fcdb77095178722c1b805e82b1d3c8d987b060a201c1ed0bce55ca294ad691419dc089b76ff16b72d970454dc531fb59ba37f12d42f0ffae5457d428e8a78e030d7575b10b7072c0775c2d8edf8919b0cecd119aa2ee6866130f8de8c6330caa572959528313a6e967bfb571e2bc8e2c82e901f37ac7883fdf95a4e56d90d853e4f53165b89408e4d1afd1e26b45ed7f3fb9f6a196efb00f33b37cc5614717f072bc6b2cd9c670f8d6d3c815d56c07622560460ca7afe398b7b239af74294b84b45477af2a5a254371f88d67a93fc9af9bec38832ec2e3d0c6774c5a02ca7176f781bde9311102d50a91aabccee77cc2498f6ae9f390ef1ff2f6e65eb9e919a6d438218f5048163a84d652c99378db2357b556d6b5 (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 75000 390 0x18a2499ffaea6afd5f55fb43ace9a6fb2965f18dff57362fb09c3a44e86c4e5ebb039b0274e0269d4aad16067d8242ab8d6e078ea610bcc31bd3379986c74608387c19dd6fb1a1640510cd05ac1ee1c770062f79dcafaa6065a7c89ffb63f722e1b6acadda868b593edb47376512eab7e7e9fc12b391e842169fae7d9035e3605657acaf790f5900e884b8bee45750a21d3c1f6c9f4664f10053b85bada8cb86685cd78afb6354ada8cc469b2747fc24192b50eb22ef8459f5a8fc0def38b4eed55a51a414d837349281006e3f2fca064898cabfafe098bf97a7c419e3b28927c5b57ea6cc56291423bdfedcce1f12ed6c3d9a860586f57e7e60735f783bad050451d71105efa2230792a6332c98ea01cac165e482f0e7993fed0b38399cd3e9ada34e512a0b9666482b62d158cfcebc9483be1cddfff4327b876d8bf8412978641752e6a6a7415e2cf30462b0223f25e43d5ed080d54fccaf689e685aefbfac0248c5906a28f5c7a67d3677253de675 (by decide +kernel))
          (checked 75390 391 0x1d4f35f9ee2d0164a64e0d3f3715848e868feec888341a4ec86ecf0a1bf9f7a6438bafb30d062852b2c3f6e60d9a827b24b987f8124d1345ef3912b70f7a3ae98db5af13de5f86c2ab2d395f57d3b4471c36028cd44a40a0e74573def6140d872f6feb2339fbfcac46940dbbd5b9d482cdea1f4985769575c5378e292ff3af8533681e0f07ccfda1aceac4c524ca1c9c8dea065c0ebdc3c588670832629dbff387d2ba52f77d847c37a291611f3b3f2ea63c333cfb16b2c7849b54252f1fd7c05c32264c7b0f19dc860a94b973d5e34af34aef67485106cb66fa75769a8064f7b91d72e1e65143efa7c6dd1cae25fb788a5ff4b84691ed8176c9fedf000bd95f5e06339eb6016debfab57a1dc125550fe5eb68c4a436249c72b2f60190046926dac886bea6ff8aee2255273d81af51563b17b4ab71e3c7640f9a4e6c60d7b7f5cd6eb1e2208e82f70f9882f4a12376f24cafdec317caad9b85dc1686016b8bcadbc85037e845666da302ca46a (by decide +kernel)))
         (merge
          (checked 75781 390 0x551f71b4978d622d4a20ca054c639a7241a8a2fd246e42e272787c7bab0cd4fb0d1036def6423c4198549a47befd871a2ba1c54b275d6fe92efa1aa1c465c678da71ad30503c885d2ca6f9a4a05378774c3de5c6109d3b0c6101a72ac5199673cd22543df92b440d666dd720462fa4b12740c7deec69d71d4a8c3a6e2b1b2ecd2bfdf6210b93c378998cbc6892ff69aedda429e557cabcea1ca8548e10b4109670f1b0771f3f7f62b868eb5140db9fb350eb9cd4824a320a4f34e75e81de5f62659d25b8505e96edfce4ab1a758464c7c0ade8f553093d1c00593bac04460f10fc8f647095c965084527182c770b8e6fd90125432fa3a2c85feeda5cb9249973a7a711ab2c073dd5944b33ddf56ad2a48554a34da27c97a2b733efe7c40ea437e8da359670f8fdaff5520d5148681c7e655283b0a05606543a06edea19e2b2251fe0195ba798ca4b92d0138d2d04b25f4894f8b0042799e40545de694f3ab1804403b9e6f12db88f873f43c83099ab5f4c8394e4d89279530bd40099cb2fb2fab4433242 (by decide +kernel))
          (checked 76171 391 0x777663a12597b5ef238b610dd83af4dcfde38b0b757d7469f511be90d7a66296d547300377e55b9d5da591024018d42749d345c9651d4750081e17062b0e1ca9377ae947b3a1f320be32c829affebd7c32c6fab19adff32cf613fcff08161b44e8ab8553b16a5bfac28146f1ca8ca80bb5d7c5816e76b84e993f529a7b449c4b6793a6c59ec831a3c264d84fe8a8fdf1d07c5f1d8bdf996bc428eccdc7eb151c4df142d9110e52bab34c918ac080c36742e6fbef29696befc2de1c5e1359d243fd4362d724e8c4db49618561e9ad869966ae0dd6ebc9f4d51a10bb598362ac703acca91b97077483585ebe987aff33540c9ebd7458a6efb6fc04c4e8f896349ae151882bc121ffec9e2ccfd9854eec972d450936c9f7b034965855dba0447dcd918b1d6691ec5f5ce36f18b969ac834b9c56f24dcdb1c2d670aee8286b21c9ecca92962fb293e95d1c4e3061edfb0b42ab3d5bcebd08375cfe1d6fc3d4e3f48424f30c5339a735f11ed158e59a41c48a31714626c098d55b1dbe15eb55629f801c1631a24af73364 (by decide +kernel))))
        (merge
         (merge
          (checked 76562 390 0x7d5606046f39bb98afb0dda3cd97ca7c4ad53c3c366cc8607cc1a93a996889f7a604ec3092a8e061331c2f7e1b731de740d9c163266b03884574cca4114931664aa81cce88f3ee50ed88e9c610290507d0bf639ff6860d59d5f8bc1876ffce41fe9af2abba9c7887d7d4c4f26f90f5a704fea6d1d89edc820fe97fbe6fb3bb9230a9461e3fa2a378d0fe251fad93fc68ad1cd604c590a054626d3c0113e52c90fadb75ad7958192793d64b20aa39bf61d33a02ab948ce9ee47e313965f0267fb1a6f96feeba0b154b651677cadb4e2939ce65ca9df23a05d952a284244a90cd5a6ca716631d50bef3ec5d5c7d201efe0855462978a77f8866d8ac7cc1b7f05c93dc8e63455347712f65cf11dfde1ab944e384b0fd6bbeff4431cd97928834ae0eb45940512a2c1e401e6e97854c62ba3eb2677676f38d5948988351bdd0d51ae295ecc351bbd6ce8a26af23a6cde2198cb1ebc049a9ec06156e54d1dfce15a867fcb9f76465af75f2bee5bdbb5e678d27dea54eabd6a4c957fdb4cc2a7c1afd74 (by decide +kernel))
          (checked 76952 391 0x5d58f8cd3af4a4fdbc9b9ff48835122c7c98ba76f4b7215d4338582b8ad4e433fefa86a5d6c8b6bf78064c65b35ce18801296cb75395ea055f6684428712ab0b2434d2fab1571ef304f7136d83c53f0f970405b24ec0c090a544689aec78c276474a22a185f2885b2ecae2c138e7750427af4cadc5ed83bdf45b66eb1bab1f119d67e1c0e590d0067284d3d7d926cfd702b64ce47b1854865853c49eadc698a98da1d9c2586e40d3db2665b19a031cd4f7b68f47b88038f979d9fa62a2f7becfc8217ce8361381248ef1b6c9d92cf6191c04ff4ffcdb169aad53c14754d90b55c97a8f658a21f695b0e17a2ede2d969e4d29f67899193b1eb270cfd5e6729150d9565899b4543ee62c857569f1392bbaf619281a5a3fe41f77a7b37ce5e912d8075aa053978a1ee3d882a562c6b4bfae2cdda69eb12b09ad226c9551064fdb82ac4c3531b956447b5ad0fee347554274fff449a4cee747134aeda14db80dec048d6c2e8927613f76e6e3f71a6a21e23944afa48066a12d587dcaa44 (by decide +kernel)))
         (merge
          (checked 77343 391 0xad67daf9337557d72fbd25d4058ec1e3d2fee914d1a6fbd5dee92bb9a30d6b94e44d5adaf1c29d36fe8423f98f0b7d1447c15fd68b0dc70e1cd46e24d9816e1080949544ceafdd58b64c7c963bf1d2ba856adf9d776b93984bd480b26a4eed17a481d1d03711f8196ba655303e6dc4367dde99072c74ce372e6004eac518ebf593396f36426f51a8eaee416b5a1f2f6b2d43daf0dce74876b6a832c55f5254446e6e4107bc77e123422eb09a80bf5c199e42a3e0fe330ad42f2da8b102b74dcc73fbff6edc124df41fb07763855ead23db11bcae5b431c33431377479f806944022186dabe19a968716d712b37644e57ee07b291358d2344a509f6c94b8cdc3a79605e11918c5e51d8691c25ea464c6492b010f8e11d3784be8819054197cadad16ddcbe23e754b1658bfe30518f619072e0a081b7384dd66a9657e9969f6074e4b21a8e90d54a27c652f0b29ab7d57b0e629577b6bef3668adce28af696291ce40e3bd367bb46bdc2 (by decide +kernel))
          (checked 77734 391 0x49e4a9c79b0a90d2fd885864cb074262560c24bae1532b59b7cb1347b433be3de87ba1b9f23170dafcea078ca4df6771a4e98d50daf61e3ba7e7f11733745ae73b594a8dafb62b3fede905a8dff61cc6cd703c3995ea3595242407cfbb1bf6df346f5a571a42e1c565fa7ffddd58ce7edacf6a0466e1ea571509ce80424bf669db19e330c691b43561b2fe06b5985cec1d979d45526753882701d9b17e411698aca7a9f14d416afef71299de86e09247884b47ef0c5f960e5783404856f7592c478b05d6722f244da7725cfdd50c1e8cca4b4a03e0e5ed0f78f770850fc19a6421c38fec19bccb28d94747dd0e3684534cb1b9cd7f70fa1040c4fc00d4c5b24102590ba6e13651b45f5fbb1afe1187c59b35bc7a99d6a24f5625fcb1e4289148952d5908e7fe6a9b42ad4e933ee09f1315fb437ea16df33fbe988e855909184ca69397768cfa1d67c8fcc5a63af8d88bccc26ac1d07e6a5977550e2f1877817cf9def9f61055b6c88eaba87066307216536bcf25fd7ce3bdae43ae4730f09f61c48b70ecd59ee067607d8cb472a284136 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 78125 390 0x308fc3d5792e9be96ae7ee240f3bb5bc118f81eaa6cbb655ed1617cfc0cefcb69eab96cb27744d40baf8c5229bedd16d43cde5f68a5bb676b14170a22ed2bf1ddeeb6c29fdb68c4e4e4dad4ef154b44336ff2459adb2eecaccfb0b48f8e1c1d388a0e1a4b587209180307454126d5599522f33571f3d4714fb60c54acf63055af87963f39a7202a163a23dae627340082d8145806c14282a4b531ef08645eede52633ca54a4798f29b97d0171abe4666d6e7efcdf8b3f012499aa5425886c2a45f9e999c4fe89ff6d291598ee23bae1de6c5d8dc49f9ce6a0c4e8c926092fae41d9f44e062ec22141833831bfaaeab5b1b311a6497ded34a237854f2673c1178b0f413295e2e10d5f1b1dc2388cf1d7bb1c50d79d58067f10265a099d154aae5a1d9afded9f7c4dd38a5fbc842bd09994e68e1aca9831d8011370326c968ca38b4da323e34a3b61d0a3fccd69cf72022280409a0372d5e1c4cf07398f5595948dac8f0e1b69018e89744a14674bf362547fae22c255afcd3 (by decide +kernel))
          (checked 78515 391 0x2683c8421a54879c7bef86264b972f6f1412623040ba95d7932cfe50e2328984ba8390db51faf32d47c904b914603d320ab59bf379163b96bc231b4bb6504501e8dc1987fb955086945fae97bd12d1ea98bbb52943e61e766c8849b05577cceda5a121d9dc8a76022d778b5e942963fe19a0b3773e0098cd8ac2d0ab220e7ecbb9665128546094b7e21ac8d4bcfd2417fe7d96b9dc41cb5584a28acaa9359caa0902c562278f608b0c93b619f7287a8f7dca4c7215fa7c245207641807bf787856198813e483b826cf22412c972ecddb0c6d9618554abaae346aefb56049a415cdf99984ac3cc7e8b06bf685ba4b1a4f4958c59a78e25a65aaa37d54ca6a78b509d647604a69792982d4474f38388e47579b2b1ec8b3150c5a04e8bd5da9361b7173690927a725328e17b3f7469f726e181173de4665a085913be99ef7e7a48ab09ea30fb190012d497ec8ff0c3709bd2600f6ab9b68f7d3b1d155dce808e68ae3a2d2e1ee84fb0574d0b1bef1f2237379e5b384de4544ba8313485894326cdcaae (by decide +kernel)))
         (merge
          (checked 78906 390 0xd4321a19eff5c48b0a381cb84a06a38b2f055bc71ff932953a133505eb9154b319106a9fa4ddccc5f79b8607e90d4a59ce233486d3bc80baccceca94241f5b1e6c3ac65e968d18eff37a4f4c41619c310e42520a68e5a88ad29ebd083cf958862598bb1f75517a23c6342034e8694fa4542bf61aaa2f523e00ccc7e1d9f3fff5154fafdd5c918ba4d099153bc8f397ca853c975080663f2a24c155a1d4b84b7036d7fae2c2f1d1e5db966e2fbe3a72a9abda26a1cea936a9dc528fe70f979029e1285707757b0c2fdfe5946619e9dc3e19605d5a488f98972cbcbe23d1899d862b67d1dda50d3f866bc15e3e2abc5511cc04ab37f6bf5ac28149aece047173bfe6756a42b91db97943c7e8d7a8428fe2b0332df8351ba636d60f317d642ab1e17dd49d142e9d454405e1aaaa53b683e1f57f0e4c66c287364c9af8e7c975f2718809bfe720f2f603eac4c1bf2bebdc50068f4b35715da7ee73a2298a701c84ebe84efbfad50e27af1dbfb20b1422abded64bf3c341ea0 (by decide +kernel))
          (checked 79296 391 0x67fb498f04342a0652c2dc565d437693bc8db26df5e9f33cca8b2791447ad4bb0b5699e099bcc95dd5fdb6cdd6430784562ffc291bd7a53b97182b09ec8d246b3ad8c2df62bfb06ea16d93a015343f120b78bca109387ab70c0ce77d3a7d16b196363cb7fce7f5ca8bbf345f3426d6bca813110eea320421be0cff8f8ef75e2fc9f77a9ebcaa7eff277066bcd5c347009f7197da0a0de866e5a0e50bc6f7383e659467a77e0c6737103dd98e39f94bb30a53dfb30c6f62d939666f9514e730e3466f2ab107b766d7ac840e4984f30facbf7ebd7185b5b26d741d80067cc689ea454202f3bdca91410c69a624c35137caccc1e220d49e6598fbb099c34d7e09e10434a2ebf23767d9bd2ff3c74afc4d15af7dcb23da5fa5d8aa34e4eb659ac7acb0e93afcf7890bce76a1aa976316fa3bbd0c8b2424521314d0e852f3b9286172843afa0811bd88542ebdf69d6cb09e188b7b5c8b17ae9d3fdb9f15abf53943cc45af94b7510c7eb0496ced004386 (by decide +kernel))))
        (merge
         (merge
          (checked 79687 390 0x6c3d34f893abd711aba638d33b07f459b79558bbad9d1a2e80f47b2b560a3dd84bd50d9cca2be979e598a75ccdc5ee92cfd9b0b8fc54025a1929aefb582649ccd9ed9de3006cddfc3528fa0e5dba40cd7e1b98166758a24be3d5240f236250b4d8390ab21c3ba8cfed9d86c034f8effb1192cf45c42a6700e9855c7c1d4b943d4cc4a3f6697f1e2db96e84f1c1fa958be361638cab131901d48583805a3f3ce807ad502b6912c9988e76f8b98f39c24812cfa0fa1a1289a22137593ca7915bde8c2518652ece52b9df1c77f8b519e8696d73c66f82204359b34f7d1cf2800e0f032a0886b5fc05f9bdbbfc83ff8efb2cbb1e9a544e036fc3c905865a941bd9122eb809eef813e605fd3c68c4b1bab9dd2b6f1369dfef99b3e52fbf98b59115c5322e0f2755650c8f4b1200724f8148a3d0ff57a6303262ccc524884218f6354524f130ec104a3190b9541cdb37e6b11160411d96befec148d314584aa3555ef0fb19b7a3f030e9238242a96c185681f1373df2e0273451da12df2482ee51173a1c4f4170a2ca82e0 (by decide +kernel))
          (checked 80077 391 0x361a3322083d948a2ca54bb2f215b18d991affc0bf88c2bad21771564fcda1e07243d9de146271d3137672a56f95c300675f098c89af3b2fc7bf6e436f11692ccabd3c1e96b70a96b7eed2466b06d432f1a0e2c2c6f8c6cf2212a3b31b9e2ea12311564c26bf45d02fa5df9d9399459bff4dfe111153c6c9510d1f39eb1276674096b14327e0f4507762a5b1feeef07361167968765077f515908564ef8fb4368f52639078954f8f69c33c2ebc10134cc3b2280b0c4dbf6a3c6cdd9173d4e60b330077e08ca50d7ee643b3c96f6ff793fd754b71cb7a8f50f2c0278697c3904f99f0caba7841924b7601a90f776952ebab2bb886bb68a1e0615e29d28bae4c61f09e90fb43acaecbf327b5ad74d6f9ee843c8003ddefb18b70ab7d123f26eca594cec9214794fccef187ee1c03accf2425697aa5d9c386724c1e66d2883063167e2ff90b10ade0e5744f379d929866331533b7b5e6583052879df1365125e8737a404b28bdde5281b3a713597caa78ee4c136902562fbda2 (by decide +kernel)))
         (merge
          (checked 80468 391 0x4ba35b54fb033a1cd751cb3e5b1cccc5eec45ddc93d0040133b1282ec439e340278c9edff52923e6ab2a86903bd44c10d8122405f1de7eddfc717e593a3669714e140c17b2a61602af2ed30f041ebee103de333530debbea88c405cab2894e00eead7981aa29ed641ff7a997a3abf25260ea98b65bcb6b3019c71080a6cac1aedf208a9d595e49605f3c573bd4795455913414493804efd1feb4a93ef9a9345b10488980392a774939dfedef7a62ab0f85f7ffb538859d7fa1959f698beb5295c46c4aca24372a79b06c40aa293230da71af0afeda7e59b2f8b3a7344898177a9629c1fc578e8975a7889e13c5cff94c1132d3634faa180afad74868b2c8af3ecea9b44efaff59fd77323538c67c96202fbb911e30b3aa6fd0135c9bfdb8a63e30e9884456ee27a66f205d8e82abdde94a5137573de11fb209123d2e315d3a777a6cbd2cc3f8a0245a12fb5a7e7e4faa961969b1080dc8f9618e4c818df899a4c22ca493d7e72c0974d1bcd4e0e059a86dcb63e4770f1f41d0 (by decide +kernel))
          (checked 80859 391 0x10e10a7bc338985fefafd1494746d755f503b763ba70e65eeff07ef635c806d5c8bcb4976023b2fe27064e8bad493de0d36ecf47d9c2105f0917948745a1e8f879353d33aa7f1d38c02d6f5fdcbd2aeccfa30cda94d834fef7377e3b6960a07b2dbb142c5f26de1487572890ea2d2e80a1d642053320fb1b3c241f691dfc14cc8bcb1f219c8cc41165c10a783f703dc7270e8b815a5a99f1137e3534a756e79c1909388cd7ba49ead823786d9d6f7353fcb565bef42e2c7f5ef689b1f7d08874682f7067c5e69bb8d44b52881fc7bd2d3f9104de7f30ba4760f39237d4cd4f61efe052107188b00a6cb621871e8a54b296fe9d2b5cfabd18c751fbaebff9b27942f2b1b2545b785cff0f17eaf6fbd33ba6570d2d95e0d7021c849b17b71b5c90a7e6a062c49b2373bd1188eded261113f4118d9ea2a00144135a70b9815c7386f886631af9d302f5199c5631dfd02bbdf43a84cd1953bc342d855b04a996dfbf4c90e541595cdd08191a69be374 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 81250 390 0x3036a869201886b7a0794834f544fb9f1a47e76aa85bee6651e1bad79dbd1f65062e5855f3d2f33895c070a205291fd41e932359145dff0174ea7d35b74211ed5d5e7bf055163fd4ea60cb04fa33b21381f1f648836b4fda185a6626959c8622723650488589090c5b8a561a46fce0eb71e5cd9403388ff4992e9105f20a392ddab902a0180267b7da0f9c937c75820cf18a431677b1d96af0d88a73ab0b956254b9fcb45c8f85af26ca9e33662b7cc8da2bd41a4f8ed724a84d224dad1c9839dcd94eb620f72e3182f1f1d1ccc149938e7b1e66dfe9a6046b7d456dc696e017c67cf8ae17fcdb1a2300db55930c8950c0b5819d833426daa417114321330c67c4d3928e278639c7bf99a3582ab9aa96d47c8192abebe19f4da9b36e14dedaaad3a8a2e0f247577a1b4c4ed57c0a9df181311149615d0f1b71921cb6c0e09f65c5d1a7cb081afb5472f08989b0399b7d0c7e2b5ceed83145b9538570be6029f70968ec520b0b6af84d32a0fe86730ea8c820b164cd8d4c3333 (by decide +kernel))
          (checked 81640 391 0x9f2cc19fb0d154eb426d8f88034d88f1cbb25abcfe68b532f21591ed4ca185417fb589d478d962680a2db8333bac495a3f0d6190981fec0eb4e11bbac94626c6b74ef26b54620cc3309cf5fcc2c91f7800656984bdbb864b16b6bfdb7c16470b0ad82f112e05cf3bddf06670a9de85444c69db6d7c74323bbb2948c4e30ae5d5aafccf12aa7d4e27bd0da23cc94b9fb041fb1bec5313aebce37ff146f9c47e25cbc21fb6e32bcae2e348d741ffc3b2735d622ac53d9ded8266cfae391a9d7afc88e7067a529390bb795b6ce301a79bdbcb17c62b3e53137a1d7f0f451754bf3b0d1c3fe4148929722195d1f212e085a86f198cfba46ffddf7cf54bc67cf1621adb2f8edcb12b39a5b56b9636d10fd06deee1f89f2867779fb433e3dc1905085d84aaacf93fabe03c79a7fe55f84646f0eed9c146c82941854eb11f886b431b185c8106a2f3dfddf6372b54a828e77f62d52abcebb393cd6a591aab5c87e5bb529986bedd6617918deb50b19ee37f04c9eeeb8cbddba0b167d6ae8a1c14c6b6d5e7b1062b2d0 (by decide +kernel)))
         (merge
          (checked 82031 390 0x195b6dd9f848092e1e0e55c66c862494820c1a1d0d43ec2839b3aa257db492baf54d29720bf94ff4590270c10da18972d04a8585904d6140a9e38f0c683b150e602ec9f0e1d7b584977d49a1be7f7ca545321c2a173edd506ad6679e72cfb99ad590a2a31b5a8ded96b28b144e3f45401e122ceb8dbaa044c8375126e26f86425e6aa9b80a491fe6fb1b33f1ddd102f5b53580c356645e563fb4f85a920bafe4b6a4765d74020691ed947876aaf06a5a585920c942ad1df2844317fadd6c38d9322b2c148e34dbedc449015b4e11a515c6ae389c16f8787393193d504b701d2c6b27d1e863e25470c52381fd7cb6088e021f0cf1f31011121c847c070d07e9f519476e4e505b07cd417c4bf5daf4fa57e9408ea11d4488ebf619eb5ba7ed84288e1060397077c69eeb367af3ba831d9c7ed432d540c851afd5f2a785310f055134dad62d6a77675ce5f0d123d3d41785dfd9aa6b33e5a1e107436a7afbd5b9fce38842aa2c5aafebc54ae8d5c18da9cb83cd0 (by decide +kernel))
          (checked 82421 391 0x754de1d868b6059547964011096e56df2966f51638bb9b4f6568fb52885f24444a5c44cfbdf9be12bfd329edd97d92baacae236bfb48a706fe23ea1900f8ef121d5fbf0a59c10357978436bdb439b1cc3cede492d7cd5e276d4fdcce43153ad3292629be7093db06870f2cfb2746553cb432c184af4b13975c3bc9cd3c78ad858f4b3c39afbfbfec47e31be29534410c482ce16dc542741483713ce6e04138b812db82bdb3f8c930c85e4b5cb5aab02a27fff08d4c772af0903a8945dc5d98daf79ab8068130f13f0be3f5fa9d4ec03bb103f0a6d178cff9466cde063e558d67fa00ad581499b9abeb4f4b03b5332e5531266709f3af24eb0dde47a7341a13dbe3389b639e3b9520ee3ba47b29f4d557de5bfb07b0de9c34cadc28008f9710d346868d2ad3d983df8d5ec2c7ed1860805d928d3f47d58f0736121c7f2f1915a3641ccaf89fde63dcfb2a49f2a18ce0024bbcb16f940e0d3e9d0032a611f589c9065d5935198c6bbdcf594e59a9bbae14b1aee4288ac311021643267857e89b930d809b (by decide +kernel))))
        (merge
         (merge
          (checked 82812 390 0xe9bc12c905a13362cef0569aa58a79c82ac3b348997005949a3184d57e02f83b33e71e3a5c7f3868cca2583a82e8679d28b959ab6910deac3a0f7843e5124bcebf8c68b48ab50c4f7f65890f8147c3cba5f837f24d5a45b31b7d8c72f2af64c7f97a9b443886ad6e9f6808ab36a73507fdef6388b19cdc3f74af1270d5204b6fb1b6e407a0cf7afcec47e9e2e76c444bf59672f88e2ea672a633181f2b28560afecac82d1c5a5a3d24c7f6a359508b17745d6c8aca880ac0ef581f387b645372ca1c70f42406e363950512f3eeec342925581c74ef22c54fe620ce37bca702b25d214da5f3be487d1531618a5c92dbe046ca3cabce61fe697a359327c8f8f323bff516e238f8f38af6ef81a4034a0ee312b02b3057d6a55e800353dd2dcf003ff1fc4b14446cc581298d65f4293c6e6ff86c469eac0ed5002d70b8ef7d648f95a12c3a04b32c6ea2eefcb4f694b8ced3d21be3e01b3f6e3ddafe901d608699a624cebcb39a9787d15626db6a0b6469a6965baa964cb062 (by decide +kernel))
          (checked 83202 391 0x9bfe8c5a5b6f25d4c7d664124a41b60f2b7d8972c842eff7663e15af23d46dbd234d9ca82178f20fcff5764b64d9a40982a961a40c35367260448e5a18389d1293f59bb1fadf65e335dce1850a429d412f6e5e526150bc150537e734705ced50de60ca3197d07c60217736f44a54357a6e26e24375d39c46d4769d4b1d243c33231a7092440929d18d8760c129189c342cf5238ed6ec73f62c565b6fc38f755566c49b61edd66ebc6d0b82b33616faf7fc4088d854b5b75d0c5108ef7c26b53a82e166a7e7642dd055976780bb748ddd618a364f83e7fb5f0dc09f13a4688009b3f5884a4a3315e410bb1573b5005ff11de73f195dc0652be30dd5359ef6fc0421f5dd31df2aa9f31e306b9260e73936cc3c9c530d78dd5c73fd877fda1dead531482fa825a1bb00a48129eed93fa62fe4a0a7e5935b5ab8d4edb66e3eec5720ef6846b7d5e867cfafea7385211975a33055fcf976a2004bdacb1bf1fa9eab77fc4c09352c9a786cd2c01ea293fa4923c2ae893580fca539 (by decide +kernel)))
         (merge
          (checked 83593 391 0x2df8565bac72f26b1ff35c8c4ad3a0e7f5e96477b16c952785fce9a41edf003d3c5fc6241ea8a6b064a4fba84405939e3c62db9b9c868df99b5bccae8eae5d8adc7eb2574daeaf34a3cd78553221fdd9b270ffe4fd8dc4a3907889a31e345208711a41d221239f0d47c2c28b48a1d1eadeb3ced7a7ced199e5affcedd7f5c31718729c1efb6906c188012f5441d16bbe0311ab56fc765f726135735408e62672156269a31197e97405ea9b77ac0a82749edea57cb5ef03f6e3c41eba9b77cd9cf9056ae3ef978528d1e3db27c963ea43bcefa688c1a06a242154e0d5b021e2e70d12410fd3b17c0317750329c157fc3f3b1eb1289642db53f2768dc0131b932505c4ca40ecb6a1455efdaf37c922426cf19de4a88fb4dc415152313b16bcb5fa979c3fbb29441d1b565df7b783674ec2a65f6b8a72afbd4fa6e1d4afb3a5d349b72cf1e5e0881a357d79446c1f421c45909eae9f15d8414b96b1f13c671e5849acba8471ded0b0a1d9e8eb1e43a7194339c128fd7d5459b1a7d187a2b47610a3fc3dacbcce0db7b4d33a33bf463a790ae320c28f0 (by decide +kernel))
          (checked 83984 391 0x6cf0d5b6161807f798e76880fee7953a5d20645920781b62a4c535c8d1cdb6eb259c93c7f8a31523c02577d58460059ecfd134fd581230370e433236d59155429c8fa0686bee482f17f6b2f1ee28ed215852fc8df23e222a8bfff6f1f56dc5b3ce1af4f3616f2eae2e97d1b31a09645dffdd3fb7d5cec3c9e8d72b49d026a2c64c2bff3d7160f60ff3139e490cbbfa6f9de7b46ef7b2b3f2197c3bc406627a1fc08b64dc45cd24e8aa2c4805a810372886562b5eb9d21ff98e346e2b87578be9bc676428155a8f8bccc251340e122ac2eb3d62d9c122322a5bcfe2590cbdfeba0c8714f3ee48558ae904bb68bc26660f5b98320b9d45f5997abef3b66c2c444202b33968c2aacdc32cb2b01595ddbdf4763e5c22bfdcfe58fbaf6e6ef55e8b226a78c544c0e5711e94118ca080cbb830cb1567bf97344f0d787ee8f937fc0fc04a7b450f18776d2306c8eb7dc95acc35a7c2325cdf39df2fbd433a6b6b6588c4fc2a69927181b3de4e9429b024a812d155f602f2eef32560 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 84375 390 0xba14dc8a30914bf7c1b8e9c7d49ca75f95ff6c99ceb1f72d2e1d865ac24d9f659dedb7289b8715082c5aae22a7e171ee5fdba103b53018fe573182fa02c3fd61073350b4e68423c1d0b5614f7ffc479ef7c76e25a429a1160830ca38e074884bb99305d47aafe0a9fd1ca74797cb4244fc36ca4150ba3461dc59d7ebfe3110d032e55b6ed6b707554c355dd78f301b74d2d54bf45062280f1ace3e8bfae628300c4648ef18ce89cdc3c35d2dd0ba16371745451da9a9640581c76d5dac8673842ac3364b489bdfa3250194378a0adf9d4030bdc9291254b8970185001b75522b1d58f2ab7d743021207894b28bcdfba5ca91ca4d63370fe3c0e88c91cad7e5ae95fe0994c0508b7b443313cc44af0948088721081b837932cf49dacb17d7530ed998ad7f70ed08497a61d4c38478a0962c05d9870e4f52adcf193ba565aa19610e7599ae64018c361ba4696ea3abf3ea1361cacd9d8a0b1dcbf28f2754d34e2772407cc3908d8dac5ba630268c73c1bb694d4a324a9e1d8db1613 (by decide +kernel))
          (checked 84765 391 0x412006a25aa7bab08010c763bf4c7c37a10f92ac1c34ae93a86759f888314907eba85425a4f4099741a296cdd790f4c2bceed29d87c8e63e66bd1f5bab65e083edfb69ea00cb20a4c1796e9087f59623973799a070917b43bc689d94c2b30223cc593c95b0a38fd271bce0235d006d8d1cb178f5c75c974981acee14f9b10f020326c8c8597b826808d87bad4b253d07609931fba1df44ad918fc0a40c3395a0f16dcad96b34b9fed3c31949480655ea5cc988e1917a5498ba372c8a919cc0c524d1b5e6e2cdddd295d4098993b874d1edc692376776ffbd6939d1699bf77b5381ea73d1ad456c529026edec86feee355402de72a9525a179ac2fa0f973868d7beb4d50fbba4185d99168cd9e35566debfa5dac98c5a9ff115aa15bf14ce233c287d60b0bbdc7804affdc9f43a39aef54327f1dae5f543072c4e71edcc755e6bab566a2fb35c9710b16bb83727a5d74e8acefaee41e9e23b68a77aa896f3de4c9f4466074dbda0976782b8003352f064401185b47862c31f7cdaacc941d642391 (by decide +kernel)))
         (merge
          (checked 85156 390 0x142502d1157c24ecfcefa01cfc25d569d283209420c3457aa99b999099feb6b4318fc172fb5250f81ddfc2e82134ec313674b89fb203b2dba77afa9b7fb3c3a4de26ffe6672d660e065c98b23c13cc8904c55e82962dd8b1cea47195530ce166cef568a1c14555a6f4fa425f6e371bde3342819580c95a3d03c6282ed0b6326fb67f2974536d7c0b7a988fee511b73b5db45137732d1c7e3fd55c351b8a50d0def22b9283dc216920091cf7ce16310a20f301518c13138ca85982287dba49674f00910178a20a02c4dfea8602177cde2d5b25dd1b613db5fb8680f005c6c33bf2f0e9b91ac674bbc8f51216c619ee097b1ca82f83cf492603bc8c93259e34f0eb15c449bb78855abf9d9ccbd38327b9aa321187964f5dbf9f93e4b2ea3aa2c3ab4964b0a04af68682c66d0424ffc965682c00774ebfdcb9caa94f58e6213d031891a527ad39fb5c8eda10c12e9eefb11649a1d659bde53878c57d89f894e48160cbd1148d3308641bf6fa3fd5fa8f78a72414f0 (by decide +kernel))
          (checked 85546 391 0x314dc81f1fb5eb7fa3f9f19279d69dd252935414c32bf573711b1228a0b1f905116c3c68dd65fa166e86514281d99d03f7d50fe03c42fa78f6207ea7ac7278e80af982612bc3c0bb9862642ee0a158af1c9a67618431c4c1bda97899b352521fefb3b9df7bd8046fab98c355faaa3b0303095b693eb900b02e7bf5c166f02fafcfdfc82a57a442c5728d81dd103da1b57862f5467e758627dce435e2c169f21ca43768c32dc6bbbccb84195d5ee62e14ff738ce62e087ebdbd63eb90ac2ad497892d37827b041adf87a37d65df2eb5a4cc704ea8134a8c6539336479271dfb4f70b4c2262ceec54897eec6d5abfd9e27afd508a42208e22cae64924d3ec04d14fd39fbf9ea17900223c68ef4b93dc8bfba0acfb39c7d2c278d11102c48d0ad5e3baf570b43ec3a89cba4c5fc566403f99b3f970ccca8c21efccb3c6e494ff7ba0d67406cea6280064018ba4628a6e83e37b69479322718b754fc51c646a332754c3d0e7087c44b6018d89adade80d9a4a581d617223c78e4a636b4cd55dcaf940bfa905a (by decide +kernel))))
        (merge
         (merge
          (checked 85937 390 0x967fd958cc959cf6ab448e26e9d7775d8973e1a4526d153a2718bdea3f1989baa4a0bf2b21bca8bd59e5f09762ce6c8a5712b14114aaa48210c19dfa46a2742969d33a1d67ef964fb724b1c4896978e84ce96224266743f0a238bcdab0c23d07b01c5176dd8aaaa76df5fad97825e5bf83c0d51d1d357669ee9a9e5778228c57f7a853df69762a990e4dbc787cbc78665bd03ef9728ca7abe2e296c4c51dd53c2b42241b74a86d437016bdd244b124504f9a36d8dd6da5e7066eb7ec0dbe02b2bc2791487d681e9fb976cb4613aee8fa392cd16bfdeace545dcd4f38857ba651f5c7c16a7ef60bf369cdeef166e9a9106360d83b73a77608cbaf99db2ec16fcc6d2b9393f9e3359f7e1d3541ac78768713329ad18a3054b10c4c38db37d6930b1c5526af91fe40505d926dfb524bb608897b89b91c1b162723c601d723ac864ee543ca0f90c37b13127f3b438378db6a36c825705635a74135ab82ecd8fe9c7ad984885535b1d8b96dc16f549aa2b969dafcf37cc10 (by decide +kernel))
          (checked 86327 391 0x2dcae953d4b791b72fed2bad7396588f85acc533ee9c05ea6535306edf174bc6070825c9df85cbc47666558b99c5823a850f9e5358c0e6e61127ad127d306e95cd048548114588f35beb892f7f729e9a553ea0a81766956d0603b3238054712d1bc99b6ed7138f87595eb42d973f5ab9199e0bce9a5e02eb84d5ccebc0827f59b9651b452eeca23a24f862d252e11ab60270f1178206017a9e908d164ad9398248dea6986593810e82c49b5500a05753b785c1984ff725fd76d4dbc21bf81bf31e280d1b88d57e388a91b61e36192e17896821da2aedce0115d2f3456876581cbab4f2ac48faa4df7dfa882da0be7a5d66072a79773edbee321fab71cf458565c4299f343489ea007ccb639234128a6cd4513b2e3942a551d2919b83b3488ccf9a750aa185623748dcdf9660481adcd4807d219cc2b9a250223566ba13fddd3e854d548efbf8c711db58c7d933968f9ee3b7a85d66322e83da9cedf79387fdf6e50195d62e1a3b5bc857b564e172d153e15bcaaa9aad700df1 (by decide +kernel)))
         (merge
          (checked 86718 391 0xcf44365ea6fa9cad52cade25fa2e7f5b1d0c54ea7b90a3d1c908cc2964075eba856e43e5b173e3d96b8e36c28015620788782640f89c5f7acdfadc97a42151fd90decf11146ea5e0eb845f6d18d30c3733d3ef6d96635f5902722f777e11661d9d6f57e55173931078549bd58bea7c859f74eb61764f1ccdbcb06bde4cd90a10246226420da42f1f258064fa9b82b082c73f9b00885e0ea3d89cae68e8f5f2e2b18c80f9a539cea530c3dfda9fff3d5186c49fceebf783a6343c7c81f0e9d1a45308274538134021358799feb80120a07affa4cf9be4e4e2b0b21bcff84d48800067d0e32f00883e3c615badea8d5c839488dc7d364911a57be2d0e562c0d0805b61a498cad704796a3de8c2a30660e4dc0bf9969dbc6e47f3ebf9a7393df0829b5b684b0547e26bd371dc0c973cc2bb329ffd824987a0e0aa4b275ba409f7fdc7d123a9854c2f78b92c0cea3856e844de0bd2c9cde033c6b4df7c69cad9dbdab2206598fc7edc8a56edfa843ba65e497a1f7231d4a5696045a5e840e2 (by decide +kernel))
          (checked 87109 391 0x9a7e3c43ad0430c407562b01851720ba7f2622cf1540c0f29512400de8b0b8c2da23faf67ccfe6dc50c36043de249d730e2d0386607c890ab599b421a7a294b61122f26bb69abda6bae190bcea8abf9a0ba36a218f16f93a880a6465bf2fdbbf45b38f27b10192adb2c341cf0d250aab3ca1ebc5e10b60931d97b8b2a9cb28b6ed5b8f842503aa471814f77e2ff55d798bf62a7b69c6dffb84af51e624739e93d70a9c475124fc3281bfef1a6357ce09e1d22168cd70f796534b7ca9c981ece0b63ec64839ae5557b42aee41ce48acc3b93e746393c7efd81a57f9c5042b889575c7ced26d32298ef3d81db88ae1a083a02d20e8346f6380fb55dcb66930dc94d98e9b82c4222594ec5519c0189f61ee90f84487e30b9a1b2b94871ac2a2055eb5748dc2443babb38d86825f4c89e0f9b650292bc5fa95226bec3b8c3ae4495a380fbbc3673c18ac8d556f173ff2e8b30cc35284da638206f87546e1ae7e39d8dfdc2349fadf9b30135d62fde728997fe4 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 87500 390 0x1ce83863dfdb11020e4a7e886b1f6171c8d4e0add974c998ae6678b1d968f0b368a4a354cf0ac68eae5aeee70df2df99f4bd6e49f79d182f4c48302c1a2615f55a57e5514a7a7027a2db5f53949575fb6cdf3e24a2d22925dd7dd6763c0b6539b1c034ecb4f91ae7e14e163f7fb8fb9d71b58c8de1b9ee36bdad0d9f8b7b5012960a9a4cb9bfdc93ad3bdc52c841553c6a339c91ac2c6d1f764170fb74732b7bb25034fc3f5a0a9f911c03746d3b4642eec7697f2da021680c70fbdb07a30acf0292e93bf72d91f43ead2672c843595933474811251cfa19db5f943d78c0899fb7035f2799f7a673a8dfbbe92ddf311c051583ccfc2668d3e8be8e47845d179975c1c80f00cef1e7b462d398f8302f18086bb135f838218ca8f0db60b820da57d0f74e72f7201e49c6a4047d03f73b90acc1fa112049674c5ae85a001079f581691c195f902fcfe26209a803a5ff429e470b5fd66786645460a6d24ff6fc71e36ca4868ae4fc4a4cfad385ef95c4b46cb4c127f900e0e24c5dc41f2c3ba4c8f2221b7e60 (by decide +kernel))
          (checked 87890 391 0x2747da6559de8e68615bedd47a6035292b1be39f6c119afe900a0fe0b09864581dbf0684df406d06211bbf519a9d9dfe43770efd57da1d14a270bfb75385d586a84f4d1bcfebc0deb151ea80f41377f57d64f7bd7dd209c0669442464044ffee31a184792a7eefc145a850b24cb87a49df2e65b38d8d94f556f77a6d9c374f942a3d2b2e1f402203af0c187d7e300e051260d9267cd1075cd33d696de2d28b5547bfcf35061c63293e505cca2f9740362a8ae448c14aba7292e6af7830deedc3d49335ebdfe27ccdc14223b69510f6fe37a915032a851428d3a0ee7b9bf006f0bab67925a3cc981c0fe466412f2e500875e4de3ccb133ce189e10e0a36c2e7bceee2713cdc3361bf4ff6d70cbf8533b3764ce7bd1a89bcb67859ec3d70943948fa5b53b370425a8f2cb2a698b2f0d401e03ad13fa3c87201cb3919fff217b97ac3dfd5987ff170654e3767982558c1e59f2bb9faa4edba7b45a199cdd487a0dd8b8ac55e997aebf6d716f15a725a8c6777eaf7632e1dc5f2c8d4e265e937687d76863d12 (by decide +kernel)))
         (merge
          (checked 88281 390 0x25fb6993b2c06fb587064248299ac142eed119e9c1a3f27ae129450920fdf3b520f81cb0ebf90437ac6f9264ee24c6cfaef89f845d52cc71259524646fbd5626df10503f2ff56c4f0735ba101401e8d5fd3b4a16fc13b3a4b89b0e66660e5652701b8827f3d7028cd6466db567f68d1137be98e174cee793627dbb6398417b37f3dcc2aed56afb0332c9ebab9b3581f38bc964b7a0cdf9a43e14ba5a327b5349d22a378ec1f4d7d40fb9059b8321b48134fdce3cd03a171aa6b6db5597da32d4b44a5504d96a262af45fc20cc4dd91be65382f9acac13ce5ad6506cbf8c62a5f262f157e329faec66ffe6a5750b9bf1878b93c843a723d5d9daf8f9efd4dc7cb738bc52af4a6f6b4504e715994c8ada3c4fcdd9dc6a932a985bdc9771673e8b415d45c1cd622031965f347adbbdfb4f8c4ef93ed4f930af5040cd8f142071e1e07a85d5e795fe2d616843fc469e77defbdab929cc6d9daed340ed2f64e552c475c4ad244c375b49d85021b46eca2e451083a8440b7365db8bb6b584a6ef686 (by decide +kernel))
          (checked 88671 391 0x4c08914710f291008985d26239ff5319e21d0706b6dec33ec738f0a936c604074341b67280f07962b758107440037da9e11ec85641cb274207cf62d7ec48f01833d56253c7d0d472905b23d5d81a12830416d12a463deb6934fec0b23d65b9a19e8a2462277c34fd0eab54374cbdd31b2cd876082f2ad5656d6218c1ca8f5bb9a5b1d2a51a4344411af047743a39e69a578ce048680b5dda5a2bbddf96410810b931b5b0aafaba62b254ee5a4f25911f223d6b44389bfacd283c4e8c2b40b29e51ef887e9d63b4b3d414ad65c617db363c81aa7fcf1858336630254de52f77533bf82b13720d47759c5ba8465c5988d582e15e7d8236d5ee5a6fb6423a591197f76fe12b5e4c126270746eab902abf2a0d0ade24c148c293170ac4a0856edc9592eb6dc629fa5e241777b1b4f5902bd0f07f80c778a698bff4eb3372e141f8c5db20015f3c3b7767d9282dff46d7472d76365ebfe6db9df212f2de3c419b9cdd6e6eca4d0813d58b186968c5cfdfffa388afcb635b9c5c2b52e29e81a6955e3b2e92 (by decide +kernel))))
        (merge
         (merge
          (checked 89062 390 0x355edbee2daa8cc75e4120708e3a515615f41e2f3de95227fc992aa11a4b099c97f037337b6a6720bcbe9b2da8e8bf4117dc6f3c919640f47ca886f1debae9cb28352d6e6e53986b7d5d2de9dba42aa4caf178ad601d920f6e90df1f85690131a2b569e89a832701af305ab723b196ba40f8e704c7acb1ffa28ce9f9cffdf96a3c64de9fba077dca867efdc0b2b72b1d9349c25a8860abd6018c56f3f6c5ebac8faaa172c9f4d8cc4247eddc25a517c2dc6777355e912bff02cbb43e5be0afa0802be7ee689098c0fdc7a00fc1c5b4232e63ea001ecabf0630a9a34fe9c93560f4ec1a7b6977cab29492ee1a8e39487c2475b0de8c7aa45d61f35583993f52e531d883ce9a0fcdf3cfed1af0e0e8a36ac1f8cbf5266b44b45cc0774079793808dbfa7080f5a3e7e433d6fafdad9257aff63e09968f730c8f45b29d1df2cf47b9115f40b2ee17781644b4b8c741bc4bacf7d4f303262aadad60aa9a41ab314510672b2a14d5f2faedbf8f20 (by decide +kernel))
          (checked 89452 391 0x162508f8e70f763dd0ab0de93b54931bbb90792a9757b3a287f5803b21ba9ef4e181c1952ee77133a0f50aac90e7905f1e3a311d42bea3d1287f80b6cdce6fe294fc576aab900abe04651522380e9663ceb7afa845f48f1bfdfb07851211a8a2f1700f1f78196c458d472cd6089fd88b924b4f7992ebcb64096910ef3c9b4dc18c4d885e53e2935ca7990e903132e4092a825d6d7faef536ee6e8a3025b4a544d61f60e1ca792df4b798814b61d2f796eb0cee78cf9d890ef498ec161fca8821f95212f5959248ff607a8083e91b6ca52cd1c828d2110b840ab4bf1794a19feb9a6129617fd6b062e9cd1d3fecd88bb9e369479911648899e59bffb9056a80cb363743baae13e7f8ee6fb53958e4236974f9d4d08b914ff29e0e6e5bfc5f61d65fe33fab1e46812b7290d9200317be7b8b1fdaf16dfae743c44a50449a7e01d8bd0506f0a5e21726d0eb8a70f2e0981b497b3c8a6433089d062ddc83a7924c6e793e63da85c79046f1d525f4ce30e21db5d14c7360 (by decide +kernel)))
         (merge
          (checked 89843 391 0x24d4679a224e0f89f953a3c6a2cf6cf287d7553295750aee716310626674655fadf0ec1933f6cb3c896d69b311e137a28a5166cb013556e569017fcee8d568027c00c48d6b12a609e275b0d75844d6396ffc5151b04ecafb616658f150ff51ec39bdd0ad1bfaac9c3ea131e6da92ab73e0a64316daea9a018fbb4bb16a93b1a7a9ca28e816dfccd83490b22fad3809eb737c98d855b0d8b72956dc6ba77bb66f64418f5d5404bfb490e16fbb090c51458434364d29544784081b58858df52b578cd2a1e23b8c6ddfee6419d5f50bafc3b2953113de75da03a667d6b7786c74c3d9e946c4993138d23db0ad251fefb2680f7a377bd54710a1fa33738922a81e352c7037b3ceb3e370a42b1ebff8756054a3b7179d1ba268880c33e842ddbb52ab1a3f3d9eda03977d1a1ac9814ab5e4dc02b9c87845ca75d12813d9d930bd49b56ff68797bef5e840cb5347551ffbb5ea5be83bcc53a630a88a325cf9c793f2e596be79cb0f5862d5cae0c2d34eeb5fbd6024875e1af3000 (by decide +kernel))
          (checked 90234 391 0x2a7b66d3a32acdaf57fb24fdb433f640d0103def01903266b918eb1cfdc5977bc99b92a95ba23b69700a927243cdc2536bbe789e9d24399ac766bfd691f9147096fd2c07257610256a699ba1f1d186360fc4a32b0e5265bf3485d04c48ec723e060511f0bcbe0a12c02210a778e9620dbb8f0e7c2cae00ef327d61889bbe6ab2c591e279490adcb4abd690354fbba8f79a16311ac4ad3ee3cd9135d3e8ddba5d11dc21cf405f7afad3ec1a35ecb4698aad673ba8f59d5a8c90f33a6008f72fd80cdd84b2aacd6d6d6a0876620961b2d8cfafeab8e172ed80bf38ab6ade1a8cf2909d5c9fadd84f85524208be2105cb98404c7d6f89b28c3ddddaa3ad1430ac3cd79f38c34075bd2360d28cac46b0251e203ec350dec79eb46c4ddb0565998e798e1102632cb8714d3ebdc76f822dc317d8f0f3d4651e00f00ea02537fd98b400a7b190d973b2a43f7d61d9388404dcdf2427a3e628eae3b9e40ece3dcf417656224ae855908bb5d396af80bd9221dfea1cb216413f42e91e70958a458f806264f1d80e10 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 90625 390 0x244738ecb0ec5b1d983ba90ad7d9a5c5d8adbe6497046f4eefa978bcb9351f1fc3c995ff55c9bcef5d0aa8e0ed2fc1778e64dc087e391b2034a8d7fd8ae904bf4fa7210b73382037d2f14cdfe02a62770ce112d337d76bd174cc6cb163c6ef3314bcb1521e817a2b7acaa22b9555f8c7595c72e0cdef811ac62dd895a1273c0c392acd3ea3816012e39fba4c73e5758c33da2df1ad51476b333ecee00d1ab5e34e0b76d8e930b437a0aec1710bcffe52c5b3ff65e834a9f1653dd15c60578f218b454cd8324f212bf152ddc64a9bf826203cc46a68eb9b1ca3598ecd7ba6d33f8f5666bb276c4db0464404c5d8f266e6c70f9cebf5abecf31b73242d7deed3cd028ea350e847881000c7c067094de0699836aa57959b52a0c513aa61c91ce66975e82ad47a64198175300eb4819c8df2748a16c636a046e06c755571eac014f182c507339ba73c968bdd822a2a645db7f242ae76d9184110c94861f9de525114e2eaa2e34c84ca9c20ddd077cc4183d5b52f4920e52d444 (by decide +kernel))
          (checked 91015 391 0x630bcd476b473ed13a99d08c7028c70420207686bba8fdecfb639b1c0aa7956cd74a0f273aa5720521e7e9a52d0a8e2cae59f95e98ba92b994d8aa8cf046a3fe8b362b8786016e94aed414cd1fd35cce04195bcdaa77605babcf2c8d39e838eee257f16bb9720ce3bb3426293d58476f0106d59475f6829c8a4aef2dfcd88fd7e08130e1b8aef9241b0c1a113de89c3e7bcf4a979d4beba11fe4af3273182ab09e0610efae2322b6b58fd5bfaebb2c2e56ce4aaabfc651dba9fa00e86d9887c13ec7ce41995b7054edf87ee485455ddc73976ff0371e9d607deb195d99b4678ee83deb5c10797da3a8a9cc2ada82573d01d4d8194b0f2e5d730ed2f0f92952f6d4d87ec564ee6e52ae44949988a1ac8f865c13ce172f0254189322c6b0f42f1374140f46a0d2a21b10884446c6454445ca5963da561a39a54076f420fb2caaf9c7c55bb5c2fa6a4a5f0d36bbe32b84768fdbaf7093a8f531b53232e05261488ba36cf959bc69a05feaf4b25a552b717340e011e13a3751b42af957e86d2d1eb33 (by decide +kernel)))
         (merge
          (checked 91406 390 0x64a80e3ef4c06951a1f1aa06fe8bd585e368fe2423ae9f364b151e7501e3f43ad0c41d65600538961afcae724c979417fa48a2f464fff08e0de726445940fd05835ea9e741b8f9005839879f6249c784ce63976de7ba81e5808a0ec658bc9c2f9d83cfbb60b96d3700d0d7bae9c508738b31e347678ddaf9235b6b4936589277fe997abd82de09215366e0b770a21f4b16b2063a444a7499ba17fdf206900c6d62f9e8fb99e8003b984311a3fc832742099c55e8c9e5b98548236985962b9ec0ba724e9022ccdcba4e3c0ae664ff13ecb6ddea4de3a6d92b3aa0153fd22d7b1638bc72f044d32ae1ab1c925143ac22b794c34edaf8cca270ae4b5e7d81fc7209b6eaae06fdb09a14f5f20b38fa36d31ec50ac593923c9a6cd223901662dcfb56d549a8507988b5b4d4c85761b81df8d145d1b77d97f09fbda4da8e3d09b640efdad3879d490b7143b459d7c2f3a32d14bc5a1b92216c0d34ac12d06c1d65a4247e3ad29386b31cca9c76fc468098b3ae9fdbddbd091 (by decide +kernel))
          (checked 91796 391 0x3fe8ee47b6e7e2f0b6d42660a8fe8d023fc650406bf52de0e8e3f9bad5aca756374b84794b16d2e42d23d79e92ef157d312b9b6a9623dc3f7e0a4fed0348647bb606b5b4d9892106de33c402afb092e3481baece05f8f2c61984e5a663d4faf9b7ce16634ace8fce4d65efdb727f700cd5a89cf6a168f39cc20fc7b593ee3dde990364b9353cb4eb50cd697e215f01feff23df041f28f084320ea3d24e39a4d0f4880b67cf3e03ecf1cb158d45b69f208505ee6d7e2c493b5a0cd129bc9e85b355d5b26e080ced4bb519457d8cfef65cac26fdaef72c17c0115a57f7bcbd860785e07e0bd533c1973d71d085fce38c00d4414a4e9c60d04e963fdab466ff21a101dbf6226a9554193dfd567b0e7ebfea27f7718798cb8a3e8a8380371dca216beb29f9ad1c1f07acef56277c42fb08c38f5e83e7f1102671374bef82c1fefb4f98bccc3d1c7c120de40995e775d5ef9aa10e18b89f1bbc8923898516df6eb8fe0cf059421ccfbed6efbbd2c433bfaf3bf05474b99bed4e777f9e5024904f (by decide +kernel))))
        (merge
         (merge
          (checked 92187 390 0x1c9a3545352594390150f4bad9e75a19db1384cd2db2d3110f60282d0d1483dd2afb4e2bbc678a1237eb0bc12d0e641c27954f123265d033c06e0c1c667438abdf5204c1a9850600feead6c99685f9082f46a2b522437b0526d41b43a41651e5627bc096ea74adc3bfacf61b78411223e499bea57eaeba208a7de0bbe6c60728fa9f494ace2f2f95c1503f0847be60a3cf96975b69a5bed311801a07ff4036b69ed1c83635ce4481574fa43bb0bb6f4d0d15c93b2337bf2d0e4dfe94c92b638b699a4be65e0c1b1ca475e7c71c5c78794fcc41ce8f7cc17a3d44a25cb8f4754ddaf0eec6454d86f201d66b7214e585f3570d2b50a04a33523cf272347f57f7056d56bf782f4c603881c572115d7b0ee7df1ced4cf475122eb51eb5c21c26014f83890813eff8383018b03f8557b4ec29061f93930d0352ab2f875cd7c36a04e8ce85071f1479bbb61ed1461f6dde073527d8f395024644c4eab2e468188d9953f6c2041e2d0d498093533f244f10568829ab9c2390 (by decide +kernel))
          (checked 92577 391 0x3db6c5b22a9cb9ad60b0813414fcd6b3828ca81c24038ca74b4d833bb55f9a04a13f1e8e7b690494e636d6397613ca4dd7df7aba9ef235f7301e967cef01a6cf8c52ce9e72e3c89dc5e8a3ff590e115ac5e40526a1368da5c2d0af41f12ce4e068a1781bf056c204a90159c75261abf9ab3ba3a7633cf19c25bd2d7bd6639551fb11ee861f7f992a82fb75b55816a9b8266567f6e3735d01eb2d0d49a250d38e857ef3d120f49568f3cfc4ff63de20fecd212a220d2e8bb5552daee4851680c61c0587f844fb050d14c54cbe5d5f2b543c803664cdab598841082ac013f2b292432860bc6dcc15cd5b9150893a6ae0b4c46ef39b0992861f56aad94180228deb427550e962587f19f7d539590864d2652e76cb8d041f58bb4c3d15943398ab4d54444ec883db621874ca16d64238d544be83e9cd4c4463801c259960bc5eed4259c0db0b16dc810835fe4a29350143b8a530106d70dee32196ffa215cf5f8da65be434958f376b47ddad82a42ad6ada7e76f945262 (by decide +kernel)))
         (merge
          (checked 92968 391 0x6a82d08a5a07d1b00c13c4417da6d93be119e33fbee104ace40997088cd19dea2cdfc7ec3f1e726ad9723c8f1419e6637a52d5f876aaa08cafc90032d18ee18bcc3f4b09de7296c71bfbf00fb65fc3ed6eb9c5d8902ffe609380b5b2b940d60bd752ee515bac9280823c1113e2e92b1021d62bcbde2dfb177bc3003e732f061601280873f49d3dfddb1a1285ecb5ddcb20ed56e36f7314c6d714049924459f0041012b2054ca9182c623a7b41a67f71942b06ae1181fce12620627b8ef44873128faa8e7959664c3d88d850984449f7289da7db30f638897a5f744d76cc07a959dc9ba3443363cea7f06c2627426953799728ec1e2be18929c2bd6db939cdd8cae9708857a6747d4e7601bd893dca412bb408da89900e599a684887ad349ce90556f1acced021bf2671c6f8ace4c38db2123cea1f52296fada0a6c7ba4888a2f1bac9c174eb13b8baad6efc99e59d364fc513967c851b13fa7fc70b44500d0be9cb227957e65b3e54773e7a775891bf71d94de8db4dbe8dc121d6673596dd03ac40 (by decide +kernel))
          (checked 93359 391 0x188644f3e777b6ed5dba2fc59ba1244bfb55a040c6b63ceb053e874689a6ca664662e1da678472b56f5e910190362b32ca059441faa12974535c599b0827fe3cd8d1f8c444a4e212037b58a33ec28d5bf865103602efbda42941e98c5b5d692d9540560af8478cb8ec62f8e6990246b5137a97aa58b10a4ae1097a736b9158ce686d72c7cc0aeed1253453f4cec0d5c0ada92db664a55c992d140ade9e119998af40596509bdbd1b9051d7b0d8185ad2caa9aa289184b797573e9b184b59a9d652ace5dbf582c4f87b15650d3ac827814482fa0f24b39b98802943b9cd9764c4e5dc65134e8f2d178392e409c0a148827115786a708fe257c01f528e57ccc5af472286f7187eb38e420beed4fce2ee8319ea6a3e5c5d4c80204c94d4e669d3307bc032ec81f2c0eae5b23ea9e391f24c1f3e927abfca71af654d020e912bed3be07935b768381d0a22286525020d6b31dff4e950dbdf0f715c893177769c4d0c6c2881c2d7cd513f9dde7f9573a141783554fd4060 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 93750 390 0x5aa3b96f3a59360ec35f6c567bada197a60e1c5a55bcbfd789cdf6b2b17223c4f96cc15127889aaa9a4053defea11e3427cea14f332410205eb8996deca3911a96f924ee56c436b365bb3178e5ae61d62908f9152329d5f52ab51d4f794c825561aaf65d70bb8f03e48bf4a417063eed34d0c2a7af2474307ffa4ba2fa8ed73f633065a8ee61057c9b6c246087fb09d65762e8275ceb672df30c3f57d00fe58ddbeac539b5c6cb68be4c1a7e12956f119e3ffebaea30ec7f93ef8b6e5ad3dbd302b41b246d6858f8d1b592c00fc74fcfc03923bf7930b195070d7d2a6117988332c513fc3a4bcbbbe56899a9082feb62c9d42913d3cd61ae374fd3a456b8c889bad39c36b37a705df8c58e53372541dd9be6ca4f4bc69155d46bb925893f5df88a356a8c35ab1734879c9dcbf8cafea3b302fa40d67eeda9d39459d3b4d151893fb93e17949562b22d4a77a700ef6c5e635c89e0010bbe151df2cfe05849a17969836b5e00d66dc4de6ed654d44257815ffd086a0e6bdc481688e223bed721adbd76f7767283760f54802e5c9bb0a33 (by decide +kernel))
          (checked 94140 391 0x1d4293b5ac95c04489ec47c75d44bd6144d606f4dfa54665040ac7e1b0596d22510a821d3f9af04ae4ba5365271b25ce29ec1c1445fdd8f58c885935c468a4a5aaeab664250c771a9991e5364d1e64405b9df22cc7bc2e6758087d22cc576827a228d80283e15bff559a5ca2e961bf0bd5beb80b3adf84062253519e4fa93a1269ce196028e402b5521a75d86e0b55cd7f821937b7ff54a20892287c3eb43aee52af50b1480938e55dd5b4f8c1be871c74f2793d2f1a7867933222d59e11f9e998f4557cc9d20d8e62826ec23834dfb56ab2486c6cd4f264fd9af76c5c3eb1d7036edf10f8dfabb017ddbb9292aec8d81f3b7a238b88e2813535101aa151e1f37593dc3b70b7642a13b12626961fae969ddeeb1913e3a22f94415c168142853bc910d86ef6080bcf4dca800b9fd96f978837fb5a12ce1d0065f4fa93615f4cd98142cab781319c1665723a10754016db983db1453966e998d2890341699bc1dc119cf3eb77f4e1de8f961d94429d43e750f6c7b0ff2c1415b002312f82571a53bf1bf5fe90c6ecd372952 (by decide +kernel)))
         (merge
          (checked 94531 390 0x10fb983282ad100e333c625fbeec2f7dc4fea124d5ef2df68ab327c54b4fb69ebb000e8cde6a33c8ababbeffa2978aef7c9c4cac94a3f19316ec20027b62d6f7a75a6363302233a094c1057699ed81a5d9b2c574a754a2d60df7b60193f79e43b8ace35b239af8158e479228f1587539e62b259c1f5517e8db30e78b6112f784ba4f4e7d6984ddbc52ccd5931267cb0cddcb02b25dbf87794c41cd5958bd4a3660477cca53ba6393ccca73f7032a17e822c58ac5fe9bacd8fd426b50546ddbbdffca0e9ef67354eee45c8267e843eb4d5c95f33d424cfd030c7d641d21ff90ec0b152587301cc2daa060290b6e4a382d08af4645b58bc6e3ccb9fb8128e2359207ec67ebffd6b35e54191abfccd984b6b29383d4ebd8871186882f896a74fa6d6146bafc8e52447d9c9a70b2adda03532bff8887e63b9a5725c7bf68942021869fcadbbd7e03ac67c85a5f0e74f22f9b1229731b7916b3306ca316220fa592b5f811eaac28d5acc1733b11a74b4d4 (by decide +kernel))
          (checked 94921 391 0xab5deff316c7f6085a45dce8b43ffe73e3898de5a414a5a632e0300e34f54d70e9a67c1d54bc58eaeb8b46766c86728864d8a01ce7895f9f041d781c4fa343f75855e7529f532bc462ab50abfd764c6e10573f65acb3768be5d47b0a17f01444d3b04c853f73955c2d8ce3369f2233951c2cb4afbe1b69e2efb52604e7e7cfa3255f3122b98047efc958ee81496842d0a3510dd5885bf878c16fd30afd673598dc947663707ca56286dfff2f8d9cdf89761eeba0f8785f91f90b79bbdc5fbe82d99f95ef8e9e036b7d78036775542e4184bd73a3aaae2f210cd31c23c2fe98c3352107bb2fe4e3a36f9b48ea7f0f0a846942f9214b3db53bc0bad1a9e9232fbb80d0c5849247d99be98b71623946594ac9dc7ef35a96b30238d1c0e24492374cc597254f26214058412aa239a049849895184d8c9338f8f43d41309b18a66ea0cf40c9bbe08f8ebeeab9736181240b08521818037db921e0d890f78cdbae31e3b32bff3e81583a3c64733555a37cc7e8c2ee48e3c3b1fcb4f4dd4ed40735e0ff55628123da9ea4 (by decide +kernel))))
        (merge
         (merge
          (checked 95312 390 0x7946a813e8820784371f97598a3b9fd892376bdef696dcaac459e08cbe229ebc98c01c92a9b62062bd686cf313c4b5d492237770eeb82434c8c28cd8242ad43fd75aac71096425dd45b971c76d8d4048aba9d52dc0af21c4aebce525532f61361b3d7252862365eebfe2093a2066628a00ff0791d1ad66ac1e67ba85b5e334de8f4810913f16e128fc4928e432019e40e6109d1368b939cffbd7a29d0525a3a94c7d0585c2dee602ba620b0afb57a59ca6fad57efd0c43b3b3830e6ae509f9faf29b9189fd7122f29e7cb664a5e0eb3b4eed221240c92c2cb652984290da9e64a82a6cb4cccdf3b10eedfb86ed8730b39497a5109c5776a51494ce453cfdb9275797e2380548a546b1ba15504b36ee3d68cc5698a9f53bf2bfb6df9a9dfe7a2fcaa2cf983801210aa2719ffb837e415b2d480c6046ae3bc70c3669937d3cf5f598a193a776fccea873d807cb1fbb0a04e4df7c943c6d0ff51226b1fdc2ef9fd472adc4afeb474860 (by decide +kernel))
          (checked 95702 391 0xf9206e6fb673fac7530d723358b68ff8b86f3d688840401f61523a2926ee11c9ed860f01a9fbffca2c720dc2269c83a35b957d1f262b4350db6079bc73c8225663e9bbc85f00a6080b29f0034040994c312af575f411249b7272b64a6245f31c4a8775662f69f6951f576cf9e0a0b1b0c22b897f279ab9593a3375e782b2890afe0353551237b70afe51bce55baba7fea8ba5f181c75cb4ca4369062ac3607b66bf3fd1f4bece4a791f7cc1f944d03b59ac42317c4e8ab820bbdbb23c7d477d431f53d698f6caad8fb08e1504ff21458898f75c2ae76d41e34186a560b3e9988aeb292ac1180282004b5dd0377bbe92415204c63237e9a32af4a79e3a677504bdaa7f5969d21f559e21f2910661c46618fadbca2ac8776e85223709ba17a92556cbc968f3831041c5ad6aa85e60a7fcf372fb3ff2248e6220ef888238e042f726e303e3981439812cec78bdc85702124f45066e3a3efa1ffe0bf4f297f916d0c105c4df85475801e16a61ecbb54d301c83f24ff7753b7427c3192af0f311423831 (by decide +kernel)))
         (merge
          (checked 96093 391 0x18511283eb0f80a05a6f4f10a26349492e7ad9786fd94620303cf1796c0eaf0f87f09620e9665fabc51fd4ee4449f0efcfc89be06d68a7aede38a1f7108d080a14af5870513d3bd2f172d6a1f1b9f6ae7cb24884523ada75c37b0dd8b31d891cdeb63f7f142f41d2d0d877f2a1ad8aab2e97e61d78f6aad03eab72e7839249dc8e4e0c1bf58de21d7c69c542709034aed310ab1ef732c04bbd68a207ab427dc0019912370011acfd4665e0a7fe78cb204f70f93cc58df2321bec9795ca0a331a17a040ccbcfc72d357b52e88fe0d47bfecad95679aee36a808741318f8a82437f37c8ab17ecf4b9ef9c138229f19576908d9aa9f75cb2237580d06e41d086b76c9ec483732a2a221807153f0eb0ffe939cd90788dfe4e20a6f7133341a9fdfd52360de8f20f8b04f0e1a12667ef671be056b598d705d4dc97209886cf7a3873709a8f6282534ce0653e948a65023878f6b5975d085a096d6267b40ca60148cf17233356f7db87d0a5e7eb7 (by decide +kernel))
          (checked 96484 391 0x614d174b1a58d2fe80fef024b77d386319cf01c2cb96fcc54b6313bffb501509b263e4b066e69cc464441074f37c00eecc0d9c8a24dd006a8535d1ddb195cd35434e711b193d969a45076c55a3984fd11a8bff792f1ec7e0cd80f95e4f2e8f4f46a67516f898103dd39012498b25c9206755034c2b3a1bd86845fd75cd6b4ccd4e2ea6bae2dd25001327310f326e84bf0835ca1653e4c065374e36f2cf9135ff81a925af2ea53a76327a8658288cbbfc53a76a1a1e06df072de783b83f73fdb73693b92a4fee4aceb1fad3f31352bba0622295ec0fa46bf5b0a158e37bdb10e3d0a8176476455cf98db220b368623ee52e4fe2143cde241bcc50fd64eef158b728002bb3516978cb6c1ca2a98b584ec7b626c77d4e8ddfa67c04aae709cadffeaaedd74645a3827197c74c19ad9d3e5ec9f486ca5d4dba35da5ef556a7c149556ad9b2e75e11baef102a064b2a3e66b875e1a5bf235937e9e9a410b2ddd6c28ae37e9b6f72422def0a0d8325e0b16dca65112357cf680ea83ced0ab9988b8778a6c88fde73370b1154c3489a5d729cf426 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 96875 390 0x101da8b3c8c2ab48832649cf7e446777b9b2a079390747d3c8110d6b25feb828845a11004a6f21a5c55d7f25a684b3e4bebcfbacca47cec9689e55ed4cc294d3691f952c78a9a779a77158596de5524446bba57746f5e5aa04b2dd5f8e6f17bbe0f2bae814f88684154c674f4533a9d531df59a411ce6bd44f315c580e25fc7aadd8519926cf23eebf7b8470d930c8041cafe1d36f0648da295a1af2e77071f9e8ffbeba69a2d0a9748324481bb8de02238d77eb3b6cc46dfdb5928688cbccf93c464208f881c5915c4451ad2a8a39cd8e8d422f4894e986f02b4eeb5796f622bd93406c9b418dd2cecc7f749fce56093988e98924965a837f3ae255959639c787f22f94f21d1fdeec4e805db27690c6e17832d0c32a2fdf38d397d2860b6355df6b08e90e6a59fd31ee09f09582e77a4a17ecde77b31e23ad7d6c1b4eb63e0d824f58b806d3b5f68ff7a996c246bd668cc9bf3ee26d9b2ff52fed96a861a2cb1487439d858abf92824ec0dab956def3e01a68b92c0 (by decide +kernel))
          (checked 97265 391 0x32aee791ad8ace45901c2e5131a197cd3c3dcd78a0c8ad2339ef9d1fd90eb0d027c70f5079df71fabed9c3d8340624c16e3c6a3379c3766457a7670a579fe6e301a435e610e33c087354f2de07fcfe6814752db45065eab63f16fc048ada1252054b576724359fbff3023593e37563f7635c4aa7332f0b6aacc5a5377e89f1332a8240428768cc8daec25ce09b4f52d12a8ef7a3ed83bb71618d085a8e2b5dd7f576dedb08bff729ed733531a327eb884179c162db9c98ac779e66dbc17ed59350ec2f4e6b4bd678f8fecddeadd90308c7975561fc3155da45aabf884aaabe562cdc08f907dfb74be632e3460ceab2f7cd7f9ffe13b111276b9a9625d6c1e16a9519a10dab2aa5bf7a694b7aa93880ea78969fb96005f4e49ac989689aecb7f41f33a2bc58191586ad5e227337d2df3262020795da1bb77f2c022a650cd7f1cf1e7ceb49ca8119fa4f9462a937593a70046404a87c9fd86fa8912d6083c71a287dc662bf7ccef78fd0eca7e1d85703da7f31047ac7c28c9de40851b1d10bd1f0e36445ebc3ab4a0de0 (by decide +kernel)))
         (merge
          (checked 97656 390 0x6f6d9f10d2160a9071ff36b67650741c0916d3920b24d4408596b1f1507d227a749c354f9490679805fe04c8d11cef6d1a24d043fcb3be7dc42c8da8e4e682a8b3b0dc4feffd1fc00b932938557ac6219b4251e59729d6837d3c1e62ba535bb77f528515a3d476739f6b0d464415f581b164f1995fa5f0357ff662a6c59149df517bafc292ac05d585dd04c0414383fdb83b0a8b1f6ffdbf2493252c0004e4ecc20799a471036c5e3375a28c34fcc5dd8ee1833677e341ed6260cf674850d6f4fa4ddf6ccbf38e29775a597172cbf0ec192bdeb911056129aed36f03766951d9cc953c0bb99c3ccd5013617a929f2b35f6166b84ffdf015d7ea8268fcb71c6167b6079b87472a273b23202e6a5291eb0949d436a4e7f6a350d4b10d50e9b4dd31964dbb0c7dbf2f4ff01cbfe286f7abe0a0fd754d328d7d5d2c1c84a6aa61b90f75ed58628724a302b51ce10c7280712c9e999d334bf4e8c67557fca82250bef42baf9fe5af17eca3a68ad792d3cf21f4787c290 (by decide +kernel))
          (checked 98046 391 0x7a9eea1e18fcb99fe7fafaa5cb96231cd1bddd740cf62607d051d0578aa369ea35e1d41baa8f70e7ff021edf3ce14dfb34054c6b773c7e0d49df8171a7d231f6a0eef65016076461ac2cc6be66afd90c039bbddb4bf8bc2a52fbcc6d31a2f86a80023f16d6ca168ecb71554c259452a121ec85318ee9d3e068b6bfd5055c62ae8cd2b79e6d600553d86a3b3fcb1f897caa997b8bbf9234533c0e907238040661dfaa859d9a1fcbf8bc26eb5328ab3c12d2b772ce9811cd865a9ecadbc09531eba5e8e520595fe30b465a817ca67819babdba6b093e10d93b2488f2440b9af8621cbd9b3950dd591e47e7b6a1ad094038f2cbcd652b5c4228a0592afde344d280d7d83aacd30431b441aaa612a0ea3ab2d41f7299afe4b97831205b9bf26781a9346199c82203ba3a93be6d322d9655fe56e3be244f78bb1ebcb34d3ef42d37982bacc3f1fe60006a5a6a84e35c73c0c97c2fff976751681e7db03976e58b7fce60e7cb9cdbaea0e36dcb80a90daa76a1af24bd198ff (by decide +kernel))))
        (merge
         (merge
          (checked 98437 390 0xeaa0f5ac912cac12fd64f96ccb65fcec2d3a01ae1c22d619e701f329f14386416cb119f9eb1e038066ebd2a54bc342db4aaf0104ff2ffaa19931ec13cfc94845043345510fd2df5dedc2ac6ee3badf4d5df5817acfb4272d67a1593db53f66965d8e5cc02be20aa45fe90e86c7d36ad852d794506b62fa0c70135910c9128530bf2ffd3ff75f64c42ebdc79dc44737d72d578356e41dbd1e3238cf170570bad9e1f983a664362ce4f27a0bdf5430ea7c8b7fac244a93e393433ea9e8f48be2f2c4d30dedd6698308d79688cacb46243fba86c2d6c8eee010765633d8b8749698dcd504190d59cc791f0e31b3731ceeb91c9aff10dff28d53f88c8569d2d162961f0bed8e5e29a90441467de9580c4ec19b4f3ddad260e101453531fb8125e531411ac1befcad036f4b20a41dfeae6612b431477b68a7010d9aa90fc51b2dc0b04a9b624c62471a315ea617149eab71ebac2b61c86ac027d461ca7579f828dabbc0aae79c475d73e6bc3bb0dff7730e63693c0e9c5ee89ae93fef2a7203a0aeb8a0847a0f2 (by decide +kernel))
          (checked 98827 391 0x94c8759b77584dca42599ab53933c397dd67d1444cef6817fb6a2bffe5f07c4c9655fb867d877731912cca2aa40e28a9861eca0a388fd1b90f361163875eae0f3fa6be437416d420f7e4718e422b2eea638050b03b8dbe21a6a9779ba297fb999e76834028ee6804a54248815f051e936c7674c1171514a0a79dcd0e49dd90f4b4fd1eafe5e50ba521527585c8cede0542c7deba510443109904f2bae5515a92774f01aac624f59aacf12d4ec15e70a1fff151650c054242505a3c75e841eb57b791fbbe8e09fe0b8a0aec63543fe0c6a0a214fd78bf6b2955787a8616fe3d94a4e7f85d808feed6eac12b8aa55589f32edc6766f8f5cfa9bd1c98d65b13cf8cf3bc0e9ef62dbace84e80eff3916acda768b015e6aae91ae75bd4a87975ad5a76b387c8fb629c5dc33be86393b346ce608a4f3781d85f202eedab1343acb95518026b7a985d4e8dd813def686fe613f49487e9784dc18f3e2a8ee409a8fd7ac171d51519748eb23b21dad699245b31230 (by decide +kernel)))
         (merge
          (checked 99218 391 0x3a88d14ebe594a783ec48351f01e5d075a5b7858efe410ed8bfb758e6f5a8d11412dce925ec8880b4675185ed6f583b2c02e7d9b66a3c7b384e4e666a7f13fbb606ff9a5b2feb421c8d96200c539d03fac4ab5f8a11b0f47b26b79d1c3cebc73deee2f1c57321529cfdd5a198d80abbf978b14aff46126aad8b8c50419481c7eefd1a4516fdd330427e51e0badfd3501be0be9f7cfcf18abf1aa51e619b27c2d8f2ec7a5e1c5426da597b3c709345781c428977922cb468ef77f4c77d1099c44b06e8e90c3f766d12edad1f47e98b01364bbf568df562c15d6c8d2c7085bfbb7c86eb6324e2ae92fefea9015fa3eb6a79aa8a92409a238de606f9c7bc39fc3d25539729aa1cf2e627fdf255781ae6531c6a3fda4af99921fe61d7715c12ee96785f0c62862b687db5a07114ecef3f349f5b135f19ddb50633533b480cc9b6a524cbe7c81a9d480f5e544ec285feef89f04b9f8e9312edd1d7321339d92bfc5656163413a1135d6f4c572dcd83c8afae218040d9211325faa0036a18fbc1f1f02b0011ba3c10 (by decide +kernel))
          (checked 99609 391 0x26cbf1f69244deaf0621f693ffaf33b056bed0c7dd71211c2443e46596f2ee00ee41cc5c230f57da5cbd2e68c28470b13b19a4bd7aad325e93c1999100eee7f669e39e59c8fe63333ec3e0c8246643ccd7c1265a86a02dbd12439eaa00fed0df366eeb66559b55ed980f72bf022d61d7a4afef24513a7984cd49c06d9cf4ec793fd360f15d580281709072ff8546f19d3bccf1c5f3ab2eea402df02dec1b1ba3dcaf9d1bd1ce9fe6ddbd8eeac0e5142397ceb28cda52ac2b1852960d4641e74f6dccd363b39deca5ad0b9581103a1f9f1f92cb1abd1131e50699989fbd9109fa55889031b8ba00b7d78a31710eece2406355fb681b4305ffbad15d3ddc17df29f1fb1a624168798fb2dd92b16f9c81c8a39666616dff1b013f8fd2889fa7a4ed7996b9bd1991903a06ff2c10683a670f76d46bb580f7f51feaff1bdbb5aa8946863e643603e7a9f83868e2d093ae755b8cd76cd89526533d795680ae1b4620eb28fdee49517234627833574aaa3162d423e82941131d4679e8b0 (by decide +kernel))))))))))
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 100000 390 0xbd3ba27c26eb1b6cae54e92e56bafcd99ef48b12db6b3f8a16eae0ec4f3ca2f8c797be1e7db4ad2c6421b5e8302194fe044c429519b418352db629a08bf3ed1d035e17d4f8572814e0e32e78e48105d86461f665ccc0aed624ea71b45cea549558d3f131bda749eab82b017c4aa67ed5fc81b4c5174c49320684ce43a3ad3f5b8cb55d15c705df5d943104fdb606aa7092b91d59181328a5098eec2cbf54b763f32cc0e77126c4faf394eefab77225a92e9800f07a964b3d04290acebf251b6b023e7da098799c66c474914ef1f4bd5ca730b193490e63ca4c943e6dfc3673cb05ee18622fc1a251b8b56c39da7ec9ddd3dfa0d305b9e6cfb30c4d6ce36d9f6cb8fce7ae9df0ac20f861e5417dfa45df828f24a6ed5344f1e21358a0d5af1d4f5d08921101cf45db3cbac65607446c82a4e7cd092114dd7a5884b80bb8d9514fad159ca6355f290c87934624abcd549c3ea9bbce33b150820340eaac88b05bfe03b2219e35e21485dea2fe99317f278beb05924da24f738595ffe56c754241c3c7d6460dae50137732c3804f31c2 (by decide +kernel))
          (checked 100390 391 0x36dc8f69dc4e8f0fd20de3b915edeeb2cc60d61ee9e30cb3043dfed950625afca4b79c07a63d8fee4e2fe4d62c8f1c1a1882c9e18bb23e0924a73eb79d7185cb8a44022300ddd49e1c1a60732c13aed4f8ae1f0d7e002ccb12049730c576941dee0d5b2ba83eaf6e9aa52ff7ea0211fe30c39fa6314ea4ed8c2ad25e4cab3eb9e52b07f57b2b337e7e69aecf0f9e697c7ec341ed8fcb62ea30f00a6334416b4cebeac91b01480cfbe3fd28a7f5401e7c8c43823a3b0b1e510a31dc1835ec7d7f02a48ee6b5ecbb0dafbcbe1c0aea4ba86f695be6a57fc76eb5193583380d5e0772a932d36e41a313cf236d8b13c8596c9bf4241ddb559df84fa2afaab0d2be5942bf2ec754ccf9ccc3a7aedcea0e1d18d2ad209fdf66cf7af8609ec86663661dcbd8e8af048775819679988c33cb009813b16fc038809ee73a2f6704af2e6ea6a79be46a9977aabcb7b2524d93de078786f7f350679d57b2ec3ad22f72973b793a41a4ace77a96382124fa17e77663a4f03f708c79ccfbb37 (by decide +kernel)))
         (merge
          (checked 100781 390 0xc13c3afe9e5015fc88cf9b4998643a48a15e24b36eda5b0506f87ec98e5523d4b47c8e013ddd467ce2662f0299da9ad6ace0d326b2fae9c8a07f02847b995f1e4717b0a55d6bed9de2e5669e39d7b5b7a10e143346208d3d2e70635698d462ae49b275d99e1da792591ca5f5c85d0b408898a3b8ed56724010abb930b6e1bb687d73dccfb933d421bff236548be5c10acdf4d685708bf3790900e1d3fee96394577c2bb5a5de5d2066253032253949ae7b3e86fbe5760273de74a1c29ff2b3c159266d099fda5aed3ce69e00f3c41beef7a81721c1ef949f5153d9152b094bd7a79487251012203e61b4d8de19e6e57f3da145d5971414974c3b806bff26aa2ade067c11cb70f0725beec3d3ebe00e0caadfc58efb818725a44952f77429fb28de4d41ee40cc1f2c81f1197cdea69596d3e3ad64c741fa09f81eab7f46c9d5db5003ba7386e7d364d35d238814087f52587506a25f9a5c324f1a28e6d78fdc786eb4335e18b4b098cb7b7adb07b231b44c1a82c25bb738017637b256bc2308b949f76a2dc0834299ef7ad10164 (by decide +kernel))
          (checked 101171 391 0x28e035c0d64ff3d0c76927831769c58c13834b1b123c57de1b539146993bcc20ffabdea14e59bdf3b64eea48c4bccd0ffafb752d6e0a8598e30c1acbe73173ccb53f9fc8834463d6e53d2a13eee0bea0744d57e8242fd8e532a7885158a53babebfc9217ad95b9abbabcc004c0afec29975a5afaa8bb87ebdd44dd471e9d9364e0085c26c2aacc76a185fa55bb9cfd24b6d5b9241d7e41fbedcefeaf5d6390c63dc4e92d5d9d6d8ce88a910691da3ec15c94355ddddb623280c30e69a35dd9bbfa90fb09f575c2387b0544d81b82885f93814baac93357051a466de40a3ddf6eea17df19f3736d75a7c32d91967431724cde2d757a09b015dce80955226c24703d9700f8ac7e303763d30efadeb97f54ec0f641e1d6e0c047d98097e21437b3572952d7cd355f318a3ad733e9942905457c87474b028895dcb0fa2f4c7343717b18390a6ddedf60dc96e940bf4c8652f2d0142a6e543044ec51e64eb84698f3e04648d5ec0f87c56c255a4b54c93513e513fecc826bad6fd5f208d5dffa21e5cdaa601725f5556f46f83cf218ea5d1 (by decide +kernel))))
        (merge
         (merge
          (checked 101562 390 0x66effcf70cd12db8060ca6830c968a00f78e912beec383d617af0db3a8e6caf4221b07d4359a3acf908a61cd71dacaeef69d3145465f3a755e493ab8cbe8652e1aec294470218a7fa3dacd5115ba68a48fcbf27af21aa96604333730aefe2ca3b0c52792381992b46f47294a927b48d04e6b13e73c0cb712c063d02fd2e23cd9d15ba74235f1c8aaf2dfad97824170b67f5c2312bdcc7eb2f711370fddd7432c73c557e091c3769038c9bc10e2d940c71112fad8690e68b1887eaa56a65789ce7dcf568075f63da7525a744e066f7048b82ca6b81eec0b2b93271acad7dd354672e3d52073a49274b77eb604eeeca7c2e87d97c0f3c45d1b32fdd44dfb057958063292c9a480b6ee266c5624be63208ff12464b3c41ce59b0efdae4f5fc2e5dca8efa25625ccc10ac8d0a88176eb6587b12d27d5af6b0dff033f7a64d08afefe8f681bf505736c436c07f6f76591369b2b19220d2d8686e31b25ce052342e399e918f4a97d184d4a54fe6c6ad779da274424bb1b42e7638e6e08 (by decide +kernel))
          (checked 101952 391 0x25543c2c0ad2300d5c479c8944dc1def03e99ba6039ea90ea9984f33ad8a571a9c6b4753cfb4e8503ed7654d6b89b8a280fedb693d8b3dbdd7ff3c93d0086b879a994c2b5e203263bac1965dff00127aa01b93890ccfb6343c34992cc5ef80a2712a04f4f616284a46431bb1dd8aee6838664976cf8b98c39432a268ff0e1294e1b44f35345843dcada3fdde7e2653b203c6c9f50f08307e5665687b01350ec25c03c0de9b25843178b8f9bc846289efff17c7c5806ec43a6a2bacd34b0f44adf59f28f2ca20ebaad89a6f96956fb809e2eabc56e30d922ce430a11900a752c02abd85b256951cdd8729ab5c422a23458982dd48e3553fdb9b6ceb39921c9193d360151c849c6da9829633a107b9db33632d1e4edd0627cf96540d4e83c4dd861c7d55e55889bae01f78189872c85f2bd106466e49ae3cd08d39520110147a13af5124acf190e8555aad2c977bc5f856a4cc58c0933bb44639fa9e821458098e7da6e2d4af40d8910cbb093264ae878018fd7fcb75770c405f4f3670c2ab4 (by decide +kernel)))
         (merge
          (checked 102343 391 0x17d30d14e15c5482d519255da19df1b8e3136cb9aca6848b0a96de7cf5075416948cb14f9c3905ee0bde46abacc3e52d8225174e132b06a9319df4936a16f2e217ed25d17d4728a69ddfa7570982bfcde404d443093fd2b6137bbede7cda3ea2cc835878361b33e34fe84fd480697e726705119e31ba8c5341f06c3c207e8aad89726e5fdfb5b0c7781d8d4577e09457aab3d55551c40b66f4d9bbaedeb14d418e3914730efc7877dcfecc401f916a258844cf98b9f5b0dd5ace8c868f367d2055e5d90ba19d5eb33b616c8af1b0f8ed4fd5992aa18abada315c6d87b5d0101d13724660cd9fd682d7630d528efb6b698c84518c9e2755921c91cc2da99d53e10673d5fbd8f25f6ec99a8291e9d0142f189eef4e2548baba5f78c2b53314d4d54aff5808140a7178bab968cdb0da23d4dd6e578ab5de8b20c0e70776d16d3ea340d99fe2ebbe9f8b430fcb39453164df329067e09f2f03a1630141cd38e26f0e4e0a862bc0cff7475ad432716e42ffe0acb4bc73c10081f211c89a2368948ce05e63a2607c5f60 (by decide +kernel))
          (checked 102734 391 0x234257df5eb44429875097cda0f7714ba2419346db722167f0344e25403c2de13a4aedf56839b07a88331593e77c87262f3c791f695e164eb1d8f55e80d88df837525a1d26143ab32b6604384b39c17eb19017aa297f6c9ec984d2928cdfc8f6cea0d1fb258f8f5ff02a7ad185774fc7e495b2b172d56cb9347f2793ee4771b549c5c5a4e4f984d69cf5ce8e3274157528e94551b6b990de3ff0d78b051b5eb7f7a4c03bdfac6ebbc550348f08cb4e576cdfc85eb442ac1dcc537c8e77fc6eb0c19c16da582ef4c71eea030e49404b746f94d1a2eb64cecb5a41c1795972a541269a469574eebbf4aa267b97d9b8dfccf65d31a7261d2bdc9122f1239732145a186feba2b37377aeb79f3a38a09fb3011332c537fd07c72e9c44ccc859d77f746807fb0bd57ee112f3f514abaca9d0a9ba2dc2446110ed4164e7665334571dfa8d79a861db4c17086a2425188d8e03383022ab2ce9736fe43f549505ef2c23ee8a1d465c62f3b8f45a2c6f216c6d42aebc342ea3c4f4870ff916c7d54e40054eb0d3ed06ed80d50c601d84b21c1783fb3020821e277f80db2544f0cdf11e2194 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 103125 390 0x1adbee47ebc21bf8d165bac04fe60568d86e812248239209cdb9c8bb9e3fa7367d23284bfa43935ed6dcdee48f6399fd4e82137a11480a6276d78e2de1340371aadc38c1ef634df87c4716ea1027f8524e6f9d24c32631f93fa303a0c5d830c3cefe7c1722020ce90fe55010058291e8ece54387a73a2283c8c693caab45cbc607dcf920198087f7f0a6fe28517c046fc279ad03988e568e34e5fd67fa228b0a90cc2d755f969346b8f567d8c596d885074bc100071022cd13659745481685a2462f6d9835cb9c38f55fa21d878cfcc8ac7963d6f089fa0403594a8741c453bb002d7b3f82f77a9198b8f29c3735220aa86a5114f61bb2da5017dd2e8af9fe9578e1e5a170dd238bccebc088c16f5cbec3ea0e898cbed7764e7f89b512b4e5caafacc886b567116228325a8a3718db61055656dbb2cfae8ede61d0e5dfd95a650e6298e9933b494395d89af765a3509be3cf3b002f7ff7807cce3a0519fce6e51f51b8e0da77108fb452853b6e83a8b07d0ad5b5646216a415c6d6eeda027761f9e5fceea5504ed16b2b34cb9883945e21c596399f7bd1688c9d0 (by decide +kernel))
          (checked 103515 391 0x2f2da73b672148fe17b6f0398d2397ab3d51f9e202cb17b1440a44a1650eb1703c797a81d8fb3508b387cee5e36dfca2d771b0e1f315b0a7a73a547e4b5e6da88bb8a6b35395708ff5310da6e5883e01a65325043001e5d071f9128af738f75d92bbe280c2c16f467527a05702beaf212572b93b4cab70d163e503f4129d87b5235abad9f9f7e8298e2c2127f69c5cfd8d04b357baac2e56bd7d66c5b24e2a2765a65863219b9504a56adf2b754efc1ce67425ee40cf9cce0f161dcf3a2e4c5116c5f5147f803f85366507625a9207b10c993ff13d838118c7f28eaa606c9cb0ce3833f909c7972536f236f6405cbe83888b811ca388585b7192112ab9fc9a998de685b898757d7f9025138eb6f1b783844d55e567b1351206680a053e08316d66eeddc883e6c404ad17f41a10acac0f33516beb7cf961bdf887a0c63cf3706de1559ba36d18c1e704a5c40d593b457fe9a629fb15b29eedc10411acf4cb40b29fea29afaaedb137df31f0c09cb34f43741800812ab3ca5c48ae0c11ec5bc926e0cedee553c5308e00 (by decide +kernel)))
         (merge
          (checked 103906 390 0x9485c1255774ba073eb26c33b287c1678a62a21de67785d161d12376ffa3b3e8cf8ff0060962938f4bb4c972e3d9c974c2f5f637462734935c4bfb16c787c0bba0017aa729901c98955c05447e10ee47871e687215ccb1f06c4ef6bbca39bbccd65735212809bc43b79bbdc20acaeb12d374e5f3d3ecfad9e35a6d9ac9e27b40378c977cf715628a3c1e1fa877293b0bcada8dc3827ce8a39c9872bd2d01f06869acfe02f7f149bc3db9ffd9d3465a15675f11971ce63c323332f322a6d67489a453c08512ac90449335531877f3b6b0fff182816f699d9dc98c82194e0fa90760743b552583b662a71537a92e27759f806230ae09c2f54ca530b54dd65355b23369d3807155325726aad9fdc29e074ce59ecb456eb2242bb73aad705de31ca8774d4c4b8b5846bbb3a56182811b58516044eb779bdf7f237b3220fd97b28bc4a7c9e00a256a45371c4b36e2b9cb9e437315424cf8d16644f2e5633c857abccf0488156000351f7a3388e5e596d71410dbbe6bae300a444deb8395d80aa076c8a9b0842 (by decide +kernel))
          (checked 104296 391 0x807a5f730865a28e7cf13bf708fb14c82d6133220d739c707fdefa2da5650f31ecb45755c3634095c851faefedb673dee268e468cc5b19dd41b8939eb074f240e872d4f6401ca4f14fdb4cecdeae91f2cda4bd82f32de7cdc251570b50f0d5d2c8eb8593b09968d7310554a2861ed8b8564b90be1a5633a125c99b62378e159ee3944a3f51309c4d84ffaa5d82fad03f219f59481ea0c1be83cde7045447a056cff53acd6cff0ae1db50851287c1fba43baa646b1ecec5245f40d3149ae162aad502b14441e8144e9f5441e12320c9e433d137ada0d7ffa22ceea372edcf2c068ee16b29f8762d86b2e7b26639b00ba0f47636b7925ac3096cdef69061d7affb69e64675e65bb7fe35aad2fe6087fd2c4c48e44a811ae108f90ad54b0ce27a8eaea9e9cc9d577453745e688efbe2f132f25ab89d40869320ea5f3ea0e4c4dcb221103b1bc2769ec7c1968951146e2cf0b87d74a8edd18db90d64f9a096783f3994e0493a29d6fcad1009d6c35d03dcabfc6416a64192b3e9f20f7231117a253f2bc0dec (by decide +kernel))))
        (merge
         (merge
          (checked 104687 390 0x6dbe43f0254540a84d8e391c62ffaf12e34e94ddb819f30b27c3da3a5984bf96f8e786157ccb7b6b6aa105fc2dbba554a9c8f19508f304c37b02578b275d5756c8ea874dfaa2ab9009f3f62e8d9fb6cddbdd03bd266338db72944ebb18fdee621f778135d554eed62b83acb0b2f4f9d981411fd09c2748927d65449a09933e356905881c4daca587f82f876a15a762b2ac8c194b0b4302218bac55d5897d811e6f3d9ad63343265b1f378d696c699b99d2f9a55827ad2611bc7484782b691634dbeb54307b193a82b13d5cdaa1490b35866f18dc9b1f5dcb9ebcd1b73f27828ef4f77e7ba4c025db54a52c97c014499db95c9ca8ad4ca99ef8bd45f4d5dcb6d3e8c5b79c242183bb385792e1a3ccfc4f4c70a22700cb5b85f1521b734b74cd6ed02622ec7269dab617b1d12a606f5e021571d150ed3e51163c37c199551e12958348899e0db91e03463bb28ec9e98ebb975f4bef7ebe4c7254fb264bb409114b4cd07beea976afc2653e7ddd4d9502f87d6182cfabc882fffa4ead4707d8845573c432efb21f165532bce33 (by decide +kernel))
          (checked 105077 391 0x30eb6eb6f6c4975e37ad6ce62e2cd0ec614416a5cc910c760ebc55f21d2615d0c821593498e72778374862119e99fec21ce99b96bf7b4d7956b6af652a4bc36b35a1a060ea46f15598753be20ca988733d0eb1831f19f940559b5d16740a3f8ade0cae6ca0b4ab389277ee1651d7d0351695036f25e78e9a78ee728588bd74995a3d84645d6b5ea6fa453ebb6a2859e27987563b60799de577eda4b59ae920de55c832566a61b8e053e1aecae457de5899951098758a3833215a3f6b44b299984aef723178eaa6050cde904fc98c4667ede0ad9f26da8d1d0ef773f5fc72f0708d9c950d5e9ed40b90509ed90988cc06d574357e677df811988a42b4783cf23a9b95b9dd1d1b96c00f9fc4efa46b2260bf36df3782190fc54fd49ad6184ed654ae5f16bef04ef0f44dd24e435b784d1a56435d699f7ea39e3e5dd09992494ebd0fe5e396adcbdac83379a4b547bae927957fb2e95a94d4ab53a725b589517a74198f752a6b66d5f15cec35b0b3daa3233a0a34df4f56246ddf4827889afce576b9518c535c2770b506c801a0a92062 (by decide +kernel)))
         (merge
          (checked 105468 391 0x1edc6516cc9446b40f5ee952cae97076911e084a959316a6e672851b2c5eb0b4323b5de67838a0ae764c2f51220b6e1ad1ca92c5b2f681a45aef3f94ece4e0b7cbae0bd922e2dd6d1779639126e6a6719fae69617968569dc09b8b26e6f9084fc7e43051b6a107a988b87c42fc1893996e28980eae3181f36643320ee4143e721efe9bbd0ecc7d2aa55b4c45f7cdcd965e068bf677c0838a4ba542fab4ede3d16cf71a00990c4c07867b98d81f91af22c69b913e72404cace927dbd18321281808757af3a1a1cd03a31e22c425df051258da2daefb82859da12de985d71e9fe1f82f65ec53ddd1947eb9b52d54dbd4618ead0233c4db6821e03f4610a0dc9fc70675a187f8778a1d77c927e9aa2108d20edc8adc31329b70de3e1b3f2e498cdfa82d68a0b49ad1cefff220039e7d14fedd10075947ce6f60ef083a8166f0a4807c2a7d1b2b999a5307fd665191c4e0719847818a6df92ee9e4cd6f7015f0e6da70cba99de331314ecaa88c716f456d5ae98b619db80c94b63d2 (by decide +kernel))
          (checked 105859 391 0x15d97b8cc5a48ca17d9686d8170bb0b42a65a25c64ce0525b321c48fdceda8f1336ef88e0c6537021bc642cf97bdd8ad14029369f1f59030e613ef31944c2b799c8de6cc4be4a6ce552dab9a4ab8bde24825a3fd2a9969fd6b558d49c64b6b556d021b06d1c8e078ab29fe80d2d9c6b3dfc30b857613fea55c0c44f40400b10bffabccedcb46d26282e05563ea9b77f843459865af443bda1246598ac49fdcc157bd7fea3c77c6286b01bb249a1846a3080a91a9ea3dc8031fa15c65a85d0b66806d234b18d2e5210d33fcbc3855f20370f47dc49aa055d7cac820945eb50959a90fc6e8a4daa7ca14c9d5887b3c3abd68c2717a983293a74ef4a123495f7579eeb604535e0847c2b503e0ebe264a1748d5e6701f2e7dfc8653920fc1dc2156c18da434914793f2bd74ec4e000678d5c1f53c0f1982062be6713a2f4487683325826ad187081722b0932dc34c669bc61dae0fdae3f080f877632ea1dcac667b5fea1d15e8ace6730b2be15edf78b9ab31662666c729f856ae682c8ccb70e2e0ba3fc795da892bb6aefe827a166daf6 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 106250 390 0xd039362722175cf2138b7e15c4ede3655f1510d9967bebd9b9240ccb5014a7605b9e18e6f5d7df3af8da55ca1500b59dd71bed5385d5a6b9018e69dd2419ff4e0684fc4e2eca413ebfeb7cf4b7bc9ac55efe7e14713b33b9ecf699a7c6638bce5e47fd3dd54c15ae7e0d8f186e7b7fd3931435640dcd658b4f934c1d062aa928ccd5278280b6aa3013a160637bdceffc83b3b77fdf9e0df146d50e6b983063f97f92366d1fa5fd7573fd7bea8fcbd561fb317d82cbdfa0be726e49171b2c696b2ebde75c555a84d57073ee8657928d0df684755adee05122b2e396f2eba1b7be8e77c500cbe3ada08e0bddc58c8801d6b3bdeaa1f75595eaea9d97b3a9071994469e723b2e51f2a3356ec2dbda0cfc7009a9518fb5c6e0959a761919a2b5e2b0ed2a680ff4ca3473616ff578fd0240afd78a41395b0cf63b28cf6e43865926e172ca67c187d7c8b7f8f140c2f8dc2ea60a9a509058ded83bf8a89521b6e55c9dbf4e8270c81611e517a8de152bb72f1cfbf18fd71436ba0af49ba2939ab6d94a5f5518136cac000 (by decide +kernel))
          (checked 106640 391 0x2e0bbfa098343d7572c540ffa9a70e47e586facdcc88d794baeea778a916108b320e52226454f4abddcb16e2d5e0a0cc6a42dc5aba328d75cabc69661c149dacb5e7441f2491982a7b683f03f041124866d1334bdc5e00a421b52089976276760e65c85af2f556b07b4bd47ac555efb14cada5e7eef296b0b2a95324fa170682dc973e26a420ab3b9dfbbe7e5af8f9c7c220d64673a8f1396243167d9c87888a92b0daf044f031da5806065d0bb9bef6d8ccadda4831f52f3384cd9b575e5ab59b19fa0a55f34663bafe5e3c700ac7bd3d5ef17fe159e8317f41afd821778dfc746f0887cea7b024903e8112418801e3e030041024e384d4deb3ba3a17dc7eed1e3c16e2c0935bd4a41012872b5fc76cf404262f5501b9f977f757e25ba119c5c56cebb105b687d03f6266e8671f6aec654e17c515ab56e10bf6da0bccf14c4da9ce08a058aaf1fda55f2742d82d7c0d94f7e7441fe853dc1a9cfc4fc912b4c6acc0dd4f89502d2a5293c5071f5a30832a741434f12148f15b513929ff0763fb922264df67c6170 (by decide +kernel)))
         (merge
          (checked 107031 390 0x5d3ec312bec4d2d5015fe77c019332cc1abae5f9d291bffdf32baa495750c30b5b22129fbdc02f7e5d6a526ab2cfcf228d0ad65466edcb587ccdf4e37b6ce5bc2683cc31abcc7e5db30ea51b4a691006e61a8a42b451188dbe2eba0773bbadf2be253301ef8f370285f037f3978f346946218bc72640f478324a660a94688166a47df7972c457382bab1111369398fc8190fae74b33317cc5f63d59df7f19e592baefdb166207ec8bdde8a865e1d47c819a8658dc4aab12d30c445a0d71ee902f05fa801273c48ba10857e14c5fcffdcac5600fe099282a9346c2c6bd515eab15a8677306c674c33bef5f9f875c1e139138bb11527e5625d8f58c3dd89b7c20fc4e81dd54e96e081dbd20c66348538bcb712adea050b0a7e085446faf226904eb11999b85973750fe9d16c1de67441d873b37c615150626c82cc15ed76973abb25e7c296d81f7cb16979cb887a27702ec0582510f1b35e2fdb42303ff412895b94d7922c99d9fc89b0fc826abab16a45aec6ee8de9ed3029817948056d54ccf278869776df0e4f08ae2b55f828393ff (by decide +kernel))
          (checked 107421 391 0x3c3e6dd9f8d6503396205863a45a4f89d12b2094e2444fe2641c17e247d1cd13784416558c26d88ff5f408daf2db47069105802c3eea05b77368f7f9a062ee03bc5d68f185d9f8fe698cb5e16142dce5ee7cbef4607974b6ef84a9ea5beca199d3697f3f87e873e63786cf069c82e68e616d416dcf96b5fec1b43aa9358787592b19633b458c0fb97e93c2d8fd215a44780d8b2ecf1b1276302faf0032b2ba45363e50049ce9fd7f64a2bcb5baa0b15d2531bb3b085fb0c036b36c7a633f73c6d0fa0f9d8794777c1b38d53ab722f9f46ca93506e5b07149888d213a93750e74146bb0aec43ccacb773278523a18d0bdcac8d6d11f71186825e39dd50880193383b947dcc90f59b21d39f6f38fb99672198f2a9d6a8505c69b8a01465e8fc58af4ab624c5440d596d890b05deeb1762e3f13b87c5c1145bd82e3d8532676df9c50193014a297c8c29b4ff84e24b7b27d0a9bf05fa4cf21ea2190e42368dc65544755f2b6600aef9074327caf916781cd4a4328baa089000d8df3ee9571b7bc392fb26677615aa02cc00 (by decide +kernel))))
        (merge
         (merge
          (checked 107812 390 0x4b08d2e63380a5bc37c6f5379fffc81b1c9108b4c800db7162827905d427c4c7bdc215ef2d261473e637c8d85b64554b6419220963357a059dafbf43378b62d8cf45e456f86c9fa3bb44f902b903d6223399428e27aa259e386b165be81813b3043264457abb44a109dd670d9f3c0bc93d870de572cd26402a1066a636a9efc81dd26ffdb11e1d796d28bf24c2d486f7dd534c3d77b2c4697e8749cabedbde037c63853cb61d40a2431b2e2d7a42b2d8a0d85d4990af10044e1b5ba773e48f466401e918a157769c356e54618ab8293aa3e05e290d83ec2cd41a19147e6a51c759c2e1883af292096767f834412c7b2ad2b35d29c3f7eef4b680ca7da867eac507bd502ecb2374a04e1f8e34bb450eba82ead28f2ec9700c80c2d5062d2615e4f82ed477c747116be617bd4fb2b6bd1172f6e66eda04a9411e95e8ca121b94c89f55e8855245d2eb19f79c3dd1eed53eb9832bce888838cb705fde5d403e08860035a9e3ff21685a736aae70a0591ba307cbbce90b0e9e7b4122a665d456caf666384b832b4acca6c4b79b0 (by decide +kernel))
          (checked 108202 391 0x3efbb3c5280d06ad43523ae07cce4aa9b7876a14654d4a4cf8a12cb6b50e8e42d29edd87c23544b83471dba8cd56e1f9abdcb123eee34d1113bc49c7f97609b682cd52df18f26f4219345f84b1dc4eae58d2ad753a80a0a46990dfd1a4d65629660422fef1f225f608b9315561e40491b10e801ca214e2d067c9c4b1f436c3e31d1aad8c8343cd5b9f9d378879c295b603a5fac9331c919ab8f1b3dc8e3b79a7daac3d2c68d69022f72729c33d9ce7a5fb4a69e6b2beee52ebabb6a0c7ce26f2adeb05c66e2670bf8c026b9609c214bb3efb938c283d2446b3af7e72b7329ba09744ba01bfabb52a04f9951698190bb205cc4cce645fdc9efb59462731bf63036a02b6cff8bdccab998bfe9216b29bab3bad55ba9d866a5c19552e64b67a4053c5fabda9b9b9efc58439cbf363b5ec3da8339ca29393548407d3b5f74e390eccf0dc3d63d08aedd1e48c4725de4e7c957e3c30a90dc28ca390cdb4981793abaa1077511d0a5cd9814c26b534e6a6baa6434f95f22a0c9036ad3ef2722f768de349a1d7691 (by decide +kernel)))
         (merge
          (checked 108593 391 0x5d2e33a8f569987e765bf89641d0d5eff9e9644c849c0dee6e8d70b95b7be019d0df3dabc2afdd4d2bb95b67399e2e9786e78274895b27a3f0e3a2cecd6b45e85f5a84ea6643d79d375533bbd770abaee31af775be740c1288a5c9bc211c6e1d1dc6e1234d7f971f59f942f9f3c583a2c14fb5fea6f439fd893845bba203f9995b95c57d4a42e1ab49efecfcf1bd50ba1906d1ec965eb756a69722aaf880a73d2d540a0468ed5a7ad1b858e45067982f91023be678be3ffd72783345f76959d2e7f2d3c32a45cdc5ece37a088ae35452aa6702eb0f9d7e6d56694fe01bc13d1a6f70125971c247affa363241d87d6a905950db1b5ff6d39730a3434102fc6457baf6b0ea4b8e843b62276ca732f57aa2cec9f3d22b03c7c116131d0fae0542ba923ccde4731f416e604eb8d71105f6565fa44897b6758c5b7d385e6744f61b7b8eea44e5de56fc5fff5c77390cbdd4c899a39f7ac7f4a1f21eb8f167a838b644968e425b1699b46de5d8f781cd27788dfba95fbdc0b10b0eafb679cf40 (by decide +kernel))
          (checked 108984 391 0x1291002c571bff07a8fe3c034e1e87ab37615baaecfcba10faee3f26ad576a4e74d0c7ff695501cf75f483676160cabcc4433d403b200db2c538701357a5a795ca66972666fcb2685ddec12db4614c7803002f04c5d3d3a32e4dcc961e3e6a9dee957931df6ea885fe849f2fa64fa52e6b05edd4a2da1827320c21f81852f2a9e7306ed386a51a792984afc51284a89bcd19a06729c95b1ca7ef30e393512e1872117c4cbfc858bdb1231b2b26fe4e009ad9d5ca0186b6f945e28528874ee2e59f7dd581ff467cfad82b9abb300de6c46891205e6ea54f79124e73b42fb512ca7616a3fafcd83eedf218f23f20880115ca980f7fcdf25698d17a40b0f34ade2645f91030869960deff038964bc088ddc307435bf4450b5868e6133ecfa7a093bcb0487cbe4828616fa6851dee53be5c323a74cbd27cbc033c8df43bbbd78139968c5a7d707f98054cb739cb9a16f0d248352db5cd18917c94c19b6928778981a07da3ba563af07b7ba3265c2d5f8ac900a9ed3c754ea60ad84d5ccf58bf0ce2a381ea2a487f2f677ac4af1ecd08f72 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 109375 390 0x4e4a9289149cf77fac60664934ec067c323b8e5b4444916e08690fd6bbce9a55425420c9136736f64ab47ad795e4b207499ef7cf15e9bf337bf8af6407cdf4359565519070adc18e3a066ca2a905c92a8f0f2a27be1ef79fc3538c63c086204e05336823d7863c9a593965f6f357cf1c2326f8538d3380d3f1b225d47d0992bef1b97c7e6ed8155bc1e6c94d7be488da571fe0994cf6dbaf9896e837ef591d26850e1ee66e2483abf3a8fcdd0dfc00f0ac774d76439077a1e7d8589f24bf195a57f1d846798e21cbd7ba0a23545c7b418f33ad249c8a370a1f37f158c3c3083d710eb33b0b03d79ce695ab9f6bd253ad1c237230fc7dc2e6a3468b994603b7c17e2b982eda6210d5b444fa230d377d4477ded05f4c262f75d1cc0f62bb753625540fb478e79e801e3aa9b771bc36a543ce8805072a4c184174765c6c1494483578462a4dd8362768d1bdad0d2fa31ecc18be0f722b973638a43183d9fe40043c5d64a81e92d60d15ad71d168f841822f34737dc120a9aceecf34358c3317e5d234d6458a1f9 (by decide +kernel))
          (checked 109765 391 0x139923180d96ca41f13b90fd4e0026770452cdc2d1941e38cebd4a3d4978ea879044b2a5b7d81bb9a8696d9e4e1d1eda1899170ae9c5a6c73c221adb90fe9d1d6ec4ca06c84638710af89dd02de5e3b377d7084040c7eeb2296a88b813c7e171253eb58a44ce83b84070e57e3bd7e54b11b79695c16a90cbdbf510b3bc10a1e13354e015bdd7d54678e738d1a2e0dd492e276c83a38f90f39604a089d90d88ea0d8faf19fca533659dc52ba4979ea3aa7a079555adc15fd9d98309e9f10a205f4e8ff9032e6228ab237723bb65de41e4b948b7622e09306d8047b5f6a9f160cbd1c47d9a4225672bd3542ced501ef9d19563188f8bff9f9c3537f0d52ab30b821f96b12ef62934885f1e6a3eded8b58faae99a0bb478fcfbf51b8d6ee706292bfeb5dbfdccf792945aa9725ebbcedfba97b8a5b62fa425b4842c43f33f3cbea8d90b8a869973d05b01e701703e73eb953c105ef0906f6d22696e33c30ac413a4688d82ff4b40c0a9a9312f6350559fa3726b3df603d8bfa4405d4bd79c5e3582f12b7298930f8e81612c3264b137ce5f (by decide +kernel)))
         (merge
          (checked 110156 390 0x135f7f16ff311f3b81039682640eb8c2774f46ca51b20e2cb039c03711d1bb6b8a45b965ddb200d4f6e95ead2692b7194a51267173ce74864200a4c84a3a0121f222fb3786b9e812ae41c833bbf228a22f15e56ae89c1cba47d7745bd409a5a19fa16334540da0e84978634fe08e1f2616ef2fa7e8419833cf622a0eaafc2eb98c7630bff8a3c6dff5aecab9eaed5d0ec1a2a0c41ec8dea26479346f7dc8f5f39d167b893ca9bc59da9a04f5c4c6dffe6101767ef92a79f91de8b4aef6cfabaf209af4de8792ff999a72507fcfac0c3e2122507f59d0ab47c75cc79ed59a9e4a6b6ac398858f81881b630d1d0c5844c28f9153878663e42a567a701f92bf1c0f5694080896a9e307f0d770166b435bb66619308917f44c3894075d80244f83cbbb57ca2bca2f23645e16593ea80a7a5574f92ced390118d9806aec136c08d17cc55f8f96f7241b2eef01c515a38d9784046c0cd246b3c77fa5c05b5994cccece237e85997404d31e9d68c176ef0ecda6554e9bf68a3662a5a12db346284b178040ebcd16693ddd95245a0b8d311370 (by decide +kernel))
          (checked 110546 391 0x1b326fcf52e701eff2bf1fa992e21fbb5c26ce892739aec65bfc0b6e0aa627b2041f0330c7e059982cf734cab0d67ccd6a741deee1db255d4f39565ba7a558c99b1313f76cb313704cbda82abdd937b3c9ffce1a504f8e8f2b50cf6ae381ba5cc5302b6bdd13afe923001dd34f7beae6967f252f9671fbf8336842c2f1a516b6e7e1cb7a3d0f1552f9ce8050cf6c972855dca11d36130c1ba0853a6cf25e834d2f03bfa6a4a28b79239bae402ab6db922da245a10e7b9af3829238bd740578fa111d9f5f1f6253dbca48b2ff331180a6b32aacf80b60d4ac0c097e8316c7b812080f084e0d575c9afbe9c69b4e1fe518065e077f68e54f4236df587b36d864e9411e047a50971aca2d06b4d19e90104fb5a497d764f220f794c512c1a6177b2e9987a5e02664442ffe860bf7eb4479de6dbd713547c0d04fc49b2ae15e6157187a2e223373b7c4dcf7f757f6d53a5f1078ab6d8469d0b5c29a8ef5469b8b76ad26e718d813c7850cf05c48ba28093fc44fcd8f7ee0922d4f36bdd33950 (by decide +kernel))))
        (merge
         (merge
          (checked 110937 390 0x2cf42562cd1a85e0655430f6e0ad2e8f54709d74acaa163a69b800405148cd02feccafd0de38de1ee693dd58e4017420fe1dc2a5217ce29f91b9227175b4653dddb5600ed26f4d9f4e15a618c8035ba396773bfba180114a0f454f4c43ea028840cd331f6d9b46344b9e68282d8763ff4f21e50dd4f5a1a5294151a6c636f7dfb567580d9cfa0afbb9bfe2b2485fec0c62fb8933d3b2b67cd6672fe062c76d95e2231dba52f0bb07c486497f9559031806b8902e911de10e6de096984dc66375e4fc857503186e2de57f1249006d7b9fd2c56fd2d0504d70275eec2618a8dbcebc41483496878f839a4acc25927ce5712bc53c365d920a267fa767a6d74e19fe0f0e54ffda8d1a2245a733a40743d5e72bf59867071000557fb0540d2a97324ad810ff65a9b1a0e4ca7131027516bd9bb3594500e98abc1ce14da7c4c626e3ed774c8982cbfa7286024323eb0e5d3d3dfcc94bbb1abb8aa370ae3b288be798310e9165df5f843c17dd0078133d3b28cb3e4715cf60e846b6340d39783cab74922 (by decide +kernel))
          (checked 111327 391 0x42ba1db2a766e56776b2555864f42172d0cf2058d0717bbaf48de63aebfd15059fdd374091ac392469238b4cb5b0d2129f6910f2aca98aad642ab6b41d1099b931a0de5f2e6a6038451f189e18108777fc607e1c4af8b7ee74340420e07f749d13a7217b22b65977a5d3a168a817d9dd874bb302643ff77d5999204f57c083026a68585eb7132c525e45f147f3441efff70cae17cfe85e7061c5d3f31621b960ba03239fad7286db47feee2289e1d8687d10cc056c24c8fdd223f8d977c78a4896e2d33e50e84b78be89203c9667ead23cbb6b97ded9069090468ad9279a926780c5b662a884ed18e2ab7d2af77a003c1f029b6fddf5c3ba8a3f2867e7f7a59fd9ac838d345d071a91fba6ccd512f6d0482bd4a449de80f50c5b60d1c6577dfb2e20c5f0b6772af463d7aabf970f8fa3b4686d394098d4420106d412482d96500467ecac76f6c29073b164cd9ea7bc4262c5d98a0f503eb96b60c87f1ffaa3f3a59ae27c3c6275b4f3ebc28ab7c7e447b8c020e2bd1195e0fd04549aec25e21c88d030b8c61529b3f36a32e0d22eebc5e5457 (by decide +kernel)))
         (merge
          (checked 111718 391 0x2f1b0a43038d97377b65ce93fe27a643c9e35fbc069803e61139e844de5633b241b4d21be69c220f1c19f8e79dbb151cf28042a359cf31ac4b4b34fee648232fb6002f2e149769eb0a5daf89eb378d835232dba727d8eb1d3d990173c86d1ca55249c3a2d136d0e2cd8bbffbe906a78f6525ce1753471104d1f2ddfbb72cf9049a94b99853e7c6ff87835edb4b427365e971486357efaf3fd5fa1eef0743d9da1932c8bffe380b2ed63fee0f1875f06a33fd099cea77454bc4a11b161e9660947d9f0f3ff160265fb046f0f2d21641e941294c0e5f4cb01cfb85924c8d271173a8435d511d8c316d2a68da52e78dcf8621e3170607ef8f5c41036bac05f4c613edb45e1889ef1d13862ec18af20bdab8122490297c0daa8796f0b51d85e652b316b7cecbb32508fdef0ae37551aadf6325c32eadece0d19888093d7103893930946124190743fc0af47e2661f2b5b68edd39bcf08a31e314fb44a3253de69bafa2c3e5c487cdbdedf5d4a5cdf829adb8690df1b2df4d9327fbb172a273e6e06c051a13e59eb41e0738b2c2f99ae67f85903d84 (by decide +kernel))
          (checked 112109 391 0x8372a9979a4d9f92fb4e6ef0d0ce59201f559c02b35d74d3449ee9331ed327f0cde95c1cf0f1de629f86d6b186f0e8f99a62247010c71bf840ccf7cb4088b9566896ebfb18df65c9fc2fbe69ae7824c2c79ef9cf28f309589be13f2820b45162a54c77a2ace26aba8d5c8c034a77e8d7fbe98829bab09e7c7200d40026d90e4a4c8974088b2b7f8d5e72f9b00ae02291e08961ba9d6d5d83e1043076bffb84230529f573f3aaeabf39f4db380d7faee96806db27e36198996bb060de6c64ee8a2f8c84d23cc2109cbc7acee2ed8056a0563ed5a7ffff4f26892b108dd0e094443b78b5089be4cd7f2f721d187e52e6a21a32116c5364b7c5efd928f0391af23635bed625fd413c0cd861f0bf62551f43d5981ab281c1fb135d81eec07925d707ab985f4f0b2e0c88cf3829d0b1e8d58bee96ae1c474548a9eafcbf1e142fbaefaa2248d986f0118077198c3a5d208efec7d2588456d6852dc8d7fad1c11c6dc55d0f0d07eb25006b26959e78bb52fa31a3039e69e7d8f717c649e173d1ebe92df5c54da33 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 112500 390 0x72b8d6c10cd8e7b1511bba6a063b6a55a9bf8ae45ffa699d9fe2f9a5865a3ccecebf95838ca8c8138708d34f79f7e1131e7a1fd113a2850fee6a8ccd20643a451edcfec401c986e809513a24d6fb14b551dd7b2576286463cb243468b324c02e9fc4b24a36680e6a3aa73456c58d8185a002d3d68904e16554a78392bb5caa1920c4e64b9e362978088ff6b10ec8eeacd05ea3c2d07e1e423ee4b04df6a62ee05055a1c034695b67c5213379ef93d4518a40d512a8b270fbc31c9f4c07c1a805fc3271f2cd88db99ae8269bff32b5fbcc132947122f3f8af0d56f9bb249214a994f46047926d35df4b0e507e7225101405df3ff00c90db336dc7696b9205a2ea2e5096a72a6e5e38589cfcb0a2bc036bff7aea4934c86f049cbd17ca9fecdcbfa92d89a42b7a2e8a47fdd48c06a1480c944dce33a7c3aad0b5db47c5f971e70fe66a881a9a66f23cbc6f3cb9f501351041368ac22c8818fd98b568869691937cace79719988ffb2b6b11da41a5b39a667d4aaa018103cf1963d1ac3d76760d7da3793aa990a71aefa06 (by decide +kernel))
          (checked 112890 391 0x1ba2b155b4688a0726fd97e8d3d200c75044fa6b54cee345accc6171b95560492492dd1fba037476f0de65fd57bb3f721d39303eac290f174e64d08a1d370e404eccd6f7a2df8e00d9fea4c0bfc0dba329a9420c5c3512b8f4e091067a0acc640adf906fb2d371379831412cf2b1b9aeb71162de5082268aca5684f5c8ebd94de082215f094474a12fc15db015695d1feebcf8fbff60886d01db9c96d51473bdc585d44eee8458009d011b18c09848f0a054938ba56722251d3df98cec648c0f228ee0bfe30101a93703c4d036369a68bf0d6fca04bbdc649a1f14d4301dcc03499d6542541a97b0ce72448d87c961d788153f31836654c601ef66ae9b09214717ec434a7c537fcd9450e7f8166938062421f028cd3dcb6e979ff0dde5994713fee44a41f2c715d99f494ce76bb98e0b5c002eb61c662d5ee67346c128e0ce7852e9ab5a770170bbbff7eefe54b81b5fd02e69df7520986d33eed87742dd120faba0e3c53e1d8a69ee5898f7647863f00894733df578438ec083564a5711c6757 (by decide +kernel)))
         (merge
          (checked 113281 390 0x4a3b30d7811de30453a5362ae3e1b8f1b93a9858f0fbced5da5f250bbf0425f483ecf1ea7c495f3954dc7b7850ef8ee7496cbd2bb48db9d5236030449c896e949c736208a8eb687a768203c21425736126b7ce23b40e256362b61736d2847d53f7d0857029ea6dd6d89765852fb459563c16fc89a61547f1b62c936d89080b86f25c60c3fee3bf1256a37d0e849095246087171832d247eb55e6a464d9c3e1f435e50ee3737f15803df6ac52cf182ae5b70922deef77430c42baddcc3177bf7bde2b810e761d9dbbd2d24888ca6aefe3e4bf2055684fea7c6b1e1ae02991dd738f32c28b6cab32fed89904b0030cc8450d3f45c37f78336a1d5e9dd26a5c82591f16cbcd7689d8fcd72b708a97975d3030d77eef007ec7c0a9195f14877c320a6ba3e82abb450bb34d350c186c5ebfecd176dde03b0c917bee95fb66ab8353e73b7473025bc073374f956f3f99d2efee811a6f7cc90a23baa0c5b5eb43f7b0ca880573ebb8a74644cc16ab12cbc9372fecfb5b54ea047e717de72ea4f1f382c41caaeeccc4fdc74b492740d3c08b845fd619522bcb60193d58f4 (by decide +kernel))
          (checked 113671 391 0xa4a21788649c50b7c2e4723f0700b219ef64ca988014f08d378605d4010b7a358bd5828d7e578c2b31a3e9caf9adb1eeb9df88172e9255c39e30dd576bb94d4e7543d90e20d32ae3cad8230d8641a3eb30bea49db947fc8e821aef3909ac40a2076f27861a440edaddaf3ebb7a84c41709f0670b74b4b88003923c31a6e00c6d1f687ddefb54bd11667484c27a61c23715e270505626a0b377f380237eba88c30f12849a0af9f002bfb9c8f9a2ac74874fb45a97261af2be6c29ea009f3b878cd34bc62ce3729a269e9c8c702336bf2410107f65b2d4d72e9b17691ca16da70a5cf4f8b9c2b2de424dd1e5ac2fa93461c166e7dd598a2f0211123c58de880438f0ccd9fb8e19f3e6249063c083472eeb7fcc3c01ff7ab39e4ceaf6f539852ddaf5d414d6f5623eb3514e8415483b09f98df8d3f25bd8a441ff8b72fc5c5678e0264e00015b5f226d50814293138f422cdc0f4db530c4682036084fd890c35c0d8bbaf24abe5a5aaa48988d9e1f090b6b069e6fa9aef135c56b40a6f84c6 (by decide +kernel))))
        (merge
         (merge
          (checked 114062 390 0xfda33ca4e6cd4bfcf41b00f6d9d917e93a08123c21e3b718d8f922f9375bbe13c904093dab8be29a161badba16c8ab2f9feb599230ed5d10276c38bfbb542f4f1d3a821c545f96ee8c3ad7248f55715eee727f5fa76f5846d4e0d2d0b5db449652c3ed28bc43e3ac183ed32b78daed4ea9de31d10174f725684792d20447f571d75407afe461f792603ee90ed5632d24d98f375849caa16abbf62184254a14ba5a652ba0fd597166123af7d800d4119490dbde5ecf67b57ab5cfcb86a528b6991c4325a4d1ace803a59a8e9b7a4cdd310230431ac0c6ab38cdf8c95adf468d90da89315a21980d775a4dd2ea505497835b403cd7a0b1842e445decea725962ec7379bded659b129f5307cd9a4e400767fe1cd239341ebb995a4a7757db0c2d697e0ea07522e8bfedd9412c579ed269d6005a75cde2906baf205ab186e9ace8dbf3b719b6b582955bfeec9cf8dc7023f319777844ee265794962331588ac63558ae67f5c1ed8e07683409fd7bed6b2992193969536d62bfac89e932030bf9b6bd1623d8acdad3c89ef7216c6d1d72ecc2ddc3fde16c224b94f98ba2dcd51a (by decide +kernel))
          (checked 114452 391 0x1d2a44e73524e3cc67b6076620e776f5f720422c258b00c221cdf13f0dba723696348c07837347cdcf555dac2ab2c68e2730ea11dd72dea0dce538c6c04b377dfc59e1734ae6f5547a3eed7a484f2e43a6819bcd289f590fee8db887d42557c65a78ea094628e08087b43bab97cf5c78b49e6b8fcd983b3f1c7fb0b77e0bbc6fad570f49eca9d419db5a4a0508ca9a4db4b81093aea2e28b4fd56543bd8376cba7dcd54304620137e3a178f57ef6b0c53edc00048f64e83a1e16913ee91fde65bc42dacf009546b6fe213f1bb286a26fc69a6a95496799bc677bc287f2a231a7ba48dba827905a613598b2125699dfdb9e1618715873e2e160dc6789bc9f6f72addd25932863086d3a895b7c188b724a9b633afd39370d387111686c3d488f6ad15c3d3f97defd66673bb8ff115d5636f47e038c8f3954b06e1a61cb225e0242b2f377c683bbf730bb5c1c60a99c22852d627e88682cb5e7e93c2a60e8a74a597d8b659446ce2f35467ffa68378d270a33eb73c24b01ca02e6affdb904bf8bada5f08ae0 (by decide +kernel)))
         (merge
          (checked 114843 391 0xa5449f8eff856947524cee5d3c04089ed41467e3265dede9b1ca3dc24fa745e078b16a9a352c5940922334bef8128a3b65aaf7a8b9eeff27c79395107d94c4b32403ebc7c98c335607fae62c6ee14f670fd82c3371480b1c210604a3bf7d8207ac0039153736356757873a24927cd72c3c31b88b18b40247ebe5299c742b7279351ca4cde82a3a06ab8eec5cbd51552b4fb66b446e5ce67458354cd475252b361cc97d9e5d2bc0ec64ede23848b0ba019827f95f803d5d269fbdaf03f8b5bdc8a6d0000662b0a00d230d68efeaca5b67614869bb13945ec46bf9ae613d980e91691fc427f635909cadc036f481121709d9369c5e110fd11cc9010ffaee78d09fd95a0b5c05564f6f85431aba7c932307a6ad71f01c327ce0a5ca788733bb1b97486611e33792da17db13c2378106031e7f0e9b09aedf94fd2473bb331a94d268f949e24ad9c7f9004ab6238dc684a7965b44513c3ae1cc6bdf0955f4b8b75d67b08830001dbefcdc7ab3f3745670a187a303881d08a25690b67c24aa2d60688fe2ee45e2bf8b4a677e2 (by decide +kernel))
          (checked 115234 391 0xabde15baf7de14f545e2a5b1322ce0ab515e0091dbae0fd355236ae494d7145b2509ff9bbddcb40d27148cc082a34325249a787b3b9b86143e3806f70cdb628af8b93f84b94b8d3fae1613c988977f2ec7a60134d3f7e06fa715af2bddd1937364f8c3d03ce9e6921ffe844b49d7171225e1c4e65ffcfcf6e51639ba9752951006d840fb960e25ece816e3bdf3de0231e948cc825ff33b1e5987657373ca306ffbda630f5a99e04b7f777defff1dd4ed18e4eac7813b74fc5d1eba4b35c4b1136c5f386be5a4537b2dae74de23b35ddbc4077139f564e94e8ec09cc751bafa371badf0f5996b8165b2ea1371371f6efdd36aec3bc91e9992f6f272d8e1b298e12c979ee15e3e12c430b202959257b0f8fac89eba22bcb295acc2f6f90b9136465d32a471a9040f10cf441edf60b17f13282e2c5f372d24001507dfe9d6fa579232576dfcf726df2b8a81628831a0c9fe623ca804d2773d963c9bd5de07a5e7f7e10bd60b70889f2a15a3b659f12be2fc7c312630fd7231c6e3ede68ca99a2aaca49c8e49a8c5a59324059b15a005a90 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 115625 390 0x6ad9ccf3e8e1f472c141f814473fccd764a8e3b95e0a7f1ec84b77a80f9c2299ec58c7a227363b57b128f526b558cff6ae6a64af68814ec02e495a915cd6f0b3d77c0df14b8b2c124ca7527e263a50e1b35f824cd2a3cd73bebcbd6dba735b70ed3ae464c18e65b2beda508edaf1a54fa3d857aee9c40ab41a4e7d26c9622ecd0045a62eedeb83e4430b83bab5bc1679c5c02b096e46d5114c07904094b646ed936163abe23d3b7755163e040fdce89e982dda75d7cd39be279177654d798e14859598ae1ca0eed1f0b3e85f29b729ecac0086f1fb5c6252498bafce8e0d13ba1d00ed15597bc3d63ecc30901af873bd12318072b63c97241a95dcd1d18f101d389634b84182607295051281574cf904aacb6726db2027484421059e6a01e5381f81f21620711640ae409203ba80c87a2ec41b67858e39db25be6af07bfef8135fee6e0240813ec0f8ee431581f07ffa3b62befbc8b6d5fe8a620cd793122235d5685ed02a6e197fd4a096928f26aac13aafcd9e470ec936668ab332c9d899650d2ed40b0624a43d9751ce8 (by decide +kernel))
          (checked 116015 391 0x19902beed02a987b8b288b413dfc6d91af6e4db915246eb7bd4d1e5668108fea85313eb76f0237ec6da0673734a7862af2364ebc93e3a639be1b712a8a1cf8b4f26d040a54967b93a0dc11efd9bbf11751a0e1b003fe7a602b038ff77d1e40549c3c6157f179aa46292c836ceb191a9029a32a687eedfb06b6be55c21cb75163d37b34c428387381de3b6ef52d656524450dbcbf90de693e39fb2e1b451acd0f5578802df41fbebddcb6e5f3d853d33832a776356bed809e02262472e4c608d071b664326467e1bb74e6213ac13f5ecee5890085ed0f1070f6437b0a5921bf1936e1c247f02586d0e2a53627e11048f849474c1a1a40b5c50107b6378b3d7d426287da1e7dc5d838f611114a198d775a6a226a7be0ed4d8926eb537027b13090c10be091093f819fd0c54e59cb631422f73a9950e1cbc4cf08ca763e3c665353a8df6464ee47472e1e0a464e30fb321e06f8cc3854c57575e78589196da73a46f153b0dcbada669340ce5e3370b5a3960eedf4794793ba1f7d728d17f943c882f6bde2a3be615e0c14b590 (by decide +kernel)))
         (merge
          (checked 116406 390 0x3afe858d03082ab73649d9c28a6219e06c487260137b2cfa8afe266d2da81774e3f1c4f64105e4a037e8b62c285d91e0a942b5f863f9d4cf5ad2c8b025c49b0ab1ccaac91176f316755393fe24b9026600461ada357274119bfec32dad5b4bf997f83735c6691b857f977b3296f48bdaa9aa6046752a523998fd3934abe20f4a4cf8e6523cc9cab9d1d421c66d7943a7a087135e14aa98bc919e394727be82662591daf5f6504ff6cdc5632428ad7113029a0c738a8cde3a4220e5eab8138a7788ca275fc9b1200a6a2125c3dfa7c33178ea621aa9fa4f1855f2c8386bf122cfd4530b97a9411de807fb5d9dd214ff121e532bec684b6a59a3f25381c8dcc26efadb7c8020594b71a66373df1b36d97c3c359612256aa190867c39a5f44bae88815ab4fb81f8e0cebe15d9e9625497c96c7f141b1fc15852629e110071b1a4181569ec1d0929d366d2512b60cd988a61825aebc6ad094e91c4e0b40f7d6499d72cb6058a7843e3f9fe849dd2d3b48f5d31b7d66561ffd573b5ea038f31d91bbe525324e191897f13 (by decide +kernel))
          (checked 116796 391 0x10a486a112ce4d3b8759880123af27a0208669d1845388dde6023108681af1f3d28246d0425dd807773153d137a02996f7fd101e7fbf82527a1bfc2e2d8b41a143bfceb3bdc9169f0867785441cb238a5d22c0a6daf7b5c26aa87cf2e8782d5460590730b2724e03c9cc28901f5636d888ed64bccf081133e6211d75c9e97f0c5d7d70fdde38dc108e61d3a1d7bc4a08c69efc045a02b15b131f37bbb54f564d901e9f17efe00b174b2345b767fd00191b6fee2506a2e7be91824d93a69411b2ea61e82702bd16f03fd3c4380e9316035e4a7b9fb64569e4dd9333a8496541e771f6d8603f6f798b7ce119bf14172b10216052d2c19d964ce1957ad90e15965ce1e08b92e1c17ab4f8d3a6cf7a41a3f5af3f8cd5d9df4446e8ab0faddf857d65da3465ca16fdc0ce5aab5cef118499e609b186f7cd554926f60288cdfea1604c0608f85f5ce81302a0cdc97ce0a9f6c266290425995908c75417c78a1cedc8dc81e8012c002ccfa9f4854a50894110f7020aae5329a1db10162d13080b910e34f2b261c592f1a52 (by decide +kernel))))
        (merge
         (merge
          (checked 117187 390 0x32e880b2cc005c58a3933c26fc852065a6e69282e25435b27e9b619a0c3c52928eae488e7f24f6b1fa309687e94bbb16621b567bc8ac034e98e5c1749e1912bca003ffc08e1d62cdbedbda75fe7f501d99defb59a7a58979ebc4f471c1123b0abe56af57a07aef4f1ee1049d1b399e112fbb9f1326a1aa510d835570933a407ccef1d97f4a2b7a92bb8f1db446b672c15ce670ba211a46b4e8b3b040989844969169a998a57f3888b906efcebfbc06104aa6a0ac0bdb1c62a136d1b54e33c380e6566cd1e151f21313a144cda5e987c517f166c2fe24788e1ac7d9067d63deebd0a500d9c75ea424e6da55d00054e196814e6e54ac24679718d6b5af5ed2a0de7d7ca29dc2838b43e45a0079c00ad168102c18708c52cd7276ae140ecf60e7cbaa9277150618e7cf866032e1da20d6e6667cb799781b896350f3167bea89f32b973a869228612f0792ee8faf7e46d4d9d9189ad86e0e2a5c04fd69f7788e5c48e93550bb5f53e59162985601878fc9e89c6ce8ee00849e3bdcd9efe323d1c3c78ac570297704652e85609cd0b408 (by decide +kernel))
          (checked 117577 391 0x3486e52efdb2766bc00ba35cc07fadf1ea498e6dd3e39ecaec3e3564adc075825d73c857d2d3a2b6971c0214fa011594ab6374af357be017f7ea5f159f5d9212de43b97ecf315d134098c2bcee99c29726adea6648231bc14bd9cb2655aec56e96e050227f5c5bbf396569a594e697400fcf4c9679fdf2c8b2ac006bf923cfa501be78dbd091fa6b59b2e5e61adc52b9a43e04b89d2ea7fef2d079ab3b40710d1800b492f8fe2f134cb15d6cbc3ba03dede5d329b350a627b888c115f5bd614396b67f83049f0cd41660a96b4e2988b433797bd7d4613649681bca1f43b9f6501a5d78ced01b5c13b4f50163b269e077348c3ce8a3e74f64a6757feefc4b8756d7479e7ce17358a1c966212d96f3dff96e722174daab6eeb130c781074d2a18aa6c1b03672d46a4c2229a2ac656a05ff42ebc9f2e341a3cf014ad8f976b0291d10012ce8a4d028ee893e273960eae2cddd3fe01fa1ea81a3edc125fcaa296caf719d2479877140a5a435f109f2a7bc29280e5b521b14b61f741398ba3810999ad1e367ffd1d2280 (by decide +kernel)))
         (merge
          (checked 117968 391 0x2512c5de2cd27c16927c765be2862a004a4822b01c357d2ab4c9b5c6f7fee8877e2182b84d023505196f465279ce44d313a39807dd9965e2f1efc2b4adaef1e0b6543f718f1da4708f0f8cf4c47ff293daccd68c912044cee971e792cb13a8ea411f715ed5ec4e65d19b830167c7831ecf90283b360b7e2347947fffa7e07ef916729c6c8ef0ae62097c5eaff9e9d4280f59708e5b989faf20b269e5481b066a1be7a90ca0764b28c4c6971f0de6d17bf5f2ab26bffcea76737b3e99192ca94efc6aee23842db01d8a5914fcc1e73af57d7ad501c8fd45ed953d9bbf1259543a39641bc0e64384b3d443913a9cfe0fce510047df1be27ca4a2d9024c35ee6a10db5f1acc85135febef001cfd26f7b22bf2aeb39438b4ef1deb08bc9649f55559b7c2ac51cf7527a6e05bd0e6cd4f9d448ce020b185991ad79043791bfbdb52b67dd24f53dc0da362340feedf83eb613368a14677a8d66791129e6bda6160d6f10b395d744ae78080a511782f8234b4fcf0a0ba7f133a6719834fe9e5e39066 (by decide +kernel))
          (checked 118359 391 0x14c6baff6daa81558b7a52d9255b6e00dd44a1963490af205888c3bbaae03ec75a994918cb22d88be9af948278d517ab7456731662385366d5abce076db2f28dc667f5ea9aea41daf348d0c01a55e2722b8911b9f3db230f33f0c1da02c164d68fe8e6446558f19a47d648eaae86e64d6dda4af2715bb396aee6ecd5aba52c154b21ab9f4a057f7c43f8c919f394d4955870582e5483fb7175319fc6881af2f7d2aa4b9a614f4258d594e0a405a55c823d25f595cb09fea331dff4cc611e8105c4aed61b45c9e63c8cf9f301a2b69b19ff2047e54ab3ae541bba5d972646329e353070c303937a77c0e8f69984ac2b68583e7c61e8555db74d1a87b55af760a1bb7149a1561e312a5d307a213a745914d8b9e2170a1c462cd7d61ce69d0f20169cb6c4ff333df635ec0c2a66ef3100def181c53613a7a18e043cb54567b57c04ee16a935d5f8d3ad04014852a8481bfd23486dfd94447e053de5de66179e8c7b01935dd066223f063aa641d264edc23a47297e64ffb1b8feaf3790d5550a84fe5212418a16c4a85e7bd675fbddd2 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 118750 390 0x9223c63459ba3e43b7a37117829f99f69137d19d762e4afbe18cdec3d62cb49e35b8de708ba2af78cfb7617e95e124f1fe88ed988176c6f20fbccd6bd788cf763ce3f92c8d9b2ffa31ccb2ab3aea0701266fc3694b92a1fb808f608aaa4577620bce97a7c657b41e3d2e145cfc9737edcaf3e84ad965df732c0eacfc827fa20839f0e05dba6f9abbecc7bd96bec781837308496d9fbc9c98a36ce801d4c4cb6d8307319e91cb3e4dba51786bb58d8ab2163539397e073fd10176c20f4c427becc407f31b83c74a9b8193f598b303a9f2c516359c7e33f99c947b814f42f56f37efa717ba889dc55fee6c6231afdc260dbb7fa78e1384c6b88c7ca798c05d084b60f88a514c53eb900aff2afb98442dcfba029e2912b75a4406bb8afc4bcbd111d8abff4c19c0264badff7cec92390d1fa5d748fe6f78eb7d5d9771553324f0fb94144d3fa2f68afa1ea5ed525e345cfd8f73b25888df3cf8bb553952075fab3be19600e057df9e10bb075b9e213835f8070f96d78473ff25628b0ccf5618fa68a5ba9379dd94fb (by decide +kernel))
          (checked 119140 391 0x393f9d2b21f829fdd5a22a040baf37916c6e47d44c0d1f721c4c049e48cd54067e748b0f275464210751e652218699d7523bc24c8414f1d7da09e23eda896bb49e7f7f7fd0a7ad6b3019fdd5fd332cbaa7b9b27df2741b5a783a5279658c3c263789f6c3923fbeef8eed8a3bd5d09544ac5919b12575a2f1f2bc2733335ecaff3257eb80479c80028fc15976520929b867166ce117b964136d37ba154d8672620852f3bef70198f1cd095eccac6bddd028b53f1808a291164eb952216b3a7f68d911c45889fb1806a647f8c6639b863105f8453885b7be56e6aae0f5037343731963671bd01ad0a03277d62c42725b5f22981fe56991e95604a4da9e5a34b60f69539bbdc3d2eb1dc41853e919bf74510f7c1826f64a4e714fb8fa21804b91bf94acda2176c5c2e808a64e515721afa90d3c9ecbf1e5ad6de96ae4100be9583b31fc3a63729bd117931e246f47c9b4232161c7c5013d8b71dfc61f3bbf2eac63cbd5d42ed7c56e9f9fbbda1f8631d302efc5fbfd1c62c64ec7a2070875c8ceefb392823a34a99916fe9d412b7ff4eccd0 (by decide +kernel)))
         (merge
          (checked 119531 390 0x97d4c005f1ac933f83db077fc8e77d90bae49619fbe1e22db9dc9db82ee7f8345c9b7416d618872f32335d46f5e99bf9a30f6487eb7b0567defc8b5b2ed6eb8d10c4bcb4ada442bf9edd15289a06b563e7b8fe811bd75b19260af7d8efe8206a1728f84c4c304201dd7dc2681b2e0c0b97f4934d3fde6c0ab3245c6a0fd65ef2d24bb374f593dc3556f21d24ca79b730ac19b250e9aabc1e26ebf794034f287ced338487aeaf024d6cbc980d927091ec6f0367e7e5099980485c9f96fc8821d3f6c1ea3387c557679a28723a3eb57e9ce07343dbca5bd8391d6a2d2ac026aff5a5f3a52d6d600198c55a55fd3f5b42fe7753a03c0ef7da1198f7c3792e915c5444adf52bdb3dfd4ad0beaf23acb7a220a233714896b43cd98fdfec1a8f56afe30942f01784f2b0dfe71f3d34ad39b7599ecf8c4aea54bb3c3fd4a69da660a04b224a40301de9b6ba37a68537f92b8ee4df534a3f2e517546deec7fb7fac6c21107b72233f8fc029d0b04f3649dd938dcfb5d80646742 (by decide +kernel))
          (checked 119921 391 0xa1d3e0ae88c064937e9b40e2fe24023bdb4dad4643a01e98a45054ee3c5bbfa4b691cae668c9276ad94e4bc2368370096b360c472b555b6b2caae95e4a912fef9257f52ee158f5257f3ffc0b60b31611133d29b05e7612b90bae4dff1288484cdaa52a71d2d75cfe81bf91e2aec5b30b3f85c297b6169235ae627431d96f238b0fdc4efa3dd724498792e91c94051f1fc074e4f018585b55c665d27ccb2bcfa27b46665781b54a21b27b2622ef2b01cfe68e0423f0d1713655bfe30e8be8838d3c962ffad490cd1144f60018216c255a3432b7f53f859c43c2d2681fdddf1538b40121c19bb6f6f85f47a2e2200b627a157741beed4b26b734a6a170d5a154216f286396e1cfc71dc3acaba686624dd4e791b8be8f78d456a64a63b41ae876d69f87d17679abf29e792362dc5ecffc47237bc433e210f571871941b73aeda3ac820e26f2561593e09e699377cf4d620e4a219a518917b5c8e4a8537ca7abaad2636094f30b340e8e82cdc39a2f9bb7828e8b88936b397d4fb0204782b38fde2f0a96d97f6f9f4c032ce02e9b82e4a2956895174c6ba46de1afb29906 (by decide +kernel))))
        (merge
         (merge
          (checked 120312 390 0x1058173788fe1b1a09a7218d2148183b4a69d5fbe457a8fa4d7b7a0b70c7022b7fb578a085a04e110c3504de3dd2902310c2ad264a63ee98465a90ac56d0e7cda0f13aa98257b5eab85f553beaa549017b9ded9277f68fee02d142e6ab9cc76f636052f1444222ffb750babf9a5991c014d783af72134b4a2cf19d08bd06520e38405d4ba7e1b80d567946965474766d1071e669772360fda9e79f73d03ed4dacbfdad10861aa98fdd58b4e810c7b68370713a525e2882e4a0b5bce4cb7dc8d28fe8ed1936eff0c43c9eb6f0f4e2ea60b9be8864ea7c81763bc5b40713a02b2da8203f31aa6cfe1622e9b5ac1f55463113f189838b672f054a5f13746b1680b54000716ee7627484814f67b8bf063a7da2032fdd3e11dff9081eb30540a7a3a9fa261c28ca926450684b5be7269505e94e7f4713cc479826d20cb8599282ba22b788dc834b486c1a6e4424ea2582d26bd918b16a25b1701b000ba51adc98f19e00ce93f39f8f63a85688274b1e29bad2e3cf711eaccfcb4040f32f1180 (by decide +kernel))
          (checked 120702 391 0x2790a9d8c8cd001df6692a2ba44a500fbbc9c862d54d40be1c0d3ac2d7ef6ec456d444618bc810c9a25d46de03d691126080bb242f6befa7bb548ccc1d175d450abcd6abd0a3b7f57f8395fa0c68bbe0cc682fd31de8599e04dad459e596f0b936541f20bdef815a242de42d776cd89ebbf78630ddf14d00ea58e86cac8f9f211e59f48a304921eae9e61ea5f928ba6280dc310db2695285f6119dbe913c63d44bcf48fe15781272fb43b55432c68fd6371b25c639c199214eca9b34e4f64e07ad7bdb6924b5c80f5cd73cd2f9ebda8f9a4e948c9e5b25b9642f0584692a0f5398e4bdb0065f25a56f86b71fc02972fc711f40edd54719b8a476df321f7a94ec6278bf76f41d7c4ce148969c11cdafbee8ed96766a91eb397e489f4eae3828e53e95668eb23b0e80a0677f5acdddfe2bc47e55cf2e3c2f8a6bc5576a13a6c1140c3e26da486fb1aeed423ab5d77e7ccb44b1655b9a5218cbd74860c2c3c393d2d6525e9796dda486ff83809b11ad1d968f20b945f5c236876b2d6cd1262 (by decide +kernel)))
         (merge
          (checked 121093 391 0x4713799c4c0645809662b73ffa199132f6a3652cdb2995ad80ccaf4bb7f4b008c059fb246fbf96ed053f596411329d4ce1fc22f693a5a43c7143c1b7d453e04b11b8ca3145748e7ddd3d97faf9a07b8271f73dfa1132273a0b67abec0af093f0d0895ac8f1b15b4e17a21aa5fb89a549cf295660b725f120e76355b1e4e24b98810b34c6329a4771b89a6ce455e514ee0307e44397cc32516ab553ae7576bb950ab518884cb757a8689126d883158287284ea988528adbda8bea04f004df2314ff08d115140d2e1475dab248b387c5da6e0f179ee640f408d8ce367ab2425493e15467a57a38c73f9ef32ed0933e3e7f292243beebac998a2c8d8d94c46b5ffb523b3c4ea8d7373abb652ba7a1ccea104341b29b3e44f96538c4fb880b7114ee07bcda68416e8d9a4b1bad7b2fc5fa69dc60106bb8ccef9f0c1090238ae69133203ac6696dfda9e5adacf02367142570cd017765d401c6b914da17e99b5441f6384168b2525b71048a9a67c820e33946c48f03d8f0d9d948089d88443aadf58dd2b593b8d54329a80c3063f0233d5ed234cd6fbf94cdda46228c7dfeca6 (by decide +kernel))
          (checked 121484 391 0xd0103f86fe559da0211dc41dbab62dda36c49c4bf3441f4748044b3650a134e390a5ab884f5cea00dd5826e25b44f7868ca904d6270993eef384ad73e7daa6537477ef87f7338acbcc4f38d18ce6207c24302b67863f4a90b1e2c97f7cc8b6b6c5f5faece9616bb6d2c59e6ce0c9e5ad8614e3b45cd39c99cd09fb8b9b0d5257d3fdf31fc8fc0d4cb97ce63915be0b4a0c68219cf1fb7b9017a148fdb4f1ff4949f3d7e106b39d227aed2ae3cba98c815ddffced291ad3bbb89bf8e06964c04f5cbbc56b828d394edf4d8512c40bc7839758a8d5dc3f314c53f7fb539ef7cf8fb96f515e915719d0785ee967db198dd807c3842ad2240e322985a474f0b249a2136ef6810b06cb249ba23f340f075a6a2476386eecd10d4edb0c03777d3fb3c9f659d2547bc000ccc653399e2ba97f33b50247ee29d44795eff1b970caf8dd99c0c68b8026aa6c0d4520efd9f4fe991d90339c206ce467cd96d53eb3601ec81a388e0acc48b4b4320be52539fe1689b48220ea6751d8105976dd47152051 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 121875 390 0x9e7dfac17bfe5e9ffcb6ea9bf0c1323a19fcc72a198a5c980f6a804c780847216cf0f0750f3d6bed4901907e4bb5f2dc382c3f5000e2f9060d65a43d771a78de42888b5dec901bddce41bfe9c45d851c7b1adcb3b6d08eaeea4afe77ca12cbbf70eb9f0e1cde802ae951e9494278cd0f8a4463cba98e03b094fadca9d96b65bd654334db0c1579a91876b4edd200224234425980b08e5fee0488d4c06c10676996b76e26de00c1788bc3c6176cbee56de81e14700ff8a1b73387b23af127de20935fa8a47271be48627beb3f73f9c81384ae5e194690145fd2a66c235ca0d1e0e2540aff8bac162fee3f817246866088c4faf23a5fc86d475deeb27d2bbac0e741beb86ecd71ff683a90a994af81a93bab4a96094abf882fa938cf20326e9d9191521899a757fae941a810a445cfdae4124f82c497805753acf1ed353b92ac6a898a5ad51edfe15dadad0832cd9b7cd5e9509b6c6a58621723aa29b675b24e62dee0620366bfd0470c7815dfdad0610b6433f4a0316385e6e3f2cf17931435b58cd27508cbf240c66f04cadfc0 (by decide +kernel))
          (checked 122265 391 0x2d7986e56864bb9d2a7c2fea3250d6e171d45f2fde87ded313849dbc3fe5eba7fe6458bbf181253420b02bcf543b41a9a9b2041116dbecbe1022aa198f445962c1b7628ff4b76141c4bdca0facf46720fcea42ae8ac5225ec5eaf9d641168f43852515515d3e1aa2dca9bf1fb8e94372f0220b7e9cc8e10b1794a67b4c4b016e3774d90d5061b682d47bcba7f75ff71f9a02a261d57b53391e12ad412339bae9dec6d4e4e7c7b36e1b1d04628e44c4281e86bf977de41cc3e778c88c7c812a7456b053fd8a55804ed7b699ff6fd7447ea8e1f4a895f71f6e3eea8dce4f2e2e92ab9f357a521eab4254b8c023c39481b5d1bc4d847c42fdb19116e2d08f6417cc4aeee4820dd5c26944802f1a8f925d2ff3646a072b1197bbfc1a4439028cbe6def897a2e3534751b99b67cec85402ffe65cef7d099ba323d914485288fab73e28e8b8319c3e0043ef94ca496d339f3bc98846bfcdc71db9020fa738465e0af29ede387549a5e54e51931a873f98a927e328550391f4247fe419715d583772ba3f462dd533b431 (by decide +kernel)))
         (merge
          (checked 122656 390 0x153829b3977f7372c826e923fa6a97f4bfb646d328734ac8816595117363264551c7a055588687d7fd371fd280dee0f915f3615d5a33bef2ceb18401569039a693eb156036498af026114e49eccddb34a9f0376414b78d24db0f4c5a2128d316a342f6f2fee4ad090de87b32097a09c7ec84f7d2e43266b61847f8af2eb3d1d4d4e05914d1b51ca025523593c43a4efa164ceb75f89e010977c69dc19f9bb7df60fb6a6f9a759da7530d7f56baf499ba7c84ebf447cacb6dffe485382df19b9769ce5288fc31c1791fe68131a3250eb29b56ec91cd517e97f10609e64e249201c0bd38d632ae32b30cd13fab932c2e283a3d7dae4d89a1e15dce60f5a8f366c3f9fb56d9a48c5f1b532fa121f46d37e90cf04b0900f9e068eeda59493d5e7bb4cb361db462c64ca30b1f0cf40a952836bc03b5182dffdab8a6df980799eda8ea39258c2e53d5a2807c18695a8e388e7d7bc0bd348f2f0feed45c41d903cdffdf5ea7c378e9882b7085f8fa2f5158f7edeb5dccef757d5032087b102 (by decide +kernel))
          (checked 123046 391 0x4fb932ac929546496986779ca36c21e02ee3f5581e86ee15a2e120969f89d7a8f1405f4397be827a09a22be7800397be617d8f1780894d33946aecbf7f7cfb64d4a5a179a7f57284d570a138eb01307e64f066f4da271360654d6b6dec5b773cdef3bcb57d287ff545df6e0e7223d8c9d1341ed2a106779fa96029c8a25dec95f8e0f0dbf39fbe461bcc373e334f6e7bf6a06f8c1a38967cff69853281905926bbec6d80953c3cfff5e0960d6fdd82e9308e45ed50662c7d00a22cf9beedabe6e75aee3adebe84622eb28f79874e365a6c22e4ea46299c1beebf3b778b8f9a88eb0833f9f7d0c2e8b8e3b62e1f23c1c83c507dbec345c8ef2ac2d0d4b0f21c3cd0c7d1f9b3ba1efb81ebfa50ee46c8e833c038961e580a00a000613540c033d26b0f1fdd9ed716db732d37d117ae104bef122d983605f8d3b7b70089dc63ef7ae16e5f79f334d5c5e4e8d8c6434f666d1e5394743d5ada56f95cc52047a93396cdfa1cc0a2b4f67fc89fe5c5148efff344c81c169fe64cc7d5fd6608d395c297d61f528e23b437085d4cf0d8fb2fc8fc930 (by decide +kernel))))
        (merge
         (merge
          (checked 123437 390 0x4ac6ef0c72212168c095c50b57b3040db18979985e652fdd15efdd9cbb6fe97d3d0026f326f60f0ca9b42595c01d1eb7470cee349dd85a830c6a9449950e6e6e99c8d27ecd6eb1bed4ebe502dddede1b8c01635892a16d5983e02331bdce0335e64c502a9c172d26c00825902149133b3a7915333c424a10f8aa7c0d19b0deb45bc25f72e36590919756fba7bb675557ead04a0caa84b49b0f687b36b253dccedc2b4d424eba5bbcd0e10593cd04729ee77d289b24f65685b84d1f4b8320736340810f06106aadf167d866e8ef621f8255389153a74ffac3a5ad2edc30e415e76d1047b3d67aad32e317801fa73ca0fc8cb75e18d440a85d89b37007c98ce9b67dba96e0b88f7545c5c56196804abd7484007ac6217fc900903e5c8db4f5ba2419cbee93990a17705205e57fb736c79d2e616fb6a21d7c26eaf5ff00b678a518f2bc80be4752996169afd0e2ba61d2664fbdd158187fc7f7d78e93630e21723410ed023e5696dcc1a8b1be34dbc367a6a0de742e33cf07116e970a8e6dff1979cc1e743581df99e26e04f7dff1dfdeec2e3f (by decide +kernel))
          (checked 123827 391 0x3440664862fe1caec748f526c9885d49f2736e4ecdf97c4603b421814cdc28b1887a68ead2a5ba73a7ad6b934313e50b31a0ee950cf45e96b25e8c71a7138e26285288087676086c2d011c288b53a409e75f7240305fd93db97a1650d4aecdf5b7891e57757bad409be8f9cfece9962e77e52245e44766ff549542824735c939c2cb4ee24ca4de9fcd503b6f56edab49f1e20a14ab4e573b8f7537575793a09ea406ed402ca433bf55a5aaade8fa6a69797b83a6198ba1bf072f273fd8c56b1be2bbe4f546b54b8a5f679590b0cde5df6f8e1123ee5831a3b73811f6e711d4714babdc717b977ce50c5cda12928ff3ae3d374dd07a02174dba2ba06c2665e472e1844b4cb897a0b8f834b557cc291bde4705376acd2fe1f40ba9071599099b340ac071a9f7d0e062d9ecf664bf14eac25c0ef87defd2d037bc4ab0a42b433d5cdf02a1f12fc7bb994edc15cbf2ea5d0dff1bd7c62825cd0ee7c719aaf5aabf974b86942e523c128cc6e3b10b4f74a9ddb3a6c1687dc55a11f112c4abf2f0888f8a09ef94f189a2 (by decide +kernel)))
         (merge
          (checked 124218 391 0x641aa86e5f2696ca1ebcadfd4e86ac4332e12d0e25e91fc6a9a9801108b6b7e2721f7dc8bea003c6c56e696d208c6b62f7bc75974ff88d52384fc12cd818d3f53f8251f80100ad99fbdeff1f2edf4fb08e113b100472a5b7b2ba1075a3ec90b597ee8f9651b9757c1f7fc6850fe44fe82c746453dad530642ced52a578a206b32ee4160c16b5d504f4ba93ee2ec87d7bb51eca20a04ef40417ac162c9630ed6da9cd85330fc4a91012a751f24ddc5d0793720fdff36559fe17e0bb347bc0afd4f7f32ff5c3b5c4954020da180f3e0990f6d142662ad16baf6fb994f7e0a8839bb44b6464f842aa6be88ac989b4d7f48e7ee873b98f363ff60cb80ddc89a0e367e7f8650ef190063f755d3a1d7ce9e61e6f665c96c0982d92009a43526169a570b62be1df6f3d580e7e4a5cde67fbc07746ca88e9729ae1959fa282ae704be27729aa1b9966214013c6f05e8fd3e3da21bf4244785d16719503e376241c389314df933e640c4cf6b6013a9d9a8df7d33dd69d409cd0c2ca81dafa1f29b1b7fd80a9bc182722ff4e640f8a5bc1fcf5bcb2bf1c (by decide +kernel))
          (checked 124609 391 0x201e18a029147465a3ea4926f63da6676488a9caa097135926aa793c83f1805057638fc6bb0741e1cea2fbf3c1eac1bec5aa02c528158bcc948acf3348a7886c63de0a7924f3e5223627dc4de54f2b7b57ae17778310315f8e883febadbf5e4ab660fff0990a0c00f2b2290d94e98aecdcff0d82f6c84b5b9afc2d864cf7d03717b5a4127ae01179992471bd18543512884a1e3f34c79587227e3e211e21ede1fdbad3c55a460c587d84f9436b7664f74cff59f7fa38d5aab961df43bb752e72738f21b03dc1b809671a2084a34f3a2d85b2cae46a0f237356cc4b57e947b52abd03a256c7043ef8f5ff38b2e4dbd54c144538a4f85c16370926f7eaa430b84ebbf624f07c48cb35bf9ef8a565dd10c60c496e6749b455f419459c7a8d2a734c3228791f2753e0bfcafad0e9e5d9ee39623892ce86699852891c4e67248c18c9d618ef200041844a54063c1c2cbe7cc7981a7f7ddcf5908b3cb3bc1edacea7993786639317bc0aa68ff9ac0a9fcb6d68461cf91b6c43ab2be684d326555b468de6ff384034ca0 (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 125000 390 0xb27b0e2636a9ac821a3dcf41235b2e728c43d03f9a58e9ea82aa803c720fa49065c307acdd2b169034d2c8af8a12166055d877a3cea594ca9bb3fbf71f52670b83744d231b9b800e94aa5242fc87cc44934bfe5b2a8e36da45b230da730acb9863d17c9d17a93376e4eb8d9fb889449af53328ab5c6d3a7976bcf9bb0563bcd274c4d2f94b1d68ae5303be1a92024f91547e8c4a903f958852f48afe9fc7199d21ed505fca7970f4090402c90df450f963c459c4e4fa9c6ebc4adc09fbc6032100f53f39d602a81f069cb30503da1f7a92423339a00d39124ee52fcf697f7d1e4493183c500f9588b7f37f6a10c71e7bda3a0c47dd8cb08f2248b814940177c5432b10ac9373d5b5683aba0b80b7df9d7b2d9683c7db8ce915a6aacc9c2c23855f9ffa0ce8506471488abb49a5d8a3bcc94b5fe81e169f7258d9da5be4bd13e6f8f26f92a3c1064a812cf09739c9205a9229b32766524529d1ee4a10d57f857f1b9f4bbbc141c73562fb8e11feaab988d26deec1d4f66a3c0 (by decide +kernel))
          (checked 125390 391 0x1096b0763dc988d26052ea84607ace0c97894fcb6ab529f0dab559465ba63d202fee0fb66fb1b200e11cae41ff2c92846777e70b152a43b19c8574522c79f82fe6463523d91ee3d82dafdfea43bd3160c54e8751c8296b01f41f72989d4d5a3771522a006b18aaf915c31b81d0bf387fbfb8491f069397f6066d05113068bb786b190f953f99984e04a4799b202db7ef92af0c30d3f4354338260e82cb3b6f1f138239ffd21fb15b73de78d2da184c50375ccdaee2c996d96543ef2afa085f79e0365b292b8c98043e71a40f58e0e58274f6ef901bb6ab12f4a3c23df2e47b27e1738c4e89e2eb6945bb772cf3f65a5ff29ef4427ba2cf9eb111b902f97d410b206f62c59b62fb7fd799622b5ad06b3d23f7de512dd71c63a55a648680b822cb71de8697358536aa43f057eb3434326ea17cb5ebb9aa1fcd4075c719d2ba3bfa2b780878ab5166ea93bd1dd06d34fbd9a23ea1ed2ee06d43e660e7044f25b7d7320981430f8f284f4f1c482a134954505780c46c0682dd1064e0057101beaa54592a6 (by decide +kernel)))
         (merge
          (checked 125781 390 0x10afa202d7271fb38e5135a64c29f87704adccdda0625cc93d80967944c36645032303b5c99c6d5984e32754f7d6442c9eeb18f0cb707bf5c8eb623de08ca46561e3a4a96e38518733f0f6063e3389d225ca702b4e83a0789b50d0bbcfb02df29312681d0e05a725e08a864dd13598b2e90ec47f31965f527c01a136ed3e30f3b48bb5ea7b878ba5d2c0151e4967073687f59ddef60cea13c59c6ea6ff9ed2e94719637a95cd12e957d86c2580ad9a1c959149ab99c8e9dff2b6b97db8106ecb93459811976dcd8bdae0d2b601e95f9969cd9ffdbe4a18596d0386826dd89b7917118f364e9f4e379dc8000341b3997f5b41be6fd5eaeed78adf3c842ead87cf724f921e94ce7b9a1561da5374f5a662b067fb9cbdffec86d697ba3755ae110a034e67536191df23d69bcc71fdc2173913ef44731e56cb97c97b3de4429eb823c8bac9b8573c761abfcca5f9114c893334107b8069a98b5e5cee286a641269fc2edd168d48fd8b91f5b67b7f86189145a2fe636516345f8dce4901a9de478fbc1ee8f2d156bc1eadb6f1e1239d7f6c (by decide +kernel))
          (checked 126171 391 0x70a52aac064cb186063a82251ed46d80b118f44d11d023f77e230e4f0175f5fa635b74b272fa451182197efe1cd128be0d696474998ec592b38c03ea013976393501334c0a15a9e77bf6c9657bc9cade75780f27878b5842762c564fe549a1597aeec2db1267ea854740604a63fcfd02dcf06ab990a37c0aa2419ec3df553bd65dd8142e2a5ced3b51f377ad0485245905c17b77fd9ee19f6eaebcf7da0eec6b34fae8e069801fc9f6566b3ed2c2e15a39841d73cc78d68845e9fbe2d71108260ad0a6c29930e3740391d9d9760347bfed3e75025029909adba75b2abb8fe6de7135536e56ad40b726a288e7446b8b919b748619f45f7ef67088848c0f6b3284ea5eb8f0bd6f9f017a6ca286f37bd0d364e7b7f126a858cdbbfb9fcd767486395e2353aa418c5aad5a8a8b9a9a5b1174549ce2ab6f9ddb26a27aca46b10a4be66b7ddf30bffaa0fdaf3eaa82ea1cfb0af1426ffd2cbee99458dd48e8b804a5475dfac8f445c9465126b3cb1e514c1be1ebc2792999ef087bdf39ed0ae84b18f34a9614abfae05255212ee40 (by decide +kernel))))
        (merge
         (merge
          (checked 126562 390 0x8b3170bc1687e367a676388baf96ce9ed8daf1b00b76d227f80407e01c1146387b331539260f38ed7b307c60aa41f1270330af0fa250ff7690eb2936516be9185ad1e5b7b83c2fcb95c2b77eb54e36a8f28439a5cb15ba7aa8bf907275dedc69a1fe2095332869191a9f2ad178be4224cb76264f8c0e2d45cf06cb58657bda3768d6754b0b95cb6ade213f70c4d9b867dc10decbe46b105c63b4405720ece76659282974137cff005087c033fac8356c84505505c70c17f6d6f7d86d9d43bf504b79c56ec8607471891db2109521a22e79cd1484fdb59aba3211605483f79a5e8efcbf6b1f27afc6daefafd69de26d8d1ac1c7f536f1b4df7b46129ffc98c9f74b15742a6d05ab6fe4a39954b5a1c7f20cc3db6786ec4a5ac9478401dbedaa56313e59973d8a574de7a182b6048662034ecabbff1ecb913483dc920c9753cedf0a0fd1b2a42aba3c30c3f5a8dc8509e1fb5a7a9ac08ca801d03dad6fbc7ec77a5f4465eac56257c9c1e388ac398e73f89993504b26d7025b846ad3faa9e9477a02dbad150e8cb80862268d43f4a4da4d1 (by decide +kernel))
          (checked 126952 391 0x4858e81528e44565a9ff5bd9eedae7e988cf8cad92b177433a1ed4262c4be010d3f402ee62493fdb627fe153a065e0fdd19bd151c185b4737abad2ab47c111ebab6501c44e7fcebbba58dd352f5425d5e8bf3eccd0eace316786de4d3fe2705d95d1a3ef845eaa7c418e164c6933e129c5a3f3b0b9875fd2e9ca79d2f1c8f33daea4d56d30923a2c9ecf77b00ac0d44b297d8f2ec34c59fe937d27920f9ec1dadb11038ab875be378b9027f9f1050eeeec2ca52ec020c4aa78275130560d997ebda2b56018782833694ef0c3876c7b4363f82afcda0a769bd4ca657d9d5976c9ff7ceee86ba67735f057e3046f7b26ec74a7953d2f3436c044d04c43ac0ad7645a00469b9911cd3d0a5ed2bc2fe60acfb8b417c1cfec593b057a156394da376d6ff7d03c1da7ac3cc4df274fab96877370714c93aac794fadb953b73a441e13f1475fb7e487c169ccb1ccd971131d284d2c4ce0975c66bb0868134e9c424dd2531621de52c1b2f92e11ac5ee219820ab68cab897fa762dce54715cb6effe0 (by decide +kernel)))
         (merge
          (checked 127343 391 0x2e5809c57100a73c7aeae53d9039d4664c57e3f482e998f8643368ff23b188879abc2e5b084a1a4cf10d409aca67447662631db394ed0676ebe39925b9633649e263167584719b510eec688f03cec622dd140c24cd415b62bdc8a9c9cf09abf7beb05af55b5ab2f729260b8bdc278e29290db8df659d4411c2729fcbd50c595a2c9efd1b948c1da3399a53c706975a75b0f20daa3599ab31160c228fdfd666baa5591596df8d0cb7a6de7bf8c04ee681468021e84f2d7916f68a8d682253ac643e18c01514bd721c3556117ea4b3c9b0665e95c78e1db6d4651db06e0b9faa0b80813331334aaa1e373e40a4d31812f6ddbeacf19169ada810e7bc1c0a3b90874deef481deb15d77a552bb34f5517778ca28ad6ac007826900ee5f85c9fbdf54726630ddf090dce01cf0a059385390b9fc723ba4d1080a1a62a31a16628313d3a875d1c49ac76a7260455b0a9493afa5e0d29cfc87e29d3623a43ae14977a0390fd07cf4b69482341c8b072c5c0cadd7d9fb2d430de1b407a0f7a64c848fd4c84 (by decide +kernel))
          (checked 127734 391 0xa48805fc3cadfa5b737440fe1f0277e45988f87f5b148fed9aa427b80d9b86c81c383f02f9f11018506c3b32f44e9dbad32f7eb636a7caff8ed942fac3092bf6fc306cd08042e69bd34f90be9f5ece587da2522a48e4d33288bbe12161aac4fd18ff5b5572de4f19ad7fe6dedd41e791f4c723f401ed5ed499192d2ba266d1f1cd647c7073aa05484195ef655c2a71ddfe6e36b57fbe4c4afda92d07ff6867a210e469dabb674e2f6803b117fa6af3b193c7f385cb88a8f95915514c126510f3675615d72285739ff0529545af8cd7d8ce383ebaaf26abdf0aec7fff49329fa35499ba5ac0db3f4bec9bceb0532667f9da33d6aecf50db6b481b65a3d9db79c84b6b059d76d3be42e6c7175a125885122696177729a0eea9264f2cf9d60caa7588daf381351af5d982a6fcbb7da94f7f0a2696a768e8d8f811f06357e669e7418f8167ddaeeaf099d65fd39d935e9a7cf53d4b79dc5f0cc96744a52edc5ee419d4eae73fea862bf101c24aa20f7d1887004759f396a5b3d90b0f78452e48511356c502ce6d96b061f49023532b38b13 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 128125 390 0xa23bceaae2b77b66cf524983fdbd444275922657157165c86f09058ec8ecf74745b879208e58e4c90f9d31a59192a40dc464d93571f342c91a3ec7df5fd68471182c2919525f3792c1e044fbb2c632aebaf49e69af0162d0b3dc03d11b93f1efa0e79ff245e164c92c4afc114736ad55277363151adc93cf213b99ccd3a0223b387283ae87765dc84ad5c9c27f2fb3637af914ee0883c36ed460e7703dfd9444ce0bb5887d99d5e0d4705de09f0b485ae3d14fe71b79515f151c38f81f540dfdbd7f01fe97c3525b67769d1881352ab3f34a7e72ea4525b8b18826f2b2fb95e5355cb15e3324254a689cadf6580dc7650f70ff3ecb155b1b01381d60f450a5a5556c6343fd0a0fe02e17afa4da07b1bc5598dde2a2e6776e7fc9e56a9436b7071c269de928ee773f4c1e94fcae12257fa0a4e6e3fb57a651d9cac318551579c6eb9434abb0cc4dc401e75f158a91b758bcc322a8a59dd4899b190679e77339e76e24f24f9308ca46205e4d41ca4c9dfa0e358c232dd45dbd5f54afda091796f0a1b2f0380 (by decide +kernel))
          (checked 128515 391 0x87000bde105e4ca8f90bfebe854908e2ca505bb6fa1908e2e591fc0a3118352f4628a9f3a79ddb00b90281e7511ea29e440efd2ee828fa456b8746a91554e000f9eac983b2e3ee619360420debf3d416816f51b1830749097772be8c9e61a1e065c6b4e731aae7259074973031f278a1ccc6c797d7f314d33302afd740018dfe02e4c5587fd4ba77423b19f5f741f460618713469719409bb4cd6fc0016d6922b1233f85569fbf55fdf8b7e60d9560d0e7a88c3c5f3f742a6548bd177d2ebdc2697482c45bebf1d6a8f8e1c7ff4ba948245051dd85cad299d4c8b350f340ac9d593d8a8bebda94d68a7035fe555bb21ce9fddd74a86d8f45c9936dcd9d72eaf3237bfe266d65a99d1ba12e4e6081256a74d2ecb562eb68901ce981f96723c9969ce9443f21894c997409bbd4c963b4fed232e579f60847ab2d82033fbdc65de03dee002fae3ccd06efa2fc73d53fb563001ab84a95748ce2e668ac2df3868c63f61a3302d8f084443420b5a224964553c93cfc2a5879cb8f9fce4694f369db92ddc74b6fc1e47c23262 (by decide +kernel)))
         (merge
          (checked 128906 390 0x4078d901607a4a7f279bf1a082253dde26172bdd41685d3c50297a50e23dd91ac5fdef69901d377ace93a039e85d7d998d3eb6f2543bb5a1054cc877b7c5df9344c4ff14f13327689209df8183dc631d2220ef0822a2041021c01af0bceb1d91b9da080b2060a2db72a4f44e66fb6bd3e6a204d24d102319f02da854f01fde661778d1ce544485d2d28c20cef93a5d45c38ccf15472d6a3346e5c3c66d234b321a166aa2c67a2dcc5c6d85b08d2bfeecdae645000cc3ed63a04176822f92265fa5aa149774b3e7bd76f611de81e2ad45409451090511b277cb83aa289a38438d4c72e74189481966459ebecfed0c14a2ddbc6227df84502af2e55e3b127508ca60bc2e3b9fc2c4112786217db724d39e644d6fafb941dae4eabc710d6230781e06d037b4319bdc02735a91a2d06657d1d0ea6f11c6212daea5d2cd2d21b829a585bed3d9b92478af3b71af2bf41a85877ae8d4bdb000a38a1cce2d8094596e34adf3a418324a8e6298efe2c7a162298de22de42e89e1ee580 (by decide +kernel))
          (checked 129296 391 0x5460636018a2cae8cc3ac08e6506c9c8c99684ecf0efbb0197f9f4f4c1f5df50ddc010655b2209bf6ed04b28652a1176d2ccbef1220c7c4ab2b7807fdb63c1c9404ec535fb97ec292f41a57d3ec3ec3ee2ce341af6d403e6812dc699a05221252252550854c702c2f3b54f3c790bc52066f375d2a7ca7d244849f0e20cdafa41ef592de20de25c0f0fd1ff6bbdd5cf6ecc3d42c046f31a056e8fd221af644f67435dc58b0d1fd1d7c8c14ecbcbe9ca717bbbbdbf2b6d0a8d46f87a549b966d667408cdfc121071431ebbb939488d8cdd18c78dbf7d8fea8be7a98b84ccbdffaf62b88b5de2cdf95f0db7a153b7ecd104f64f451db18253efeac7affd3349fe1059aa607673c3760417c3c15a99dbfef9e9d092de634d7b4cd07ab365e3c2639143b1e1a164307b0d44f69155eff35a1d6e1dab1a031cd5a3627c317cbdc9476efb51b249fd70a622927fc1f1e45009765dc32e25cc613721b60afd7218e2516265f22337e169f50adacb0277e159479f4926760ad22d826a43b56b5592000ae88e8264d96f340a1595 (by decide +kernel))))
        (merge
         (merge
          (checked 129687 390 0x743b1695c5c76c4ceda36c79ba5760350bb4de837702258e53610e0de5c4b220bfbbbada984e84c5c8f1989c876418765e614a9ab45e3e04c9efb43785d0703311d3a5888ee7c5b2ab5b20a5ec05b3f4bffc976f9f5260c012cb6f2b9ec2a327d5f77211f6a8502edeeba26212fe8199301565439773b5b8e25fe13be7f93888596c42fa83c15b74665fb51e899a601481458bdcf1329c829a27cdd91868b1e58b88e3b0449cbf0dea987e07e66fc920e352deb85521dc2ad69f5e8917eea2a389d4edda56ddc1c327cf8f08bfae0bce674e7027cc1677789b243a17af9cd473f620d9aea20bed34ee59458bb149896015bb63dea9363bfe712033b68abe08a531ec9899ffe80a84a36fde6b11a47f0f5ac36ec3ec7793cc870ae9139b8930bbd10e466c66ab14186670a095b9f893147c4672147c2cdbae4999f622f481f470a329a04f50542f03a87240ed64942248ae458f950b0854538b234231eebc027e43b4e594e074b8717d386e7f9667b896c0080e099d9e319c39fee101da6d098c76a53bde6c76748fa5e7c72315649fc62580b5592457e12da215e2 (by decide +kernel))
          (checked 130077 391 0x795a37495dc15d4fcd1d2736fc64d12dedc239dd48cb247c9a691f9044f8eaceb532da0ed3d601263f499312c49bfe661876c89121126f527334983ae008db848ebb9dcbfb6183dfcce4bbaa68e7b3f2571901094577e10224e514f9089087d032c1eec439a6bc4bb98ed00a7e64b3acf55bb4e9f69b60d2faa3e0e52a6d20ef5f292f90d5c705ec48a802d16f8ed523edc8978647c35bd203a312fc620eb547c555acc92fe4ba53afe3200bef06245cdafa45b001a78f0aaaf40bdd04b192402a90e1309df28c27ee40c71dfe055179c07d06541425e3e44a573910f091d1564553d19baab04f6f8a73948d217a8e06b944ebe65ebe3beed121fe79f419b9e66aed84c0e006e3a7907dd01e5831a8ab3f4c09bff97b1eb5f7c658ec5e42cc31529da7182e619bb656e6f6325a07f71991e6dcfcc7fc9f61e28357ddcede9f9e16f1e3a80a6e12b04a70e3e06585bf738502a0f4251ae12d0a2b308d097854a85a19c6a10b94cf1b2f08ac73cdbb3a6e528a9f8b582364a10c99bb4b3ea2d33fb2242d89bcd795f390df5dc455 (by decide +kernel)))
         (merge
          (checked 130468 391 0x2cb30b6e9d711f765a05c5e085264528a22cace0ebff1ecc52ec4eb0936656056cdf13362aa3a26963a0ca96f2e6f7a29ba92a9fb0411cb715aafe33ebd41b65a4964910b200a4dbf439abc65443b1349d9827b0403cc21fcd2d456d1ced39d0c4790c2cb9d4135139c02b23902a7a935328880a819cfdbcade17b3a04c1bbbd16f2449c317330d7a946c42ae08bfee32347084fb69f78f59a0e1a6610b012dcef66b1d9582b4d089968eaa1fb05ac6a362e59140cbbb1c6b9a89aa69fdbeaaa0790fc0c45cddedae27748a6fe988b8d79191486f5f08bb9f6405ae88fda2dd1942e5aac0683effc868dbc4dde5d4c4a3d81ea5bccb373ced3a7893e768129931d1c1c9e0dd91f14ced4604e1ffc512afc873fba6f7f65d04d44115ab890b67a4f8b059dffe180f66ee1f4f45e320ccd4e2226a1e870847b896b1e2a3fcbfb656c1241d0d874e1f139235c070df0194cb88e5d09c65c9accef3598d10dc3d463b71d6ca23b4a3ab80de2eebc44cb4d974e5911576f7d81d89b81c1ce139e4a048349d12dd3dfd648daba3d3a0 (by decide +kernel))
          (checked 130859 391 0x2bdf36fc667b7ef53bf3d0198f721a24d3ca337a13972cb0ff1050b27e172f8718c59ce6c09360fd83f33b8754de1a427b402f438d354024388d678ce0271989202b72531025db62e5c09afe5452eabb62ba26debb7d1d673d7cfccdf5d62fe0f160c881b37be46fcd57f8449cc859584b0c1990690d0f72c6d1909bbf7bdb9a45e55a14e9cb1d277adbc629b04b63a548c24658d9bb7f11d9f8426d08ca7b6c700c329cdac99f0291d6f4885b8664016968987525d499816334da0c5b0553f7b81ac06b9866a2324f561068621cdf5e5838d7edbd35c7f8e20246348d6f30995a9d71116a7bcd71d93f0388d11717c6b3d37a5bfca260a0a7e59f691fa066a45ae40babd26dc27d0931e49309d4bf855237d6dbf2debd794b4d4c1bcf71a014740044d65d07256f02844ea0dce112d0c6fb8700a5584e130b2a8e0af5c7cee00a229abf8c6b4ba8f5ff8e0e7e60bb256a5e387d6e80b120a4d15d8055c15bd5e5d222befd1542c9e7b0b3697baf02f3625b7d10764641db35952a310cd859a879e4cc3ca82a0 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 131250 390 0x958aca207940acd7408624ecf920a6edec7d63448774b783bd234b7f94af2051b739ca639a40ea2a86eb3544eb9107cfcba7d733cf8abe309549cdf4d98c9a90ee0c495dd0228352b1885781de57bb15a6735f766c8bffacd54a4be03a85890730a66260a44fa7bb6bc37d1cb0df8f9bc81ad8f9669f59e7840056211964eb446a3394fb269ae899cc1a6487eafff4daa9eedfc58482919adfc9278c2cc1f08414055a1a00aeada85a8fcba136159b0883cc98b534bcfcf3be3f6cb7eabd2df41118c3d83805d071061813715aa72ba508c48ba8e85f7fa139883fe4aa4ba88cf0ce53ff71c8b7fa6f5be6cfd3439125228e751dfd2e6731c0022f5434c2f69797f3d04fb64089a113f79db87a092bfc7489b82fa2cae14a7082794e6753bb12ca3a96dd707008ba00d0d570ff7fe5e34989d4baea2b2346c6294a5367cf8337430fa86e0137891b8fec1a0c41a0bf3da3c27dda136e0021f362ba3002c25616fba7630f861acfb169a6835b5405c6449e0826cbc805e84876834093c6436dbc213a3bc1ef4f3d731f11b7c542 (by decide +kernel))
          (checked 131640 391 0x129e93efcf32d091cb85cb78692e96cb86a584376eb87580c641c9b95edcfbad4c86eedf230eca373afa797b07745d32edbcb3e6e2f1dbbe920bc87f03f0c79d9f6d59e1531310ade05d147b9a990fcce6a656ec3ba8e5522fc8dec4dac4b2e484d6cd103031f0e952ea1104bad05d2881f64b59cb47b2b856cb7683f30e12bec86069092a5f0b018a83639b88b62d2eef3014bc69f2158c3a854e157a556396a05cc4c4cc204ee0a38f43d5ae0bb63e922d25c2c2ac5e17c4589508b957337d5e287c92bc5652fafca51a8364d8c81cb0db1d2405e25e2ae6e04c41ce53d17f955e80edf65eecff584cc7be8507fca4719999f6addb2eede08caea3ccf1a9851ada1ec4e5444179e67f3006a7a38f01c5a99ab492d08ea1abe4744342911da0e62453e69b962c41ae3049df3fac29c58b05f457048216fb105bad00ca323731c9a97116ec97e452206872e2cbc13e326fda9cf289327fd32e09728e5376781395e0c257bffa74c8ef18776474063a76b9f4c1a79f582a6b19f8546936d592fab605ebecbd866ff73c21e286c6570587ee92d4a646 (by decide +kernel)))
         (merge
          (checked 132031 390 0xec29fe39158fbe7cf5f6dd9f8188624fc91ab08c5517be035198c9307eac3187577b605656cee56b028b3312772047144c3b6802c851cf56656898037fd74ce15666b8d81774b26f0cdffa1c066fca6ae5cae955698c32b77339bd6c764a97b38cf093805535306c24a74b0b59d570c44ba227d1919d8f7ed18648a5fd239e942ddc48ef88d206ec47efd1bc9b83fc7ebe76c7b2561ea7106c928cc4fbdbcd43f7e1cf28b70ad2962904a6959b131bf37dd9b06d942f2d5b552a4d7b0bbefbe041dd9a07e9763045b27e2a93ea15b42dcd7c004363dc2edce1bad4d42d5e19389821bf0f8074b65d7814d86b99da17f6b51f8e6546b73b5a3c0d7ef47e3c00160bacfff2e016d5b7c6a4194660efc071e22c85c3be4c93109ceb37577d454cc6425cdb27eeac9e50a0f035db466cd891ee434d0f14035eae246b569c2fcbd33bf7df53fe7fe336a3161b602b4fa0bd91a9c7c86d9dba98787db7cbd7bc844436608f9683eeeb14be6a8fd61861cbe36a5cbbe8a7540016dca61a72cc1c3c283a312719f793 (by decide +kernel))
          (checked 132421 391 0x1b14560877cee2ddfa439337c18e0cf1233c9e782a63e2ff545a4b8910501f66081970dec76a3cb5fe835bbc7e06857bd0a1726ec2fd7cd20adfce8a6bfd869f371123cbbf2c9c674513520922b08140f131a91c2ea29166cda3d99e61135ce4986d8de0dabca9f5f3a5932aa22be4ec16e235b41cd4a14aa98e7edc3f9dac65a20765af933e1daec0cc1e792c8f443157a05da65b9a5d1f9ce7ba69f8c8ad8fb50b7cab2b117f81a9ea1c378a4df87783280245071decead2263f0c78e23c33749bc76a6ec41259408c42ed99bca29826016dd91a6276287d41bb5c7290546ecd67f6e0c0cc8559eed6b3a4014a22d2eb5e2685c1ef8b088cc21fe3b2da6253c421c5608face8190c5ea1833d81d6836f87479c6c10186018381d64f5d287d4a0b749b55bde002972929e68fef70fcfa75df11bb8f18c97901a5471c2df6c3f0028d031d84ee9c41e18aec840b1316e5d044c07b3635939c0c06e74cab2a25305d51f186bfa84072f68994592454c455878a33ee00f99143bac4c5300eab3cdef7b56bc0d10e70513 (by decide +kernel))))
        (merge
         (merge
          (checked 132812 390 0xc90fd5f9df1ce11cb962172e963625e94276f609a854f44795d753a675dabbc7b50e430869aacc508535042f4baf2a0755c069bdaa569fbc4b4a9b46be53755cd5f2677160890c009af88808bd88ba6ff583ad5a4ac0a6dcc35b4c9af6d73627bd9ad5a09034af82c7d1e327ffebfabbfc88a1bfe81c7114ef45c12142b032f1c4cfc964189a9fd41fb54c30ac5cbf1af1356172c268eb79843b794dd3e1aab0011a554ebe524b19983fc4a25137d02f36f46fdeda94a9a0802915a709e73c425f0fa6390de7c4a9c3d00832d9277333eb36aa8fe9400524a6da4fac4fb9cd7dd2e8be3a9eb9176b4e6681d10e3de5e836459959d21d4f40cb96a09e34d705f2d3c512daa64875c1700ba63352f975cf006e832e65d09cab4d70a0350fcf627794c97848ede34bce600a1aff5548a4130d12af1c9db9020dbbb7bbbc30b3a1687606c52b0593a1492b6de0c4eee4420d8e900c25b034e9dbf552f0bc6ade1708fc0242fedcc83642e53ec6f998dd9d65be37a4b77112bda9a3589fc8bd1ebac833e09d6b5d285a073b4a76ebf553aa5fbf (by decide +kernel))
          (checked 133202 391 0x2e9e84d106d2700abff5b6f3eda806b57b3dbce098e45d9ac4d12d5d1db10f8e1b0c1ad5622b1687f1a17b48de70290ed16f2e3a60aa602fa84390c2da437ca42f2827b5ec839f1a3eaa4151da6379898b1b59d9a68ac2151972353813ba818b7b3e6978699f3e818ebc3c29cb22a0e14e81e87c19219b94f3db496c39f606b88ed12e89d35a21252b40ef36cdc4fa126d0dcd9aa15d18ad6102b5882d6c414de6e8dcf050eb40eaa10ee356459ff88512b978eb9aaf2c84627b4369725f207a1c5a57fd5f2b54c6d12963d17b41e080ed7b58406634755aa068dea0c9cbe186343e536441e08c659d4e82a452877907bdd6225c9ba4621b5d93f6ece21531b14868ce3c9bfb3a622562a79336a8de0ada4ceaef9b45433e9ce695362781267b617f21ae104e4b0928aebbac2c10d5a40e3ffb040cdce988e0eb4375aae87defbf5c22095674a9d15b184bb5e03cd69ff80c2f3bc0b13ce2db2e8109f4d9a7b1011ced6d68b4a108522302777c64dc80684eacee5b600a9d57ce82ce3a6d06c36bc67e1cd3c17ba7c9c6101f0fad00 (by decide +kernel)))
         (merge
          (checked 133593 391 0x25abb4c7aea7d714e45669a829259449cefdafe5cec9e407ffe05151d763f59d7d344162d7123f109d694adf777076becc25b515b994618375f650d4c9776e389e4e71dd34a9013b9fcc9a1fd08281aad049a25a67994d8d39be68386134039bfaa5d5f831f95fd7ff0649558c6f065867cbb9f26080c775bb4cbb370df2d6ac78a26efbd9d1cde17933b01cc616ad12791aed1fa0be26be5101c1e4570272031c58ef8bf16f6faf523b1f53c0eb8291d7718fd63a7502fd2d677891345ab9a1068899aa84e41a540104161eef27aeec3dd67c5c19bc6d2b6357855297a6e4ae6df170d993e167a92fb02502f0a55144857ca1d8719f157370569d6e27ec85e17c1ea977db109126bb8a4f6b4e4f3ead77ee883ad6b916728fe10e5b24d504e7bb6b452e693e055ee63699bbb2c90ce4ac605e6ccafd32c26d1817ce3e1cd4574d0a6c33ff520f86a1cb11362e203eadc0523342fa7cb0623900fa29e1aa2016693fcd114130af71616e11c17490577f4ebae11704bc274111575e1e1ffea993920 (by decide +kernel))
          (checked 133984 391 0x203038ff57cfbb6b80f9f2fc5f5729125a290c0d890ba036ed9c2c2627cdb08a48bf5a313de2b455a7d380d5ebb02d07f785f194c93dc3efa3c76953a3eb962f41665bd83d83b72daac81a3fc8d6754531a9c599ca0a358eaa9ff7fda5db1a69788f6fde6d9b4cced471feee79b3d15f42792c64a841e30365a993df14463b2a70427f7535b09dafd5987a3ece370aa90d849253482e0bdf35f6c5a0c2e69f3d24f9a8036e44d46cf260a08894e70c2ea15d032b73a87025bfd94e646a6a1ef8fc857d8ac7839b9d8c66048ae8b80f97491806ed0526b5484c9c13447d5e99b914b0bbd9aa06b2a0e50b02b84d1ec67ff1f69ec12b59cee18444d8f4aa49f81bcfe0fec4d52f104c4c6e79e4049fe6412e82b218257252aaacdd615509598c4896909ac480c695238ef0402c5b62657f7ea576a659934954b4e7a5fcab847305b7501802bda2c1cbf2ed4f0be219538d738c49e6a798b643a9d8010754251a63ebb36f032662663500dc9e3ca388473a78f8f4a070fc5f95374fa0dba92c9cc07732088cdb58e5bdadad9f4662 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 134375 390 0x47f351503efb311dd7932c330119dae31740c7ca056a4d4c501a01e632fbbd736c5f1370d9ab3ad50fb8b35892304c8933a44defb5eedf8fccc3149cce291310d86d74af8dc8ddb0d7b157f838cf495a71829d852f1a39fa951f9044c802e787435a6366425444c09e7544c9dcc0e3ffac18618b465632cea9618a3852210342c69e68f5cf1de2d2968820528a47e33daedbe1e83633f614ef9989e9a21661ec5f54258b67e5a1ce4183a27532433edfd46fa00f7e934f4c7ec9b2544c3188845bfa96eb5d9add173483561f5f0973a31c220a95f7e14d08d1ec7520c3e6cac17ce39f73cd2e85a5588c728e23a248205caba1f4ab18277156f9683a71b935d765db8d47ee88338ef6a22b03b859fb47e28d663fa134d948e7dad1960d181bb20692afe044234a3ed5983ecdab5865cfea64e02ecd4dab4ab38ace116158c13bf6cce7c1c99f1ac35b5e9f6db2beffdcd1c3a28f129ed7303df6e1d4e2823133b1e45d308536ac278530931858f68843e4d8360beb4c2fc48c7618b878007ee4df0166ce7c4684e099fe5caa5fddfa75dad66fe1fc1ac64bd (by decide +kernel))
          (checked 134765 391 0xad3abbed79e966d6c9b4220bd05f7b143b6b52c968cb25d0aad8252ded96780adfa70e9cfae23f6047939d547a1d272c9b807ddf79bfeb50c00be09c0c19a723b74bc7bc81fd7f40823074d3548a4bb502e99db1d29efbc80ad9274cd4123cdbf7889b52c659fa5c67fc488033a11ef9869d3be8616ae3d943a7d7d10b88c19335e299e0d599705950e5d51af0aaa567d4299612b83cf8774de4e3d51b3adbecd0ed90118b9e990c7230bb22c173e1fc5ff3775df029dba81cddbb457774946fd9d30f13ee736bffb09b0d10dfa4858962f20eadaa8274c96516fad55b0a5cb72d50bd8af878d9d15d2a034266beebd97e1b5baabb4c4a7613d7a1a76eb417ed0e426954f079bc8c3a16969a164895418c66c87c527b2ee91b6f439fb3e86661864c340a9abb1fc8840717603d96a4f8686388b2e8e8b3ace970db94fe36898f50037035287cb64568ab15f941632f622bde0abe21cc693b4308194429e3c74cf022e1f191525d350988b451bb7bbb0a243ab5c710c82f2e8e8cb36b9eedba3fb31d82fed03f2c5d42b0414bac35 (by decide +kernel)))
         (merge
          (checked 135156 390 0xf16ca38c4fb7023050d48aa31634815b8d109bd5ee08ccbde2da515bc5e62ef0ce627116f508047172ba121498153b3b3e05f174d05f2af9452070120c8dead63d8e6709c1dc40888355931872d00b1f4423f6b7e94eeb6b01b1f8d4edb0a9b26f706506195c150c07f94db37a289e1e85f67bf57b493942ba1c71cdf0c1ca94d63cb3cce80f06d0629a2a4eab14dff92ba6641fc5823d4e2b1ce3948cb7ca5df8bffa2af16e1749cb8282c79fdb39b5265bb63dd61cbac64d40a73c970633b393ee2e268a860306b151aa8dc584f4506df7cf65ea5d9da6c689693106f4b04874ba5b2cb34456034d8ce09831fd3ad32982211f7d886b09af5bb3242cb91e838de53dd250ca9e3c8f6c31b422fb6adab04406f0778e549adffaf8c43fa0b9caea56343d89e084a9fd4a6404714e347709c28d5265d8fb6ef9883d5d0e801e5d0c1b6e45660ea8cf340caab133826952a02c0bc4f608423d9bcec002a6dfcfa08de1eaa9456c4bf627249be3eab1138bffee4e2890383abab6c0beb0ccbaa6c8c7cf7aa87bfc6cde31 (by decide +kernel))
          (checked 135546 391 0x3ae5358a3901ac9e9aa7fedee0d0d2f4c7fe5d6fa6ec331dd3cf4032de9b1f340492309086a0f2247e763e9d8867b230546693f048b39aa28dcddcbf20645cec8cf99351f03b3decea781493b62bb7d0972f45dc5b0c303337ec78ba426548fa36de46ea3630f96013c589755bcb2f3708c9874d8b64c46be5dfd3b7efe3de48886a8cd7ace660eba9fa6011aae58a206787d7de27f54da255ad646c8aa5d3816d85408701a31db979a709559517feadb539dba887a8fd2ef4e8647b0c625a46d68c995399cd461d02b1e63be4d1618b4aac490b74dd36af7e3636cf92e952050c16c0c9f693496c2095987c4da090d68a2cb6f7300886eff936348efcff9ae70e2d2b5e7486889e2591793ea00f50cb271da25596ab6c88327e73cb4a08dfcbb46e57d3fd0bc18f32d4b61edfe4fd620d8af5ab8d959f1fe59dc96124f463f61a5b91749810766714cc337217e92b75711491dceb36552e1c311d5094bf5171a3d895fe12a4547537360b91f824bf3ca15992021aea79b6b5848857f34feab40e76fe4f18cb74095a6480950 (by decide +kernel))))
        (merge
         (merge
          (checked 135937 390 0x2a42cddc7c2b49877250c0081496493bf7956a673ffe5b525eed026a880a8b290eeed881ffb050a092a55aeb741e00cd0b1a9a2ce6dc103c28cadebc9b2dd979baf57d0d627251874de47f8daa0cc8c1a22e9b189565ac5d437b1b9f2499ea61ee6facc07a36d01fe18265fb218b2b41aa32a72d07d439f11da917b2876504cea8085d0f6acfe7d0ad27dc8b1be24dd8c7832b38e5256522a40b758586aab508a8eba7ed7ec3247520bd5e9be4de2084e5ff0d1131ce814b7d55645c19331ee1139eedd29c9f91af3977122173f674372dabeebade394ec0bb13a5ba0a382ea37394b799360e10e1257a498c75ddaa4652415d76b95161fca0fda2068ccbefd97198fc3e874cd926ee51fbaf45cf38409777f5f0b0013c11a8ce5224366345a6eb7a29e7428e89a157908b0fc9c2bf802017999e87e4f9b910eeb080a6e6b5eaaaf9970279ad30a363cab97d31967555becafb93643a040ed572a8eeb3da12c8422c7c2eb2761ebe9316cdebfdf29b76f3bfad7c794e62ede41f93487a13c29392410347f61b48c13f8c24926 (by decide +kernel))
          (checked 136327 391 0x154b251d826a5494db4040fa3f73177aa5352df76101de1eaa23bde9d050dcd2451813a84db4cd8dfbbe0fab43dee25076200fc0325110eaf799c1a54391123a26471de9076972fa05db96992f521de855e317e7ba0865c6a62abdd2462a674078fd8746a5159d657cdce5a225b28b4638ed1099cfda4771a2abcdd2f7cbf293240d57972e88457c21dd2dda5dd11153a440434e03d9e3068ca8883457f96ca01a4bb1477a1b66bdad54b44896d787d9b6c362c6e717d8d7803100fa29cc7253f194f3e83557dfc2eb4c9ab8219116724972a405046f2241865866e93a88d9ae89584280da23794b84e187bd1207dcb9962e3aa237732ab55e45100434816468f4fd6752f03db3b86da308e65d56befb865bf5d6e4f0feed1121c024cf0f2a63c81fbbeb149add89495711cfbb0a2005200c16053b7561d506531792bfbc3bdb2684dfb1b32b65819faaff63bb84ddedab5d93332f78f03ef0801e049b74d102e5d6dd7b7dda3b8be9c90c8cac8058b682c408e0bfd7e6b5424ef3252c2c26d61d580a6eb07c699f5a94a9de1182db15a69ae0 (by decide +kernel)))
         (merge
          (checked 136718 391 0x6a1dcfc8fe9c594bf3bfce5cc952da849a1058808964efbe1eef25a122ba5999c83a86a936c61bd5f80b742ed6508fe87d99134b297de2aa8fa10681b8fe52e8c3fc7b3e640f27079c1a3153a85368e13da58dbcc8945e3c6923bacac358555f744f547087871453d1c052a2480c0190ebd857c2268d00dd2d39161c14b2b6cafba05b971034c81ab2824a1f73b8c7de1bb7b56edc663f59336c4386f34a8faf3cdf412e43a442f038eb9de679c7e00912b17b22fbd72ba80de51f0ab6fff2e3f9171053b8742d59d7aaf74bd2e7233ab9db04ef3ae162340b669cf290c11c5d007b5cb58ffcf6a4a35da6d042b8bec9401b1d58b0219e39bc1455e96f56bdc77efac62349693412034e6ec5f414f75c90206dd3c2e77fb551511164c273fe8f3b1538ccc1aa03e50f6ca148b6c18497f130fc99517efec2b08103d56195219de297c945140e5d2bade773c3299986b95728642ef83a5faf6355ca4e3bb8a64c03ba115216bf1d1b9cc21c344d8a4a211773febb1d67dbc0159444afa9605715890e013 (by decide +kernel))
          (checked 137109 391 0x13ce8696498eda1c34168e35f67fccbf449d0950b912b216e1470341942f361d13350ae78f4613e49976e2d49166ed95bafc5cdbc465c7ce4a15feedf9373a31a6193d2813bed9ab0ee323bfcc18f25d21e7b17302ee659ef33314de64ed9a253274cc03ec7952d917adf0b3dac39e5182cee95a852389f8850d1d412619ea19bc668dd03f9016c73180c8c8635f890c9bbc60ec7817ff2f2bbb71cc6e17b63bf3408552a3f51522dea55f550f9601fa8d5445cce76bc25bdbda15f3fc9398e687fe46362b9b5b7a64a0b04b31a6baca5051c15c3fdcdf544384e0eb3c478c98b8b1ca40887a72698668de4c23e4b1422c4485737ab30c93f6c4c37116296644718922c83b293af9edd91899499910a8ace82a91051f4e2d819cbd65e044351e56f8d0e77eb5ad6a52c71877822d7211d02174a1e34cc4b05ef6507abf5121b72cf073f3fafae429452c74cff58b2af8ff579564503ad5c516ae20bebc57330ae205ebbbadfff0c6c99ab546c8432e8fcd73eec9f08ee54a6f32754b4485ddb324840ab274c2ab77d748485bbf85bee8f026 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 137500 390 0x29d79ae5ea8af844a514f1a45f7a70c02d5f0f885d02f3e2e1b26825e92629b6937319b08887c70b0e9f55f48f2028f3e09477de96ab74d1bf9f34375d09e6e906a2a4f61246fc4690f95f204f877dfb99cb4541c0e638d298c8dbf7b217ffdde08a0aa8ea315d0300041b46507300eebac145a143733c57a2719c9598730876786f396c5ad3a91a6b01e50b6c948a453092a66db22dcfe0bafdc9f2b2e5949928e99bee59b19360e12ccf5651d84c10bba21ff8c31b36f436aa3a84b5f5a4a27d4fa76ece8f9fa633daf423bb2cefa0970c7ac5c6603edf3a095fb2e2e8b4b47e3e590cf85b4a21237578df288ff16d4eeb75f58410a5d092d887614298b2e7b41cb066596eeec09aaa7d744b8af3698c1bfd203ac27a59ce80179f72ace04be3acc91ee61f7a549f8d8ec62c4f2a451f0feec099baec6c635fde7b5b589629a990959fef72a5b0e8dcb056bab282986675bac4d58d785a85a37ed4256973f165581dc2c54bc8445abc5141b5802dce7db01aedfcc35fbd616e7fc15e72601d997ee330 (by decide +kernel))
          (checked 137890 391 0x1913310cf33e8f6486c6d205edf4216c585e3059f5e965166f3236cb5ed0cb2761f22d86d12ff26dc2445e7aab6e684647676156553a0b8086fe3ebbda51ebcae7959a30e7d38ee691de10c21882a771fc80398b1ac5df993ca13d1e9f875751d9891f33009e37d9390264c9b2c8b39b25a1eccf1652fc89fc0450782e90150a8031ec209e554583412f5b895328f013c1bd5c9f104192b3332ae36c5234ece99880e7d9bda882d9e4ebba4e151f0b321dfd644fe1a4d62b55873e794856d948b53ef45a3eca1455f337d3e1e05d46f5832b1bd97540a99954276a97056c0d9f7179f0493bf9a0f2fcd248b401efea36f5cdbe302b6fbf4a3e64d1ba6190a25179675959bb3f8916164539ff5737a9494fd824b0d0cf9bb2f65768a17b8a56fb24561f9670552d81e01f24d1629a1574fe1c7e86050e6c906f81f022824dd6d407f207b41f467301fa0bdc9fc4de6e8599329f6ece6e2888d6bacd04e84474521fd760b55e5536b4de43f2b6c402e8e80828df289dbd88d90910bc91ba4814d5a3f4a096b789d094e1dcf449d8668cdb07fa2ef91 (by decide +kernel)))
         (merge
          (checked 138281 390 0x1fd3a5d7f3dc8b9b59bf53dd8de22c439bb0fed7e3d528ec48f3f14e346866d8036fc1981a99b727340cb9870e8ce33be2b5bb4a299150de462745244fb55337d61af31ea21a299c8953c97075e58c5a8c33c312361c3891f79dff079456aa6dc76afe9f44ea84423f916b014f9b0fc3bd110480d46169b32ab51ce17c102f233ff8bed431d2330617691447f6c86f88f203cf595ab7d492709c4dc9324d7a3f3b37f21eed35dd4dc2cfd665b04757f2f7949d595711a08ca52d70b309d4b7a36b6917bc3a76a13d2e166cf818e627ea1a830dc2038e863199fd5e678e3a31cebab36cd8ac7faa3d8a527c8ede6d35fcfa4c91f56ab097c6558ae298293e317c5f8c800c1c6d5d69cf900bad96e456647352e1a4843d09f304496a817fffec74eb26dc9f32fb8d0fcb5bbb42f787dcdaba88a664fcd38ef4c6e08f9748ebe03e1f5ba51b29bd5a1f90ce42b7809c48da3dae0f969ddd6b00a44ba383031f91a5f8fbd6e0d2788dbe530ce14091db93a8993be802bebde5ab18a41a13adfe4 (by decide +kernel))
          (checked 138671 391 0x211929590a5f4dbc911b9b19e950b460dcd75857268167004d15d22a52acde2ae9fdec982a6fb4ff05a30589397c4d57e9a5a5f53e6b83fc8beadd6d6e682c0d35a3ccd1fbadc9b9a662e8ae54c39ebb5cc9174df540f1012f67b403d428ed500ad98ae0693b4de148d18b322ece392020bba50365d283a2d78d5135557c973fd09755b427b208707c405a4cb6de4ed4889beac36fc6ae555acb15f5f44368e3e56fa7b80c8ca220d4c2ab901a6c2e19177f4b1fa6dc1f3469109209d540c7f7d57096603a03c39fdebee34dadf9783d38d93dd942bfb97c8703e051e16ccc0d2f41ea348792c68d8db7d0172802992d98473083307efc917f876596a3c2e897a6dbb3dd9c51e07694a3ec48ff316e211d28e4c9c8f5c5bdf059a7c6e9d572bc26c79d25e94f93d7c3dc7ee62cbdd7a9ac537f12eb46321910e63067a9c1d288b14169967b47978c974c7dbf8f6c091159211618a8d9bd329e6fb59a8d7119d28aefa6ce03b6dc95b77bbd73e0918ad9ea2b72f910f2e523f2e685e413577a29d84581f8b6452a6511e77d1b539a98a22d8eede9d6b3af62056428 (by decide +kernel))))
        (merge
         (merge
          (checked 139062 390 0x71f997f0f49ceb28d7a56f898ad1cf9be4f8abcdfb8eba76a43be4513deb84fbfc2d515071eaccd7fbfc627b17d887de426babb91dca5ac3728ca7c70aaddb80c75c138bd3de52e9932cb5b5daf5fd3fa4f1829da1fcf3939ff8da220d483a33e824b8f42537b9cebb3a55e780c2e60b1a835d44f394dfae400abc322abf33e877b7d3578daa18b884e8842d990a7e11ec3908265fe66012f144ce64580c168750b93ac75d16a1bb7743c83327d0577a6cddd6bb6e205e6d3e91fe12fcc7ff966fb6081ace63b8aa68a825e12f67de502faa873cdd984450aba116eb0826244d1b5e376f6d1933bd72662b86cf8dda58ce3eb053e1fb7d10097cc10e496f5be2a55c9f80462d47f1441c719c1c2560a13447ba5dee0daedc89a4100445ceaac5400e2ac495d87bd440e8994911dfb1ac0c47d6d82a1d19f44e5c1a16ed517eb7db9a117d54a5eb1f1b4348e503f3982db1fdff58072df8f908585f671a09dc1a5b2b9f2db41dd221184957e3c73823684317a65ad7211e7e1e979f18c81db275a3b6622001e18fad5f454866f2f9d2e3d7d68853 (by decide +kernel))
          (checked 139452 391 0x3201c0a539794a2fce964ee1a7d2347eb0a0c7b9293a1d535a9d8edaf3184c1165b9b11d9b4c94a685209e3b6d6e63c5c135d9325956a79fec031897ed5154d3b2069cb50c4902acd92c486ad38d216edb4f339866f7edbf588bbfbc9ec02f8ec145e7e15d58a3b0ef0d09b7a6204466591cfccac609f6fbc16a24b2b1f1d22cf8847d3cd1bf493a4630f9a86a7a8d4ef980d3131d0e6df93f829b2d83fbac124c196a8820c07d9bb027b913499e417c89acdcf4792968f67365742e0d90759023ed98ff051a180335aaba427a4fb844ac69ded8e2f5c6479413ccc32b67bd1e8ec2db7057e29b8b93c9fda70acf7e080cddf97885d0c301132f529321ef8fa450fb4d81aae3baea37866e6ebfe44e6298793cf734c506d8c3e525427fc5e2379b6e9837e370bb07fa5d148d8e99e81bb971ddae58484ff48bfdcba3035a2bc71d95ce1093f794d12f4e624c6ffffefe28a833c3a1dc609051ba6002db636a8151b3ec6cf4be52c7560e1c65913d708f535f615c03545dccbed1527c961915bfa92f844228bfd269b27826 (by decide +kernel)))
         (merge
          (checked 139843 391 0x5531c5a0c79fef7d6f39b9dcd3a4e76d5f57e936776690a60cbd8b5aeb96fc4f05a3868c5db97f0aef763e22c7fdc8259953f9e03df90545b7bc10ea209f6249733559fa5019569274a35df508c033fdf87b4d4bbcdafed505652bf57738c77b0350c5be8f19047d8afa411b54b0bb76ad8a80aa8ac15f3134860199afd18129ba69e4d1ad68e24b92800e04a5bb87d0bf296921a4b7b7e6a90436777f596d5df9c1f1104ac737d539f8b6ec2ba1b7d37937500778ba11f358b4d1863eed24621a0170b87522825ff9c33b4c6d54b1c32bf5cfae893578b0562a07c6ffc691bd3a21708559c7c725227338651d45bff8c127d8308009bc1fdc971cb552dffabd56ed25c076ddb2ddf3ad83d3aea8e8fb9647fd9c4fa4f5f67b97fb69e4773621f711dad7378b7ea4f5b8600702bb94f0c2f01d29a8e1f2454e194555315ccca7fa06e87f5e4d5d2e7c8ec26246d92e71280f1f4c5138b683abf203874780776b1a966e2998aec1ea3d592c664770cd82e6c73079a5a9551c6 (by decide +kernel))
          (checked 140234 391 0xbdd404cfe32a0070e3418b4c37d06c9245f9bb65c20779de65b9972e9663c17c6c7050846ebd2207a3d668989dcc1d4e318d7093a23dafb3d55df01d643d6f0e02376d8df9f7ec6b4a2d10fbee52436045b76a77307e1fb084b73de3bf665e003c1f3e3a311b0de0b74583694a3eb0eb8ed6609028a9556e8c01ecbb3ce43300f18974e6e715572d956a30f18ae78f5e23b9045d065ed97f507987cb8045834935b168045a4a4f962f473065dc104944bee89f16853909b3ca7215f75985418e1034a11c63693d5d4b5921f77e14a7d1a0df9089f88674fe6424d745421ffe44ea441e47e0be6b38e49401e39d4e7a4a855b5b53d3f348d884526cabba3e0307f2d2e5748eddeb51aab162f9c4ef6c33ef93a5d63d4859e4637514e35837e1c7781963987f9092f13aef79a687ed37fa30e284c83fd29609459b7ed5abe1284f6b7ab1fed3dace47aa11241dd3b939f60906fb6626a1070ff12f9275d3b18487de5519fae074814e71f86baf214196974841610d3d1013d12315ed93d84f3c9db6cf0e3047dabe280 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 140625 390 0x44edc711e960257e9f5d3bb8a612b6acea98c815e6cf9e9116b57375d9da1f7ca5617f5b39c4dbab394554ad619847e9ba9e8b39b713723544bd54fba4bc8f8ac2b58e6a2ec0d9a1943b7fdd693db52c0bae612be3cf32ae7d4e516a8e161a05780ba49729fcfe38e4212ae01bfb4a2f13cf8d5a3bc9db047353b3a5344701ee13162a61a6b39b0db4be3f76ebe086ef29647ef83494e912f22dd0f70ba85d44817f20cf4752ce2c737bcba024cc8fb6befc3047aff68019998f023abcbd8c63b1b775ff32470489ae548cb657e740bcfac4cc17ed7f18719a39339f70f72c823e8ed446230fe0da187c3517be8995e881e3a90b7e63d21e1b867a19025113c0289776d6ae218379fde83628de05b962d023be79838c0070e1c30e4a51db95c126ecc3b466cf230f6f860034ac2f5afbe15c700592fc25fdf756f5aff5289e15aaa1433658adf4ffa9ef33a5dc587965cea90ffc01f14ca5271212121b8e2835d8b2e1505a1e51e105b702c43b7d44974cc183a244e4cb715b09f475b1e807b016e5e6d7682e873f2fc5138a0 (by decide +kernel))
          (checked 141015 391 0xf347bf8cb97067c73a0922d7ad0946f38dd147bc3c3a1040994daa56c6264891887edd5bd9755466b7bafbc498ba183be2da3c021074637ca270bf8e3e036b1e3263921d82a49a71b3a61366e7341cf53620427292420fc6ac061f80430a979087628afa9aefafc01c2eeb0f0d69460133a6547288fd8cf9ce1cef3aee4c68bc774fe049e2917c63deeff387b2421ba4817628b6b5c4f51ab82ae4af511427507ebb534b9f91cd7fbc22f3f18e7f67097271252338d7c6468a5a09d48df3caf60974b467a9ebc09ea2edd34453851d1ddfd2faba467e4429e9ff6b154b6847d68e5fb34bd8652cd5c4296f3fc82d7476e08e43da5e0d5c89b7874e4ff498dfda7a441d2acc51726f77d338f77e97e79bccdc071c8d1963f7291ac6ed9e6e2b2092149f19cf1c1e9768bf08f697c31b748e5f436ef0ab18304fe2c6421a5c7e3f9e34eb2549a7ddf7bc310d3ce345f73a47bea0cb0c7679f4ceab43a20b1c51642634056fedc79e69b9b82faa000086a66dd61d788bb5b9e35d1a3b96cbe18439b41573ab5acb94afee719259e4384fe93a12d02d6c2 (by decide +kernel)))
         (merge
          (checked 141406 390 0x1045f1615094f031655c6a71613038e47b2d5dc279095640727e2690a3199a9344c253bd8dd85de0543ac1d80fb536e4e036c6b2af2e431e230f6883a98d14ba71aabfc07f04cbbfa4c95827d57d8d53f46d6d2f93ded7009dd27997783f8d2e10d7a766fa94afbaeed63af0313a9a540cc07b244dd004ab61bf14be14256914d7d78d06d549b93f001377ad1106da2ce85079ce64c46075fe30754c202088f1b121377ecb0e21665e77fecf5923294c827f369e7dfd87008f8c687e7d1184a4ad9bdc2f81f670874e94ebc189b7ef68ffc05345d58844afdb03957b3905a0b4772f7eeed7e846030cd17539349c223f3a1602cf78e61704ad9c8ff7711227f1388ec3090c018d0c1a89951b1575e660bfa08bfe8220ff5de2b71b8083a0290d29b7a8f1858db8c326eb4dbf9d56a8ab472082e1ffd7e51177de1076f3f2e7d0ee95406ced7cb2ecf08500ff61f5329d4eaf0afe430c9c7333b51ec385aa74438632468048c485e429faa88a0214ccbda7366fab5f2eb35bdd70813c7494d5e4ee699e4118e92ff7ebbdb8db6dfdf9b2 (by decide +kernel))
          (checked 141796 391 0x106bf842198c32b84d10e10606391b555b332550141ad42de8107d1810c35ce0802aa808b7a432c57ab1d4ca233b638592de5f9bb274f4a74fdcb235f788b000b0203a40d149c06abd720f509744a0abc40ac2bf70883f44ac0e5a13a3596f53f68773a856e123e2f971be3ae3a36595289acaef0aeda4fed7c72febcde49e7a62bd35f3badb7be26260036b2c28d25b43aa7b1dc7106730017835d6b47d457a459d4e38df8379ecc0a046cde428b20ddaf141bfe1cba98e4749916c210d3d1e4017e312a72f9b6138c445cedc9621041c8cf6e1b21e461425ad2d9b9d2d79af41409cbede853ac187b3ca5c0a1b01ad328b0c963ab956f6cd6e79f7f752f19826421f2d501273955b3dbf7ce4495b0d196d3b1f41f3ab81f71e2be869a10b7543ad642527ac3828b35e64fe4ec7b27c1a32e184c61374de3a9ceff279ea4a561f9b7f8033a5a0547dfaa317e1f5f800fb758440ddaaed87ec57a72278ef64e04cae5eebb019fb21ade93feaa3c8882ab98430c18183327b73 (by decide +kernel))))
        (merge
         (merge
          (checked 142187 390 0xa17bf8226c9c6ff0244d076a5806fd8271b4516b52bcb520bf59f854e7080a7be2e1dbc723dc2c54f971d0f26ae9053d2f6a8401450d3cf9fb47237a6c71368ffb994a8a28fa64413a5469c329080fdc8fa4db8ec943f68eb9617e6f0cbc7678fb44075103b838b2fc11bad30960fa40150b1ddcf7db21cd61502c6ba22a958f9912a973305f8165e8efc585f9949f2f706add0c978f4f4dc0d8cf5fb14d272353f95e84a4901ce5c26dead345d1bceef4fcc4f1535740762df3d1c3f787e5126c9c17ee12eabbda6b35a9a1ef256796b735f35fc138f909026dc172dad73fa3cf913f230fbe283e8e8eefa9796b50f19d1a1cc1104f367d752369996ea1e67292b2d8fda690c2d373342060dda7df6a1d04087baed613179db262fd885651084ec9c427a1c431f4abccd4710a12d63e769943aa9e33d75df0d40ccb0f6190825746505dcd7032b5604a785f187f776e5886682071bf089fed1715401a33e3be8da6e1b7283b2210424eb930455129ff47cf29d025cf1e058cb9db2fe461657e941ceeaf3f193dc2ba06db4014bb5fefd49a788ba310b1440410 (by decide +kernel))
          (checked 142577 391 0x5f67de416d9a670ffd5ef0df0aa69254edcd0a1f7d7659befa29a0165590a718e7fb3005dbb3d4f77f9d80faaef651fa439223cbec25aab61f53734a0d14acf6efd2022ad817b69c8b122f9ce31ffe548e749ece3f151af5b30fa21ca153449d19f6f4c274b641425d46c2894733d1eef0d1814c426fada2a3950c77ae29f75fc29f4c20ba6f6e4694c476af20996b4800763b1313f1e047b5bca0889f2e72fedf7ca2b497742a494ce7cf5d75eb293c0c51970f60f7e7f98c1b06e042bb2589fcd42f84d7d2c5cb200a599ff532990991babc68fc0f36164a2c00d2feaa5ad59aae16ce448a1112523dba0f786215ac99e9825af8cc84f0eb5d4bc56ec6c73664c1bfc69bbccfc80b3262cd805c142d75865b9c76637f264bea9d09dd72db9f4fc85c704bc058ef4708e314cf1b805203a7c57bc56f327165f32615f642e78b9583b0edde80881622697616617035817273767cdda40b64406270a2273224a35c94313fbec30a11e78a0e2b84480002e587fca8bf471191ef3b2f58b77f6a5eafbcf0e8630ac799a4d57d0 (by decide +kernel)))
         (merge
          (checked 142968 391 0x4b09f70d0fe7475b9f83d3590cbcb9a16a4de4562449e214ada3fd1b4b3046616f0a6f9c696a7cba7a396f7f6ad067eccb91f79b4918d6f2c8eeb9df964a172d72d2e81c44b7753f0a349179c96af562b3c851640c92ccd3a8bdffcfae6abd38df757397a5cc2bee9c421ccdc7d4327b73d2fad431e321d268dc0166f218d24097459ea86528de8f922fac86d0f47c0ac054e95b899e3d927b67b2e56a6dcb4ea53d23d3cf93020a3f4c9afbaabbdc4c7a35b337f3805a3134876d1b96ebbee54e7c97bdc68ba8dea38665c69e17ffadbf5481f98e11fd3ee918cdc2ebe66b9e1952e4b495208c4e967c7798d8697e33edf024d3a1a838a2300826cf4bb5f298d0753b12f14bc11e74e9a46e7a2f634c6cd54103bdaa45791a3a8e1b10908677facd3731d69d3c47a42f4387b568cc9c80d420b3b3815dfedd9832c1be615243c6cfb5e115d0ad39e40df94911cde13be727742e949a4f29b16318da60a4265184d8b7fb6691a1981bbc70f8fd0039f25190e36b2e5102829f5bd926b65de22741b017a328d686f12e9c8621a03552b719574a7ef54f2 (by decide +kernel))
          (checked 143359 391 0x701a3ae622e63c952e50a8a31627ec0078d9c34ab7bfe061e0626aab1734d575cc75d8d693a8cf3a4ddf35eb6e092a32a6c2d3dcb3c35c23ea3e6b1c1de8832eac6cde913fedd17730962a4c0b5fd9c570a19abfdedb501de618aafb0674966a76dd1f2abda64c77830e82c0b799599b9653af1a508bbf76d79b428db19489c225af994327f6c9f719a7aa870f8572f6baa6b57da92731f4f736d0ed842bc7f0f18ab6b5cfce49848ab5ceb1e42c504ccfa53bf1d3fd36628eb23c429e5dd5c0b5e2a68447de4072a05ca49bdc01cb1e21b31c86e99ca949f60bea30e05ee955e66a7df690d746f7514326bbf889c84d11e57a821c43c2bc69238950c171c8133284628ffeac52435b35701445a5c1a06cee52e74ef720326f89152999f8ef1dec9268995a5443023ab4a8991958d172d0c2298b7a499621850c45cbd164911400c31b57f16f8fec40ce6622eb4ed6b294502778a4fcec211167d36f30e0f3a5cacf65dd95b2225237353fb8a75e5081094c47bec40bf1b915543f6286c (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 143750 390 0x5f15e47b4bc856cd9b4dafc55b2b7396f8253f1cb69c4f324e58361b36419fddb4f740da812af71338798c2e76ab3c5777d9d01267c3b8603ab115fab4e2d1e11856fc27c05e26741cc2c2cadd07ff3a2c7283170b0b5b7346c63c8a1c39013a9a13793375536a5016586fc5cee5f448115dbc38520aeee66f88f598970a61a0712c6521c682ad383fe5bd298ec73e5f085c17f0de29e0544ad4cee705b613d3f5ab49823d052126f5a3012b314a2b88b86e32b0ec801b5a1429dac894078d373b787099072a1d1a93fdb88bc9111bc4624a856e3e6faec7892a7b3c9a10d3215191d9ee44182a9f4d6cdecc230353679e0f42c3c11dd1694312552588b76c1ee2939488619ece8d3cccac62ea816ea40de09ce8c2645681e059352a65525a43125d00b985c38d48e388d82c1dd652ec55fa237a0b069209cb8d6c2b313c42e186c426c50bed81d44f597037ff7756f82da236c094d409a78c3b75967cd192dd920e6e7a0cd4bf87666d8a238694e5f37a3e03caaef094a2f4651c440e72d541229fda2ed5919464d58e898 (by decide +kernel))
          (checked 144140 391 0x1dc4e0cf00885a545332e678bae924f7218fea547214265025c3e264458939ba9eb9ed18d9ec48f5a34e759372dd89e174e825eb715a712b7b70fccc1e39472efa4b115d82dddf3f0a56680473a04bcef0df73e341e34288d79ccf15c6b6b3a56defdce82ea6c636b866b5b9b34f5055350d1c9464a332ddad78a34de8a7f4585446427c7fc5483d0363ec36c7650f0b5777c716748c0243a4df6ec43fcbc8a30e411185b218bd58ea7db81d01506de660bb324a07f3b8b3584706766555c4ce8be6e5937ebe21eb9b88bfe1d2343a7c7308c4a584b7ac1a081f0f590320f5847535850e120881588f53357a0c162fa43ecbc41840a441ea03a6d87c3163ccdf98ef60be288cf20df8be930d87e13926c6cea3578b6a4a02575eafce230da33576ae5d6cb9569a5724993571899cc50bc9268eb223e2ba0c48081ba030fe576844078384b52a001827c6f6d9d51b7de17a4cb83ec7a189ac3fd91fd9a0265a72bdf93d99e9391b1237208e68d7f538b53fea25b4e1cbc3c8cd9656fcda9f2875c1adf0 (by decide +kernel)))
         (merge
          (checked 144531 390 0x1c24861c86db9aa52cbb072a06a5715aade4a4edd31272a35a3f9ea4b530a609081a58e26c4efce51526f26f71dbe26bde48d154a92eb08e759b111d154c7112e875322bba276cac51cc4df283edfe78181b75250cebab2f9b7d42e1a21f2afc8b7fbd5ce78f8c53d393eff6e350eb828002db93f0a828038407471a3371650f20539c79b5ae612cd76b310c265551fc21a4a03042069858cbda552103d2d022151d356e094aaef5560a72e44a24e85745008813e27ab232aabe3b681ec1f5dd2b360a75bbb515025d7fb7876c51374ac6040f6f861d0fd049f9b2d6707bf9968820e20365bcdbfeba17dfd3409ca9b24e73917db6a9ea2c57341dbb5475e9a9ef3693cfb558cb9a5e3851b7b01879f8e0a73699ca0fc6d7a4a63ba6b13fa8c644e6cb34134c4e43f130f879cb8be2df9b63f1c7f43ff52fc43111b4ecb76a6b2c9e3e51eff97841f4fd76fa4a4365bc9c707423eb0f755583e74751de844416f79d7be851813dbe1d300ee37f5298b3c21b669cf4361d36eb8687800ac2af4add10f1400ff08f8b1dff1f2b33 (by decide +kernel))
          (checked 144921 391 0x6ce3104d052e232636d081f219653c97975a784d0f097b9b830a7d047c952abbe4ac333e617cebc5d7d402112c4f46bc5f2bcd26a4793fb1d0eba681ac424c26c8433578a6e20a1e6e0b8ff6377e562c4add69c5d61bff0cc7cf842039d4d39b6ffd79a09638d4e4d566f352babefb5ad5765d08abbddd43e82640bb909d007853720129fabd050388a57fa3b6a4af26b9f6ac0de422c56755ad900c1f5d6ce305f143c4ca1ef96b9122cbe67f443e5ad61ef0eb7938ec8ff5fe28376435358c02aba23dbab985bd291b86dd379136c2351a1a1ce9aaceaae962bf79c7fabafd7e0a2a46b7e6c398a4babe0628604ab210ff6deacb03bff81cab5158a1c7cdf61ca942518d92334464a8ba826f676b264765b3454f23a6692a19ca44af7d627a68cfb476b77cdb0657862366efa106a891b158f887c21db83e70671446d5df92c3f470e784cc4111615b215e2139dfd8ffa466230652c1d8e41a4d5521c66e23ebbbc6bf8d5e763caee6063e2a1642b50a8a3fa8d0ed7308ce000778518fae719c759d3d7661530fde2cd5e7615d3beae7734 (by decide +kernel))))
        (merge
         (merge
          (checked 145312 390 0x38787ae6c7b2e056e62199a36ab7b9025848976f835b26d92ad56addce84f563aac5d43e87f9e7b7d035b3907cc73af531c7cb6eb9259cb52b0b993872316e794e7c28827a73c8c3703a46b70aea3f90e3ee7d3df19224311e0ebcb2ee94041028793ca06f867ae888b9afc9f8143f3dae42e3c5fc7fbcfb8b0348691d6833eccaa3291b7ad843a00c5edb3161676d94d9d2241a7f2279bd31ad42759a5a820f037d1efc42881c1295d72476a257238d31baeb3622fa6f809734765996a8ca221771c3dd48750c87f7a0e5c36a4b6fef4512318047e80529b747ec89cb0651527ada663f614ce0964b8a97d4dd9e818500fe3d475782537d36d011e281652221d91bd3f08db07d48fc4a8a08fdb803e2196c69c2c339212b3bd7a7aa5770b80b1aa490052ee69b189ae1998077b6caac3384f697ca0ee379c81c00cbbf61ea4e76aab89de85a6d3cfccd784da581c7e6c2eb3ddde72db82cbf2937c2c89385bbc2ea4bdfebe06b46952b1b58b0bb630a8bb179590133 (by decide +kernel))
          (checked 145702 391 0x162f014e453522df364843142d223c3b055fb377128027ca011e5552c89bfa51d13f8a8bb39f56de2e9d2a02b3e61ddda3cac0c61a0085144d90e27bed9ba51b0706bafa044219e20daa08ecf5cea7e526dfee077cacb8dadfc6c7bcdcec2380c91793ed1797bbbc8c85330b649d8500c107d6c6f2f30bce6b4399da6e4ab02773f6daf9bfa185378cb8418508cda01c6bc80a15dd854d788b3fe846787e249f9a6404d92680fb364b19d14cf241339b46e216cf677d23f75276d22f2a35d8c9f1b261b820886852a9619d2b5b1969ea4939fd7c75ee24d99ae35fc8e1e9deddc4cf8205a6ce13fcf39a273d63fbe818401a6040ab50266dbb1013eb5199ecee59e6f56c84426192a76cb65542c32d863c998b742f1fe9416902c43cc96a889884293217a9c83ef41da5c2a782e3df6b1cfe57843a89f9d2ee63681868f94404750a69e9ccbc50b556c8af1830ffcc5a5291b62938d6bcd886cc4d4193bc4ef502ac2f7760efe76f39bd5d5147ed13982562d3ce5b4838ebac989bb846100e1ef9ce3e0e4ba635041f2a90 (by decide +kernel)))
         (merge
          (checked 146093 391 0x1888dda844c8118203a629606b3aa64d09fafa00f404a6f36ea0905dc54e7f38711dc5730ea4c3b5b102a6892e0337567dd8a1a308816e482cf2a0fff1edb5910d0e3a968a0ceee97612f9cec15c3db16d61cbdfe613d98d470f1a897ca28f6b150302c3b4d6cbada430f2d16a018c18f1984e473e57ad017a749e479daf2be5e3355d696bf1bec33f999a866f29a0b29485d091d86a6751eeccd555bf080a4c474cc7c43c256d50dddab106c28e1bc88297ee77af30c7f77b9c3ed36b03dc052c9bc6d9e47af6b57e2dee3b9a0160c6fa3714433810d2b478f5ba3ef125a76877d01fa8ca8ba71ecf140a79d38b0837896e36ada83e674b72072c9fc88f3acf37aa996af3037c43b6e4d4191fcd86d2e4a3656b64b889d8203c49961ed734ea24b20820bc5ef75f2157b2e2c1931ee97c667e418e5de080259bee93629c9c329d55c3c459edf3c3a65346a9c4548fc002f330b7c9ec94f3c8f4c85353b4abb5ddf21bdda23daf8cd51d24b9ab65ef10367cbe6673f1a811337592fc9ef0b2c02edc92056e53b554e9055bb0df6624ef7d49f19 (by decide +kernel))
          (checked 146484 391 0xf62d15d487763e5a3fde92bb23f363d338670a8040d74a006a096c8c67f46299856c774e44d41f42f79dd80d15ef0c8d8cba18984a38997c86c36628a3e31ba87fe21ded97dfb010f1a161d96f78b84489d542944280cd842f7fddc7af259128709923d1c42b155fe3b9c06dd68eb008b3b25a75172683beed1628355d9ee00677c1af6f7a723c680e9738404e5413862b51ce5bcc79fb42269c33d04be3143cd646fbe4666342f0ed0db3e48ed4651b08ccd3ec240d5183f597d8a73e10da14acdbe8197f6a67b1717a6387e6c03d9163870606737b82691f0b04eebe05d0b5343e7f1ae05257ae75c23286db1a4a7c090a5ee1031a8556e4b7001fb785cf66e2ff46d7a4d7e7024322a3235fcc167fe56cbffef7b026366139305c741eec4e5c8990125385f0b1875b47d6767e824d7b310827bebbb6cf90d6f5d3bbfa93cf339ae3526626c2c294b280ebc50253ba62a5b539287cf4d7501c9bfb396730269a88c6b3568caec5cec61fde5a4b0992b48b77fd11519ede79e5d7c63301153cb6559b2e1ca908212f2f6656654d57db80e354abe (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 146875 390 0x436309cd2c51c1a549dd7cc0b926319ddd200834a1b1b07dec52a3a1f5032a5e519f2dd77974aaa9d8e05bbff445f97a332055da17e1a521c4079a13840df6e08b25bc7bbfdba5ebda20aa115a1db4cd1f172a0b5ed3993b7c041a5abfa5e51baa728b40bec64dee6b48ef5a731047ca826dd709399515169c61b9255375593b6bea72f146952fc4ae1104ce029ec27aafeec0f24efae26cfc7409e870996eda6bdfb86bbf424cb83b556d2a987c79a6557421d6107957cd0e1799645e47ab288cddf8cde369f46dfb6ec9434576486a8bf7833aa8c4330ca7879f3600c8b1ba27e02932e87db394ae99207124d47268a65e7fd666356a44b89f66ff164f5defbdb80d599bc2b237f2cc751af6673e750630d371dce60f30d430fcbf061160391a7c6edf251e60b96f54b2c3f49e760c6ec55e1b0d005937794a130a1bfb218c6d3697993a5f262e5e294f79ba55d206d8ca3561bd0e248f7d73a5a0fde3575a4b805bf316cadc41ffa1f869e6b0820c27c31690500be492f3c4bc87ca5c7cd5d7c180 (by decide +kernel))
          (checked 147265 391 0x171af434c9c7ec3acb6535295d2d3ab5f6f9a0f1c64a72fac7a2e6a4ecbd6bee50c17b7a8b89ad8f8dc45de7dee04b7551e223eefcc81b07e33257c165f85611243ea6665812340e97c7dcec49bc6f17353dfd2d73a67692fc77a1365f5781d49d6e030fbe68aae575d54dd5be51459ea6cc33cc0d3c3f36a10198e4c47d09ec09159f1d651f3fa1ede1205aeafc7f05698daa78750b7bf50909e7287f751c7879455b4b0a18ee4c266811893018c30f55912d67d19ba23a378ae7b1b45e7333dc1a13aa81eb1cb1358b04e05398d2cf508fd5a03168652d6f0d05e7c5a22ccb60034a188d6d880867a76653bd778ecda48a05815074d4e27ef192ac5d515dfa092bf5776bdeb9ef815b1e80b27f705689ea192062a5c2dc4dabf0e534aff1a09b8ca6765e34bd2e7400aea98ca70344253c1c97d45e58c3e922cd8dedf44b60f6c239d49e82e96ee189dd925214ca224fdf74dbd549cee0613dc0557126edc7c2d5dcc9c72ef490626ada83f3ed1714bd0a4c991ba8018c9509800 (by decide +kernel)))
         (merge
          (checked 147656 390 0xc0c246ff4e17e79d10da6d5001803eb3182884a43c448181b777cd99ebb0f299811904bd29c003e3dc42f44cf168a126c3beed50cdfd43cb57fc392501dfef6deba53c739b3a66ebbac3e607317bbb441f0cbcfc6f27097ab8577226ac430bdccd91be3357295606e677d093d2441342db02ca9de19b8f094580583a01002878f486786fba4677e802ff354a87025283d9e4ebce75f9c7aa5266dcfef1efe1c02fd255748c2dd27a9dedeb4902d7c2e6c0334e9edf486488260f8a5ebcdafa13115ca5f966a05b4c58278ce295a095dd43947f51c30e94436afd62cee1eae0929a7a655a5f6562b7057c379848e10595d99b2fd4bfc1b979de441c18565f75f40051c875a1e94f0d7df197cfbdbb3e43dcf6996799e8c061d5da862adee6ea3c02f267e606409718a784bb8a18b1160c18558c286bb007045a9e313273cef79dd7a092cdea25d28952fd5b9ced004fb2760ccf039f15418b4442c07f486c60a3741356ee23ae1741102e96717a1ecfb1ccd1c46090191dbeb36bbf6cc43947703ec45accd90bfbedf37557c3b513 (by decide +kernel))
          (checked 148046 391 0x3b991c4dc759cdb790440d98ec14d735600825e8eb9c87227ab80ea7986e942511990e25daab5253da0449338f63730f58c91c35ab106a5abeeea3bb513614bb4a4b51738f908f51c42bf5bdb220cd5ec98b9c25097416297f3641c97e2df0ac8b31f2488bc09e54cf13fde2cf42c6177effa07a953d80ea248ea56a231ea8912134105f2fe79ee0afffd1abb2f0bca3b18ed50a335e5d80bdf94eeb7d44263afb3099c87a2b327459a935c56b54c78715d3f0e303aace3d63d3ee5d7a91da391566195f657dccc6a73dec9ea137c29473d0b3ba6262bc2158325e5f9feeb355f64d37b4664256e62f2b7e02cbcedc800172329b46c0865df0f956af2347c387d03a244778e1df85548e1c6f8865ce364da8ae76f5a03034b9cd5c32f59f06898d07b477ed2a179b51b08d263e92df3c2b628bf9f1b541284ffaf34b661c052cac857497c092f4988749d9f8b86e5bcf6d3a9eac8fd1130b58e074e29b9296266e4682eaaa339d8cfebe989a03689f552bbbc467574fc6c6eb1c54651c393b6101eb30f573d96736d81b90063522bf5317 (by decide +kernel))))
        (merge
         (merge
          (checked 148437 390 0x1165db3ec43fa64099a525576a9474c5d5429e06f1a23a0134bd8fe0f15ad4877b8a0bc39ac6ba10a67919c408c968f7ae8194afb923637951725ad94f45ab1c8ba9a7f3d4920798316ceadcf4f040af76a2f50a30d8098cecc3b8fc4a8e29efd2e56bfc56e7f7e58b012bfb3b81f5bd8d166f146772f0dbad0de79451844817169aa17117af01216340f31330ca1af5f8f279bb19f9ab4599e2cd5c209790c5ecacdba6d3ce661ec9f0995ece050ce7e1cabc7993df2254d88a5435a415644237200fbf47cd0f90589df088c89024e8a9b674ef7a2d9e43f7b6921cab836d151122ca70e9ebc7c196ebed1cc14a2c6321be987d8eeb69aa2c5fb774acf9d0220cf37f9e61b12798326e0c1885074ab59ef142da6dd0c321693826bd62ffb33613a698f6d5b424c7328069fd175c6025c7ef8411bf069abb981c089aedb0db61342cc142beddf46797e3d5861af17717200c77e118b6b82f147c3ce7f98375791d7e893ef263e6306f799a15f868cf69818b867c079e602bd6ffef983e73f4f39b4831efdf0 (by decide +kernel))
          (checked 148827 391 0xf23d7c30e6db31f76bd5fbc065570e3354971b8f9f275fd84c5e0581622fb6b97ec499a47c303ee81af68a2718d522e3f2cdd7a13bb1e70c1876d3379c93cf5a0d9c74f3d0916575e6c49cc5e6356d5f8ac16b20a08fa24ff7c27d0ec8bc1e1c183c95a455a56a0494248df1e5304f575966c4ac4d954515297df941e4cb74db247c5e4e5822c091cada3d8e167918645c62d1991c20f1dda7728724e101df2cccb1605afe06f997d0ffdd8deab35d713693b0f9b33e4c5dbe106016b75f5cf673559fbc4c9ac740be63deec9a5d1d73fe571c24376a8edddbbc86e5791712f9052c19b126997d028a7505436def3d9c5f890b0de6bf5ccd71ed81c4f6fc5763ed0f42a7e814f7694b2bce109b55196c3259a2c41c57e0583e35e4f4af8f7851dfce2bbd257916b74b6e55c8e4926cffd2155e29b391afa33078f75796fb1822687754a9139ec4367a67042db9a09f8c713be1a9a8f015ecfeb3ea5d849a08659649a455c29b63aba58c70efaf15075e0c64f7100a127d175d074797edabc155563e33e8e94190 (by decide +kernel)))
         (merge
          (checked 149218 391 0x246abb8178c47889764af4fe4828873738b08cc9cbe968809e6960b5e7d52dcffaf2a66450e12ca208ecd5723b26e1a60f4f4006b5db6563e2a77186b34a042a556bb80e68dbd293486f388681971f97635485363543ffdce40fff28dc2f64f03719168d21134bd9d15dc53d00470ce7c5456ac6bb8a67e374c6af88130ba9b69a90804d5cd75f7651bddeb09a024282873d98f275b400857fe51df0bf68a70dc0b8157c569138672af43c79e5bd14d4f67a3b044a626150217c3b7be8d211f72262d3935598862441a69c32ebffbebfdc8db18a08686169d10115fa6bdc2d4e97f61375e5c52debb6d52f901e334c3514cd97fa9d3102afa6f546150cc943cb41ea89923cdec28b0f6edc727fd74c4234dfb2075730359a636023a5c0c248cd6aa0cd00f48356d587139dc83c26a20b87ac7473ece4211d9d21f4197d21e59314a6bd44f939357c942fb39bc687d44be84fbdc555fc1d3ea6d5848f6a701b168a2f105fd158f303323e62fff3f08983c5e7b4fea504ce25fb77993ab032f2fedbe174533289d973b51 (by decide +kernel))
          (checked 149609 391 0xc2437e8617edcaf58ef6f75a7006bf85f82396243871753f6082ae6be744b25aa268555d8c321baefd63f6e75c548d968d9b130c5b3cb6d0f4ca3e696201e582b9def9edc2cb3f62d2e4c7ccf0ebfd67738b4c05d0a07f01a2aaf63eaa6cf3d9d58177dd359ab5812a9fc20a96e6c1447b346f2f504ebcf592830f1f5bfc312ddcfc2ae2764c3ed32187707fb6206864f75323f25d2a8402463049fd7edc9b83ad9f63434bf7d37cc69e71ba8dc092eb2ac3d6e8493461a5b541f4eecf47979d0fc227b01906c6e6c28835655f8c9307a0e64e742cc55914fd5080739c8a650aaec3a0a497467b083ea609a9e877c6143cd17b6e274a81f1eccd2fd5ff5e1821a60a125673032f575e0e2dbf9895b09fcd0edbcbcd8f812644ca4f09c829c7e525823919f563b561128d4f1b02c3735ec12394c44852793b6892b5e95eaecbd97778d970530ac44ee6feb9db2eb76b288e584286aee27adac4bea3bee2b9600504e88a09abfd05a091f56b5a10a21fe79bef894f5ea5974f8b164c9748dbf0102cd36d268acb091fb50d1ddba87d1e1a2bfc1744dcb00 (by decide +kernel)))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 150000 390 0x5447d551b2a94f0681253004d11cf89d52df82ac83bf83d9bf12a93c8fcbf5890d9054c3deb47713d509013a30d88a948a8a4a09e0d50a48c34f284e6c57ce3d9eb03773287856313e92068f6e7dcfc7ce30282a09e5c9e2841b3284d7eed1f6b67c8e005a1256dfcb51c62514b181a2efcd1fd769eb6b0ebfb9d3c0642bc7390e94068ca07292ea5b45582959b406209dd84d4f52d2b732b48187a211f12fa74fd0125aad26d2b7a42168db9a0a399400f335176db48f764a0870b52e6c528627821a189ae5efe3cdad13bc4ff03d1410a710770062e745afd231ca7a59f82347097e96fcf13824d09b074473b9b17d4d6f1444993e8dd0a3780858e0cdb144b863d21e95cb08f3a149c069206e336be6749621bbfa8163d778dd1c453c7e08ddeb410da4a32dd736c79bfb0f2b4e6b908e8044e7fe442fb42b66b6abfd08e41beef127f4cceb310feb1bfe73eb92027442bea74dc73c27abd1a2ba06938648cc637ab377fcda7c3829e3d834ca29e9e5e883f2aa24665b87d0c80e5c136fc2fdeb53a8eac7d768560d94098fa2c1efa65881ac63076ceedac0 (by decide +kernel))
          (checked 150390 391 0x6689dc030cf1994ce8975a1a53617bdb340dc1cb1bceb1f3a904e3724d0a35a3bdf48608bd9fec27ad8ff6044f7a8f865369cf97ce70bfa79f60cc35a8db5ef8e6899e03016cfecf841b49cda6c08c94a53458163aec469937a961697fc4d160b105c540d3199fce1cceecf15131327c1f6ddcc3c66bbc9c87a1559d413b0ba25610a7eadda44fea677117e261e835321315975d28d2b6d1638e05925295acbc8c8608abd07edd46f55da1f9edbbb2818740ced504d133b065be6eff26679a283f540f66efa7f5a8dc280003040774b1c716a21832de9f3fe4148c0db3778df96fe99e51f7a0a7d4dc245ae2b49bc705534bec89c4d8fe93d7dc3110b407ea3c8ae103e3489754c56bcca0cd6cacb53a2c9e41bc92a4b7acfb94e1e2071b2805c258a8c4abbfeb54f2ab64a45518eeb9f0d80dc8882b7dd6cc9b7a0f33252d2c708b2cbac1586a937bc2b3240d63b26d076764802593cc7031eda0028f6be9aa7ed20507c14f79abdbfd0952933ee4b00188824190cc55ac45c8290e6c5e59bbb9890fa75d729243872a1927f374bbf19116726090abe18b1b7dc88105af2 (by decide +kernel)))
         (merge
          (checked 150781 390 0xf450ea8755537477f79297ed73b180282e4f3a3f912c379c5b4a34f9532d6092713de63081073fe30ff4351357fa9fbaee803e6a304113d87e577c61362db0f28e48e7588974bcb3ed92ae8226bfd22b179090f904605898315e756abf86f9ebac98ca178a6c1e27f4dca8afb1372ba40edb4c42e1b6c008449d95281bc2a16e3712e3a16b6fb2be9fdd28ec4358779e82a6bcbbda10b9c9c330257f1bc9c8ab8b30824b878e4118a2366d1345ab0c24d127fd8f665a7470c62d2f58829eac354782cf5cffb3ff6562734a42b0374aecd7a25da6451f7100964244c5a59f32917a10e493842cf5849147341e18268570b36d22a223f215f8a4c1866676baf9e88fa99d0b992a61a2066ad2f4d2f8a78a13a2a4e5bb1519600a5ebe37fbbc7a292d2ec9ac80c143a53c509f54a25bbf721b385f6122768f3c28b2312ca84ecd15ebe7939d98e6cca722d148cf8919715a48073e65a1e6d41d8f5bf1f138fc87c471960d8d39409564f0189b98dafe46b5d798d424ee815089c9e12fe6052c787e374312dc208fe094a8aad07e9fe1 (by decide +kernel))
          (checked 151171 391 0x13e01c333f2f3b36fef5b20922d2a5422c13422be652ac7ef69d5c429cdbd4bc1ebc69ce9f0cfceba6329fa43873363ebe9ecaf6099d3c006e2f46e44893c6bf1e50fc7ba1b70234c219f27c881bf460e71d4bf78bf86e3af8ff4e45f303248a648f0fa9e9de3db81a843defd10dbe9534725087bcac82dcf75b8df0b91a0cd206e9bac0d4de1a6e6ecbf0b3f8671ca10285e9cf114a35530d07321127bd250bfea0d550dac9be4f0bec42b441fd583e6e7eb0ea1dae80728c5614a660e45ae49dcc21c447bffec234188ba73a9f395113d0ce567fc50cc0ca2b4e8d5793807290c7c2e0e2c759441c45ab49463b49c5d63087512c4f3ee33396062853d19c5a8bc083c41bc13df657a99b8bab9afb3b1fce804274cc3a22955c9bf21e70a2666f86d8c047c2cfb47fa5a0dba50c8891d27aac860321377ec17f6cd61bf29cd01baebd37143bec72b34068df385262ed579df577f3654ab2ec7a43178c263922d11043455145f2e077102a135963cebd8dea642e6041ab5c27fe7c05881457d8328d21 (by decide +kernel))))
        (merge
         (merge
          (checked 151562 390 0xe43bc27cf6055d05548d416dd3082f489f4321bcd8a356fca1a66f09250d170ceabe14cd5f28c0f7b39179b9bb0b24054252cee156c11c67b41bbd4e417f31fad1e1a40d96c197a3ef5c013988c861c036270767836fb0bf7e3890f872e584aa1c4cb2c3a602e372f6033e4e30b510317295b3f2aa42efba8711e246527664ccacf95ac2b20f891fe35752b1b96194c80089d219290d7918638ac139f0dfb27810cc86d4f577f8b3b7409ad1271f27825777afb7661a5edc0779e9366933fd1cbbf47bfc318f8bf1ddeef45e684f4d6b6246ddecc115f626007c4f8267c84447a0a3f0f0e5e40137c840007cb3473548bc0afc147d8c1d5e0e69e977c0f6db38f12a09ec2cec52a8985d3c4b7987e9cc58204cbc47bbf2cb10b523189e016ad495ad3579be1b4262df7a13b907b103d613ed5f519889d138dda56e45d2fdfc96d4d5752e37b2cd8b9497c966b004894f5d190a6f2e96edd0479f5cdb36eb77747c8e3735523abd17d798a3f934e8fd2df19c6ce6c550048d8f1333d0509cc6ef5165d6ccb78968653d621 (by decide +kernel))
          (checked 151952 391 0x559ff3f82672a893a2b922019c3d876ec5ae28a7bb651fdfe258e238e973103b747113a082d993e17f2f5b82d1696263becf0c136b08a16afc193f9a3300889e8db6349c790fe82820291cb439ef37e44335520c8cd37e00c9cd20e1956760b1810f3451c7a51b9f543014514fe484f6ebe7963c574efdec36e07ebf55c1d67fbb8abe46e1d8aa6546f442b453dde52e0be967343fd687386f86ddf5aaebac36e76cc788d8bbca19db622c0340bf84fc055e3fbd9554f5d34fb4e504d9284573d482eff8c99c9e6db9302f5a9cfdc5020f65c7bce57bac376d9c1f5f34ad3c17d65ce27a58e9061e81638092c46f3ea73ac559f4cadce4f0a8603ecc740f0c1e6f9611fdb506deacbca7fcad38c93a1390535445b3cafa87e54648f355d6c45fed7d583ec8cdbba2d06d43adf98ab48798c7143852e7c84153371f6fbe643a0b00b2d3162f27a8c25323ce8aeabe7c10f093046cd6c712b2d2a69d9cfc0879c81c6fa025a014712e1ee7c2592d9fd2aff55c0aaecdc5d40c72c5b957c7607525ea8fb36797098dc1e649743c84cf8e84516b5e5c0c9804089b7f75339bea (by decide +kernel)))
         (merge
          (checked 152343 391 0x1399187c3f475495ece97fd09831f45dcb1e9962a94549ffb7a4605ea7b722acd856b690a459281ec617113efd2ece1f0f5adad9a22444e72f5b6135862bd13028071c2513b119194fff3af22141fcfae1784ee9ed4be30cafe9a1f99c20efcd970c3dc9be8b4187fde967440087d824e4cf2a9e78b82c0abbd33fc99f6f6b9bdd711766dedb91f93230fce32e6f6c0bf8f76d4f3e78e945a3c52d73a69525c2cdcb1acb46b4fd2021bed690ee0b5f333fa1f0b2b4dace13989aad7779c23f87003ffdf1e541583ad0c6b464f1b36d93c85341c27b7d72ef400c90b4acbe570d971196d06679313aff643930e1eb682284f9b25773d7c6a803597ffde60a80cb9fa49d4b92544de1746d1058f69298a2958589ab51eae73b9f46ceb144114416c081bf4ae931d6729b63e9fbd4522a58e2d8a6f6aa376572b54ad13c6de090ed495da392fb7604573c55f22769a611933ed15337b9a639cf63151a9a48f394eb82b010f9ce22b36f8ef4d80da1065623859837d80c33dfc627562d8252e2ae2ab61c7a2906fb8db1e8a29301f5cfc696bcbabcb74feeeb1c5ff72aef44ea60371eaa1 (by decide +kernel))
          (checked 152734 391 0xd92e93ff87fcc517f3bc4640b06252ab259222bd09e0ded7a025fe82840c016a56895d88aabb3a71681ff3b84ea47137e45442fa50f1e8f26731597854a828b753ae97cbfc447604d156565331a7ed0e94f0ea7e5f8c0807509d04216e5b5c7c1879171c21bba24d7de668a497b9a3f8ec64852bd2450af2119488b7bc57ac00d3f9929c8137794400f88a153397d843da6d8d689c82357ff73a9c182ef1b8bb0d1ef57e189db1d74e0eb999afbff55d88439ef4f6a84ba4a4e1885d6d80baa4316fe9cb0814c2e679c290c9cb86cb6f4c0e3dc5a75e4cfbbc5b8d09652d890589fe475c5df768e4058bb36da825511ed4ff78688f0fe5d6030d891dcd3d0a8f2bfad6d3bad983f0bef57456cea3bc9223573fd82e1f86eb37b72cf8bf288874031072e1874330751736c763d62c7ec519f5a98130d6d3b8211d9c4ff37ab2b0af9be7f52ad9aee090983fb7d78d4a4888ac76ebcf1c5e54a7aea419f0050b48412bdd5af6b5d595c4f9c25c528ce7f9c6e3f220dcfb47b5272497e449ff34e9bdeb7c26545349452e3 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 153125 390 0x8f1a977faa908865c99473ba14b1d657cac4cde65e454395e98726218a51d018e72fbde5dd0b53543c033d4bad5c025811bb3b44e2f73f82ad16a5fa85c20642cc29421d9150292369517e5d6bd7d19e4f75c6925b431c771b46375987c23327ec8a7088662cd2638eed8355f8666a99d6748f1dcea7eaa4d31a9e47f47b58c48b26acc8d742344568c1dc61120e7b685e560f398f368945930dba54b320f10b0359ed773912991db2ff6359f52c58f179937579b40fca07fced895cfa6bc9d938d2c349f624225f1e5012f732e1752a46452589bda70ea6e333a2b09c0355473a5271269df0b3aeb5c5af885ba12e4cf6f523be5f8036d8bc2940d2157a2ecf217bace581a0466fef8965f904eff288ce72d623dc5ea13537163aa7059a775da9308f56e5f0bac62992cae9c31219772de1fdddedddb10b9cce8697022ee226e4012cdce9ca5ee99eb0ff4c9af2c01963a51deff0a2b9f1ccd4505d34e2a46aa1cb4bd659f02092077c1cc2f4875d8ac9f478743fc0f58f30c03757dd1a64e49b3ca6524dbefc244119698653f8024ad1959e105aa7 (by decide +kernel))
          (checked 153515 391 0x18ce3c86a866c36853fa2bba80a9f9ff0a798ddc001ba0360ab1e5cac7e98bbf58ced7888c76b6c82e2a9809ced9908d6755d452a8ccb3cc2c90c37b14d5a7979b5eded5583ad5cd2af23a26bba273f620c754543111bb117029ac00bd0c234a582804620ec23a9d895ff8950a803aef9e11bc16211e897d86d4febf5230a0de1684026911fcd7729afbe7b6c8dee6e8cdf0c3fe8fc888e57e8f88237e410c20a1e9925b90959ca43f826e2cf35175c5ec01a45bc235c10dd076e254f40923739260bec4a381fa3d7865fa2253da5b2f279a4e3bab6bf1db3babe02ded553043bcca48652c55dc16a8de7b27a6187ab086aa9c3713a0329db3a48018873f9d9b32091ee8320b540df3986c37eaa7cf31aa2d411b8bc5760f298585a59c21a91d9b69e860c8d3ade569435df0f45404806b57ee13736380d9e4a35e08a93789aeed7e473097a53f01608cac7099041e92605a36a79c36f42c9df2fff06d0876319e01f16b08ae6dc7723f3275ba743a02cf4dba0966e2f1888dfe033e5ff8a1807720bb4cb833e0341e37171b4 (by decide +kernel)))
         (merge
          (checked 153906 390 0x3b5be7b466fd3642be0679e0a325b779f6ae9c29fed9c4bf2dadad58a475c30227329f0acb7db5078eded79cb74cc36e200e75979c00df034e6c07878880734f6f27745190836f75edf0ddfa239f2c8d18247cb2016b502fe5a88bbd8c06c9eb945f102f255e105f9848870a2c1e9a2ad825a3e1d9156947a136e487f34b112268da9bfbef964689ab7efc43fb4ce118ea588e8aa195d4469312719c717380d70bfd3161a0fe8dafb4f1f72e8335b74b2f3aa37a96388c96521c41cca49136d1a18bd4400fe0733e2f54ac6f696df0aa996c2e84742b438bd81f97c57b1f87905c86387942cd60f55e8ff81ebb79b29b6d89ae3f2792dd493204339437c162019c6625abc8ad67e650ae35d8b9e5847fb8a32ad0826e3ae855984b056d9fb00a5337ffa2331a7cd8a79b94233f3fa4991f7b39f4781ee304067b2534517af7dd54eae6deaa4f4c4cc8573bf6501c24abc66a575f92a9c955d9df3e4abbf0e993d52f1addfe75e6eef53a8cf4410dba114ff25f5451476dff86bd5c258243923680a7fcdc727f43e9319690f30bad7c53b18eb0 (by decide +kernel))
          (checked 154296 391 0x90aeb568b07af31dbd112a51bfa78a133495eb03c956970aa2f33bcf885c7e34898b504eb78af7ad4e4261bf0823a437c04728a7897e7e26258fa3a229563a8096cee5d4791201f933c5374de342e5cd2dda0c8ae58401fbfdcdbbcff3c3209e8339e6eb6a0737653a6aa3d3ee6a468deedf61601e8c0ae0cb7c2c9aa4f3fb36bd32c1071f8c8451f08cf676ab1e9329869207fecefbf172949ddc6e2ce3dc865acaaec9cad3c294aa04859bfe0be327cd9cd470982b1f170fd5ff2cc23f4ac083bc1f849233cdba7efdce3c8d65b367faf9b709e529b764cd2956667df02f596ef98716d689ed0188ba09213f64eb6f6df101bad69a758d4666014cff65375ea04fea8f3d7f1809a51d68cd66ea431af7d276156fae201983bc9944c20a9f05f0cb106d5d3898296ff6252a3203c05408964fb6c002595f5de9a4343c14c1f0235791f657b8a9fee5db92c5f86fc2028e11a75e817dbf4e50b1cadff1b572320caf03fa125080b86480dfe9f29a9e6d36ff7b7192e996cd9e1713dd0f130a4d71a6e5449974f4286c0cad32b2 (by decide +kernel))))
        (merge
         (merge
          (checked 154687 390 0x549d637470b6a734e323ffcb8a3c40e07cc8617edef521dc90c1cb7ec97f20d6641db3c698d2b00c08555cb238d476705797f3ded6aed75494e5be915e5d0465049ecd2fcf7c00a27597d2ed605917f9b8065ca2668d97e92f710581b99589b8802c87c52c8b2eb6fe0eeb8781e8965353ccf4480c5c107a914d8d3e5cb4e1636e323f23dfd91440b3e1dc19c60db8d78af2ad36b380ff80b28a6d8189175ff400e0551754bf5efe0346e69e68a13df9ed29f013c0585886bd5b8204217ac95dbd123cdc6f95164d7df2cc3bb5f10f5999cd86717b2695fde8bcb2be9632f6992291fc748ae9e7633fb4835c3ccad18a475b9ae8fdd6327f373b4517091c15d194a93f940333c88c8d8390894e95e845ae7b582b31c9b76b777dd30179d078864b350b0ecd2d0005eabb9cbd7d84107c8a655a6092815ae8ab828b12198c73d74ef9f5a7e1cb1a1cf522e9d4673127e2038720627370469181733abf1697aea3afdc2f72240c98f1d74458d5307a16964a3ae4146300a0ee43a7b02f5be5ae1a457bf6999cf972d89dd5eb768ca198d645ecf1cd0a630d364fefb4 (by decide +kernel))
          (checked 155077 391 0xee8d6d489d1ff1b101e4771b71a49b34252b81c97b677fb28d7354eef9d1faced7966ae609331dafd14029f99ec6040495aecb66ddb6daca482875cada05ad0dcdbf77e9ffe18ba57b21ccac21f8e0a14b86c5b90ef8d5088779607494dc64a85e7979e6988dcee83a05c14c7ea238c098fa488e4d532ecdc3f344372324963a6581248b4be7f859104ebb83daa3fb48469f6b6a923c684f93901de2ed32081a2675dbb86ba08a4de8286d9097952f34b9a6bfb9091997460357bdf462d9432798ff9a2e83afd00f3e9a4a77041b8c28eebe1877c7e1e5fdc5e6a133948afd850aa51fcce8cad377a793dba98ddf51a7a54bde41282a1593481899e60b378d172bda22157ea48689af2c3d9c8d14521c0ba38e797bde20cbca4f5aa1f30826b2ef58f584724690f8f45397280d9945f8d8dcf85d672df5dda04881382617a930ed38adabf5e7723ad564933a66ebe83b7a653fcedbe9b6bbc85aa501193910306cd5f8dbf3da689506b0606017046a9d276e079777c204dfb29ae9151bfceb5a858a4b56fd4a5e34a42909e474cf362c5fde529 (by decide +kernel)))
         (merge
          (checked 155468 391 0x1ad1cec66f2e97191285632d3f620e201bcbaa01ee34fb4bf410e1fc4d08dad1eef97e23a0b6df3e3ce0f31281040cf18e7bccf1c5bc7cb4c9aa4d1a27a56aed61b21313a74675ec4f729307d81c9363a5f0535890f707aa6ab50b151fce95d5058251a89267332c7b291c64871447d785b515d1c7c80171448872101d97993ffe49a7509defd5badaaf770bafb179573b4ff3ac8a58051daca403a4d8dc8c9fd32dabc56d9b41d287f8da5314dfbbd26377e138136a551d9ff2b20e308114382172e343d89fdcb7edff5ca21dd9d021cc12280aac7d9250b8506c2dce9a45810907474de180df6f704e09c2f2081917b95720b0b17bb472051b50cf50c122eecd42caac91d6d3986d6d937c0519198e3eb7a3422d6468b8518bad4ece3b98e5e5d7cb133d763eaf435d4095c72a04842a60beebd7efab70b2a89daa1fb7b9cac57d2b13e2105a3e0a512206f1ec886b29cc51528b12c2f93d59436646a26c07c6486b2398f1a6bd2e74bcd255a037faae302160e2d7e86327c78cc943ca76650a79fe026565126832b91e24f6996870b0 (by decide +kernel))
          (checked 155859 391 0xf5d031730a2811249fba587fa371a2059c77862357ac7298cb96ee99c36919583a911e34c21a34e3eddf5f6daa9e090cf3284917da9bce82bcbbb591ed494cb3146f9e7369893ad3f004a15aa2b63de52b2cfaaa407d96e3f383a32610ed30974461112bca5ec89a2187b1467180cec9717051ea8251ea6eeaa0dde9531514c81954eb0d56a96f7095dc3efbabc1a52ec3caf71c95a7c2a4a1b9d4e6f071cb9fd91586063678d3ef6d1e8db1ff233e72032b5ec91cf8d05b2f2891ac10e3af11ab8edcdbdc96039182dd39eb7126a65000ad4bd52f3bbfecf4568dc103fe0ad28bd521048a766eb75f414f7f0ff8ef41c0b5824802f2e6407a5b0fb72eaf89f25f2e3b41a8c199d6cccb350a7436183d34afe857b66d34aea0705ec9e7e70e435106943e85063d962c93762bcd9468b2e2daf0b29f8451d2ce7525d5172664e5b43fa767213c9d681c27040c3c193801be1248d6fc2bc036ef7e2d1b981d5b0a47677e9c2ab8e182e85c4a70a6aac953c30f210264e8efb77630c7f94b56f705a9d48bf1277aab735654381c1a11891f4e5634c3e58fa8617a9cf39b1f57ca4130 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 156250 390 0x512a5441c40810a96a17ed44fb2fc142d80d07405b4c48201fc538a9ab33fd092d9ab3d9aedbfa42539d3ce5f1a5a4a62e55d0f43df8c147af5d2f98d62ec545b709deca4329ea55bc416cbf221cb90b18df351788390196bdd0d35a54e2cd1381344124865b5bf85c4964b6c41bf72a7ead24194725d9e4e2728fa8ff34109b1c342d319b4e30eaa3e05a77aa6d67130e16b8640db76359b4d8eeb942625e7b00233708c07f6340334ecbac5d279ac7b47c9334aac849495137bb39223734d1598f3072aa07b0b30dad6c26a5931b1823e12e37f730106abb646fb642bf4056d4ba6f17b101f99e15986f7df2f02839700ba2baae2798ef69d55835490a479848fd8e3af30aed78dac061b8bdffbf15c84c93d4c5b297758ed254fcf7dda7887401085f5076556185f16ce371983293ec8d35c7b19c61d5e60ef479bd29114c50592694a3a50f671cbd8b5fe5890c0a218151438ec7f145db80cad8a3aea83ac161b0edcdc87bd12425ca0449949e318a6494c0eeeb32e824034a63282433542362157097799f747f95edd282395bd8a8cde89e12 (by decide +kernel))
          (checked 156640 391 0x341d8e1681607f507b2d506b5fc631ec5cd535728d877193263dcb9d629c5c2314bcd5096a50af663410a59abdc751a0a4c52f3d2fe1470e00f3ded6843c1636054fc60b1405db9a003c649be02c4f7fcb36f267d0b29362aadde7603cdd8448f8295b56456fd0af69e08d91c6d980fa19b36f2d80e8336232d4066dcb406dd03a23e3c28e4bad1655172fcc5defff9e9d2692ac812264527fd540ef109261e904f0161981596340ba0d68b626b057d910011dffd00af70beb3571a43897ce478b9ae2d18fd37dff7bb3ebc446e868f0a4001bb596ecff1f396a231a0ee0e98778ef3722e8dc5f239ea7f36a598914e9de5c74e9d86c19b6e720058f2e90855f6c5018a73e44c286d66e5d9eea1b6fb1012d80a01ba046b12599ff5f5020617fa9f4247057ca31a789e2295f0758cd5f322cccab4b20ef133b2f058ef2a01f4ad63620243f9b3df1e06b4a7af1b5e47274b7953ab5ac801fa9effd3ca1275363d4c8d53b063b141a528c81738207926a6f1a6b919659bf993e844d9e7da622c4f83663793dace76c099154d3b079d389a4dd0 (by decide +kernel)))
         (merge
          (checked 157031 390 0x27da883c13990311d3f6a4877539d5abc515f3b630fb517fa817702b371e965a915bd0981dd51cdd228c08154ed1afd08bab47a666e0f084bc382c87915f5d64763bcba06ccce5e5e16c93ca925889a72f9076457c2402c0c220ea0f6774c636a78866c9a2977f675cc66d04c79b06c33f923d9f0518502ca2e9d94bb3c3329bf66fd5cf7b086e0da747bacea3802c2ad040ea254721f03e22d4abd5d551f52432b0c3ad2c747a745787670c9c7eabe927c1b50528bb0388c55dba761f3e98e276db038a62b94ce8d4293ffc0469fa421dfc0da238289d8b17a8a1707fd8ccee410bbbbc215e3551adf87ad6c73701b6b380fef1f2cfb3bacf0abf54ca18bca54fba4002b4ca4dcffb797b623b4ff65d0f0352a46926a330f4c4edbf417e4c6715a3a4675b8245818c2f52cf37930f300a294b0872519d047e72faa95dce0032860d9dc5653dbd85b1b6b79abd63609a0f23a00d0c14ba0191c1ff1ad07d7a7ffb00c8364600f06bf6ed7c8554f3b4f0f921c6c17d1c4d0353afb8cfc131152792ebdc96f5158f51bfa8074ce0b0 (by decide +kernel))
          (checked 157421 391 0x248ad2ae12b6039525834c13422636fd595e9f9fb328e7026dd33a5c99931e6ca4f62482443160c966a2163420b51c90930755f474c4a582bc7f15bf78776af4040a75f2cfc873f651b28060173a19b88c40249653828fb7ed462cde6dba6d66c65b37dddb844e994720613320b76861588b95362cf1fcdb5900feb67952334a0cd0db1129b7fc4e27d7dd9026cfff807769ceb48c364d63d018c7833ef2df9dd9cfe52b6cdeaa8d544760857b1686becd4a80ab3d223096691a7e78abf484f8bf1623f4e1f76a155730fce7222c82f3d3ac02a61041186a4437cfd508c6edd3b2f3547b2e34ebfef7b8aad4d552a876470fb4a3105abf15ce7d96df8f110a91d65d3f961395dabe737e656f873b673364a80bed5500dc121b9f032697714f14f9aa2dda6aaf121be57b52d6e760b3c4693356cd2e579e8e4e966a97424f537b8f1acd2b0ffd113e3ce9d571cd451fe1ea27c4a65409f190141cbd89dd345a997324c380311034db770ba46bada412932e9739e197e6cd5936126742996168fd66b66c7043bee965cb549d7a080a6161f816d88c3ccf98 (by decide +kernel))))
        (merge
         (merge
          (checked 157812 390 0x1fa1be4e5524f12ab7fa53c604a14c32ed28a840aa8b7152ff68569b97d9bb2c7a00e073664e3669c5b30d00c2698fa1e6581b4d19700d32d1e650c1234a9042e18288685fa73e6333e62e8b5d182196a26e1db5fbbf15c28b7e8f29a98ca39086db5d18802241178f0299d08822f8c30fe35781c094f59dcc8f8799c19a189ca9e8e3b7194b4e3cf8f1bf19014f61809ef52fd8eccf9304d4880e75610464c0e4e0f203c0bd38dfd859e72855fe423bf87ab16702119faa07007d8384b4d0604edd58156a0f70165a8715634bcc1aa0ddc49606076ecd4091c193f676698a79d76ee9363ede3bca52ad58898ce710caa309fbc41090d3ed8f09b1040a82a8649e2de789d7dc652c47f365bbcf06035b178eeb3f858563375b3b903fd27bee51f9ee23780a8f5412fe65c585476b9ffbe5dc5a3f5f482fe94ea44e3ed6f286b06c8013bbbdc6003bd99fcb2bc36cbee1333623e5fc0916c4b62f2332979cd4155fcb876c7b7a22dec3b6c9d350df58e620cd82b81fec81c5319536c8dbc898211e9f606562957b6295326f301a2d0c695c5610c0671c6d0079d4d32 (by decide +kernel))
          (checked 158202 391 0x1d4cdf1bc2ff9970ec37f6fc1ef1eb24f89e17163c80f5d7b31f06ca114eb6969a841db0a0c6de88f41bd4e203a0489a9596319088f2263e0746993d8d97640260a525d2270232c4c987ddd1f03d1f79f9b408a6af8c5213d648df7fbed0b18c8177dc603bd0661e9b35a9a4fa1ec0f7aa0b13c9dd5a254bf3a18b799d83dec72717805006648cbb450974953306b37593d9aa4545e97993e9a1f4e43d923ee4eda16a3170edbbdeca33cc0a0f1285f924c83b03542ed687298c995104f1c7593aa295e6becffc293676ec3b8e1ab8b58db5d777e37e900541832e06384be2160e12354a6cd6fda7f539696f8261a720f5390e71571351f1e8254fcaec5ec3c64656ad7ab37b19c945e6517fa7b7a78c3fb853877c1e4598e7aaa70046489e9316b1be59d7186599ddf179287cbfce0e773ce71e9808190ed59cd3380299e0539f29c88fc5ed0576eea9ea879ce81e66a4f823ff84a692a5fc423cf13509a9c6586857c449446f81cf82d74b45abf3bda97c2bf318737ad1c916b5ccf88bf33e5503d7e1d47d34c5df4c3bbc652e9073e952e23 (by decide +kernel)))
         (merge
          (checked 158593 391 0x6b4aaaae96f853ab2fdc7504c0727cf0a6b0ee4d2fc536ebd3348faf841ee8915c18c48312453d38f3181f1f261a7fbd1d62e77a18a740a028264e75e5b2b719e4bface9e85684ad0368e846ae6ca75c1c966401b38b4a1a042717fbc1539150ec6d6120a84a8aa5fc1824edd7882cd4112ca29a09503298129bcc7cbceb351262d432aa0ed5c8a0cb9e23b71d6c71000ce25f4754c420df245023155c23a14f28619d490df302fcafcfc9e13a9d2629575dc9f9685f34603a5e7461b0fc5aa4db4fa272cc6d4621885463f7bc8666d57fb5bb2aa1433e31ba76c22aab4c7cdd1893d7534fa4ee3d082cdb7ac1936dace7ec056d273504fc2492d2242992f553889eed227756690a8fc307c9a664340088de8c98f459311110d084c6b5be187e2da6dd7e742879238c5f5ef32bfd19936d6ddda85ab2abcc56b0ec69c47ba282cff42726044c869888daec888b66a109f5a1b7aaf416e2c066db841effba002c5b6b7fa249e974bef1a823519303cb867f06d135e8a7e5112ca9f3f2e22370dcf7e0c1af6fdb83529c49791f534cdde9 (by decide +kernel))
          (checked 158984 391 0x41b2cf084ea0a8ecc8a7f0a35aafdbd1dabe81bd1427f6825f3a6342262c8a20758b9a7a381ca28863cadf55f33148034353adc51a18360606938ead42a37da1d64a8afd975af8d0f4dff50215d87787a41e7521c6a26abfe2051bd58719c0a9ff111ee8f1c8eb9ea85a97fb1ef1379365cd8a9f7b65dc38fd5cebacea16cc38954391b494b8c6c924d50aa8284135553082dfc494cba7940c49f77c1ce0962f408a067a0f197c8b51a51e286f7c5c78b635528650930b69c2136967772c1289f445d1d59589eb5adb4f81a584404c604c23d90a50795209b1cc66fb6a6f8616b7cdfa87cc096d44e62a5cb375d4320933e26806bf221165138249f9a73a985f2758383e56a2d0958d84a85acdeef5c8da35d8b5f179e04528ceee7676d3934c5ac123cfd337b1b0a1094a7a177c96e61e0cd83377378adae146f49762e05d704ecee9af0c5e40c2c2cb68ccb4ab0fa062cacc7dde28adfdd7cb9c01d5e97ad2aae3078b7c77d65cc5330b2e0051fd89c204b8d7f457308e2d973eb5208c700f16c28e150eb750638c05da6c2b0d16 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 159375 390 0x9d9d0cc1fe6f06225e3d06acf6ae5b59842110b3c2039814730c4b572df01172bd84052c01b8365eae6ef1aa9a22f6bb243dd04505515fab9c20debfad5dc43259c9c865ed87ce4590a4321492def548588e5ccb7682dd4905fc9d43500c49c1e6d1ef5663a68801502815c6627ec44df462d294ad2feac4883edd1ddaf45eebbb8d1aaba4428d30f3c9abd93be2ebd96d12ed1fd336429af946e8085dacc675b4f6f8fa30782dd1c373ac2e70c4aec4a05ae4a8e475038b219dc20291de0665f522de0c6d1f8d30b6d67a51b8bce3e1ca7b5e3eb01c1de946349ecd9b126985bf114bea86a542b01938714230320f7e2575b97ca57dee8c6560f2fceed2cf6989018405cde77be4933d0c8d8e77f65e9e6487dc7a637d17636325142488947dab001d3151235cfa650f0f23e71ca529ccf58d87b8b380fe14571927a79b34321983be8d058b398a403aeb2da055b61607ad7a35dab2ba16e302bc5e0a5f333b4104cc87773eddaa3977fbc957e4eae6c54b522b63445a76b1f47c2a28e9b6322e157858cfb87dfd0536eb69826123c2ec8246 (by decide +kernel))
          (checked 159765 391 0x2e44a46e552cf5d0c0a5506e037abe18293a881fa0eb153b001cd6ba8ee9ac867847c581c4f87f486c2fa48fb8c191e6a7df83ef670abfe0de446577cf4848b3d1f9f1bf2263fa48c900926b849dd194e648e99e1beb86a2826c78728b1f2b68c65a655185b8ccb09772d32c4f2c8fce939e2745d2ec7cabd234a1136c66eb807591ccae75e859dd6f62f577d7d9ac2f3541b834c3c3bcfb80427defeb8ff236c4dba66a7c42c0008741741841c2025d2d579acb7c579a30d65e4ef0738641dc4f85dcdb338485235194b698d7aed4d3522f8af475f730005e7864c670f7ca7b851ec6d3a0e53cc6e43b0953aa6d79b6ac35f9f2981091c056b06212284949e2ebb82145815fea18f03dc554bcc08183cddaf2b8e22e6533c65a47152a08ad7feea479d7681d919feded88ba4a950945605a31cc8d318c9feb73e646980373fa9b9fc88bf76b3bd9d6348786d4a14d03ee14a48631ad834ee891d59fd459446457bdbe4abf4704065d013616fb0a8707e57165c5f3294506ae88f8b022eccd6f984b457b01ad39074b84fdabc8bf61b175038ccab1f16d8d11841a6fbc0e17ffdc2b53acc0 (by decide +kernel)))
         (merge
          (checked 160156 390 0x2ef4d0978f9daf72cc09aa7ca6e724a94ef8fec68e8decec21b75c5fe6fac3f9f1bb31a780b60bdd365e9057b3fb8ed3dafaebb4794dfb2866652309ceef6873550bf5fb7f083fcc1849880f1c0c21d0d392c71bf6ad452710787fc73deb2570f0bbed2a919d7602d3ab9e632f6809e08ccbcc109dd2cf382ce7a0529f268fade502f518bb0a1eee1866e6e99e43c4f84118cf3f3a805ac6377087c4251349baa9ece0bd7c2ac2a11fd0bd1cf900d0450cd117592ee01d8cadee0aca0c04b86e4ac1228fec9da7248061e0f5d8e8a71eee652fcffe07cc64f96912c6874bea319d72ec03f1e4b2e2f406edb822bbd9d0689accc63f769226b708710fd0f2812459003f85e83f2b938a3ddf3abd1c13de96186b69d2c57d45e9ab2ffb02f98aefa00d4cd52b766f1d329299d9f9facab7928d35dd2376c77938ced860df494d6e153f030cd18dbb336b878674e11d4f499e20e513539eb57176a84c00ee5d17c2cd57d6e9f2713d6fb5a96c50b43a77f64a233d7d63d782f5c9073c726aa908f6692ac8317caf2de26338ba97891eb4903f88baec601e1f02eb3cd5e4c86d742 (by decide +kernel))
          (checked 160546 391 0x339454cfa25b49a18809f59192f984e407158838a37ed10555ab5ff3ea1ff0d007daa0f2f9a6e18a33c67240c9d89f5facc66a170ea3e5ee31f789363b76786cc80caa252756627b6cd5b9e64cdcd269e13ce1851c0e817b8e09f046d3e011d0a2a9674fd8fa63ee1d862a0e15a9396ea28d0e63e6eb46dc95af51447286ebbe593bf33a75e62dc14ec07e056ff58e064f9f388b9e2af8fcd25e305398e1f39ba0ebd068b4d146826e5b997f26c78b484a849bd1b957ffe904bdc90d2656bd418612c8853b0474c0132480dd71ae288f623bcaa78bb18f201ec77eadd7716492aa8c30522cebd88f537b1d366420810650dffa741def02b0b9153b49e3fa25df53b12445e24f3037c5272a7970cf0bf1ca6b7894c2cc1c89847b1ed7e12c3c7b4675d01477a1c92d469f440815245d964a636278dd94c316f3728f99845dd2545b92ab36325179cae5137fa3ebf75ada2dc92077a78ac85dd131f656e488e0df84e5b565d5d0c3e2ef5c154ded3db652808e83dd9e2e645337fae731f9c7336ccb35b1129d4a6d96134cb90065b302592 (by decide +kernel))))
        (merge
         (merge
          (checked 160937 390 0x9d942ff520de4d0ab5dee4d7d1cb8f24b5381f7c95855506e42e8c454ec48151a0fa82b47baaa8d7b8b825e0b520664a3a3f6c6c0956ada4d2287ff2ad8f9bcaa8dd0ccbc6a7de69a6d8437dd8db8d5e874d182378647c9413e3faadab5f97fd16afe1c898fdb33f0550ad07041abb4ee40678ba15868c800697d980c517a89875630693aecc08035fd19f0c0443a1656560efa98cc317d350d69fc9a90316d02d6fd1faa50beded7bf712b3bdbadd599b4ea16b9b1a789669b4defcaef284f5b66a044de62686f13109e8620c9ae9bd7ed2d1accaa8aaa497f6dedd40c64b6a2529a8e98344685952868716328921c49502a4de0dba27053ac6b25a424eb48358df826bf18a690a9c22416b1a9735a60c8cffbe283c3e7aab9861ce5e2c03d67354dcae8118a10bea995ac26479cce55d64e35256b609d7a611a636c084a336671cf9268d7a0941de55e65584c26486c77c0e97885393da57b05de951ae5e70058a37ecac7328e2d59d30e05485573445f73d3d211da31951fb644a2ab879691a834910e63dba95f02febe354a38ed59310 (by decide +kernel))
          (checked 161327 391 0x9d0fd9562c5fb3f4b47d33de2d73f5a427775b85e1a2406ec98ae922150bf1cf134299d4eac1267af7b1b027e14c12314c6f5990bdf833e5eeedb1e2efdf028c3b22a008dae5bc2f9b1500ae2222aa5ac6a55d4034d38dfb9e2327595cb617b690f92c6f071e334bfc9d1dd73c40f81656aab96371eade52a4a38b343e29a65a5628f9b29ae978f829077abb7457ff01218099f156665d7b91de70c62ed80e3c97143d98b96708b67b2caf49bc8f40d1a290b0def16359479ec3c8b13260f60241d82bdefce2b4c7e3a2ffdfc3ad6a412531c0926793ccaf326629c2c1e92d9ed519c50088a7c02f2d7e3588d60341e43ada7e537a55dc8d8b126a95594664671680a491f6927721b0aa7889ab0578cf073ebd6edd91d412a99c3d38d08d8b81980fc28394e78611e56c8f1e063c16828fb61a612780fbe06007a0fae18c3a610cc80608e4fd1d619c44cdc12ccd1fed6e0512b52c01e1e27865293b04c3418bd41b81ee66a852db79a8b59850c9c84ca79d0fa242ca6b879b6e77b81dcf63bd913c609f2731d8c0e52183ad35bca261 (by decide +kernel)))
         (merge
          (checked 161718 391 0x5519ae1ca1d6a9bcbb4b0eb7cd4f22255ac4ae4eef3da62f1f9420177cc9f3af4ead5c526f6eadc4462d14859f24d41cf3b9c1725753ab39b3a3689a2f9993d0abadc76792e20ab9ff1630ccc691fd29402859c0ad2df29c88d864229da9b2a2e4967de363a2fb0bb97aacd339347a82e84227917dc0721258d223e4dfed33aeb2c0c593003ec930afd57b2df3a04c5bad082f896b4343987b0ddb72b5218e90ade928e8a0d7b2380cd7195f075fa1754c477705fb3804cedeb69cb9bfab9ee5f3e7b2fb9527acdefbc1382fb3e3da7d407d31344ecf732086e38acc6a1f2cf1f86313a0cc64c73d92c0bce4be79fa216b0e137514becc551eff8f0bd5021430b8e28cdd0425a817ef86bf3fae29618ce7b958114b3b3c495a42b09ef3aebd9d3719121fe45bb1ac5b9bb4a9524b0cd73f4dea86ce4ba494aa9632a58cdfa633e2c29d82bdb845c3f2f8687ee06f1b1a9140d147179709480d602c7dd3ac9bc8ce5f19c5ef85053473219a3223dafe9cf8d6128939286fd2705052d1ed77f3c3d0d6 (by decide +kernel))
          (checked 162109 391 0xdb055c541bde60dec76f435325bf7b8f6219e12aedbd66017c10ada2f206459bdacfdf8a19a48cb1fb780225ccd2e4354827a9cd2eb368488f3ba75054bf467dfcb78b398d3d2a00b3b86bb2f56c67164cb052ba9ba2500245529bd62f1ba42709e1096c7836b896cff2b5a28cffeec7791f85c279b45ebd295c43b63d5952005db3b7916e63ebc9538ef295c57c381398a1bfa2639b166b9394aee0785a3e6b08775326c062d9699611e3b3c77ac252ad88e3a167f1a56e3593d385519b135283e311499a1445ed70b9c571a97177d396d6744a5d6def67065d78e40830ad73525e9ca3764114d03d17e7998910abb2bc3e5506030efc01d8b3358fcfcde54a4347a29465e59b1c58083a425da04883d5aa816199bb38a88f06f960a68e805078c466a36c537b7d0b766dc5f263b1db442ae8d535f7a963894695e4a8ad376726652af4f8cde5527b94ce3fb057344fa95be21ce948e2260fd456eae064418f65b00bff55d0b4d62eff473ed75d848c05785eb8927c83a4beb4906200194524b4b1bd2ac20e06f097cd9c663fa0dd53ab7e030410942da1e44fe3792 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 162500 390 0x5b6d19d2be54047a3670ca2653010b4c7d544a9eff319554fea8efe56ce032c58dcb0bbd56116e4a02b0c826b0bd54d75cc294f37ba4764ab55b0a1dbce03b3bcef48c8a93298657a84edbe95080dadab08d8072bd80da57f1c7d412959b9177a0ac136930943db6c8ba08f24d5e6539dfabc58992fcd5d86fafb099a2c0b34bcfcccbde3efc67b16b7ad3becd09722e6b3120bfc6c5bc50523efad47ca3d5d58ade561b55cbe74584ef52819a927b10b53cfb52e4d6188e332af6039d2c77fc8148a0d9150370a9881afe2f718ae93ff90442b26bd065148888a353ecee73fc511cc7297857cf7ee7932628fdc110b40ae59a5b6cf473e24778923a195427c01480f4816d265f79c9ceec222670676723673f4ffc754800016abe4e7db33959a529e4558fee208aa033c0413f6bf07bf881bfe75e5fb569cab750ec751e4f9e75df46412f5348f477b3b7637198d08362d3d0e24c3b7ee6c708867e1957456cb88847dac9bdb95594a86c26eafb765f99da51f9bde12626ec5cb95d2a55d54faaced772cf070 (by decide +kernel))
          (checked 162890 391 0x2474d81e02ef6aa38426bf9f85ebb7d1a7c45cc5a42ab7fe4beec8d77c32ad0020359066c8dcd067899f796e46558191f0e57f0f90007cb986f3948e35878796c6b6d93b3630abf9640ad2d3e1f4af1d505f9139f7fa39e1f03a0de7a04684c854dd5b3b6cbf967e1fa2ad56ff7117272ef785669b7398249f58e57ae485708b1819d0eca2bd508c034676efce20745bbd063964211dbd1a2d969373e07f179478f489bdbea6df27bed3533f9ab0da41248128a37104fb8860f50c8fb8578c34a057f620bb705ad3b4636179e33c83874253e1ffda14178c7084f4e14d230efe99a7cbffe46b2fdaf98431cb2b3ae73f54e9915b6d8abc6db7d7cd33889f42553c260e001366429ce68bb1b6676ae0ef0406d591fc1c8956e43fd97cfee26d46d2dd465ee776c6af4504627fd08e2c8ad9ea3a1a7fccdbe91292c2d97857f01c56fdc8869e6d1dd6eb5e63461aa49fbfe85f650321ddf9b5dd633ef9cdf97785859100e3b56a178538be7f57f88a0ffe034fb3032e2d0e7a7148fc0c1f7c55bd8d8f1157be66d4815fd1dd7e150fc53d6d47a59885d0f0 (by decide +kernel)))
         (merge
          (checked 163281 390 0x644462d500563affb0228994dfe16bef34840c34e92f4768442c1405eb2113de5bfccb6d15f34864453af3f1300f5d395d7fb9134184da724e34e43ffc2a1466c842ac91651045efad730e83dc17f618ad4efe5e2f690ba15647c0601c66b8f5ec6469d03545f8650e2e3fbe9fe8db86ae9da73b3494e288bc3e00aaa955dbe3788298c175c4a45fb326257c23e24ee3cf624f313da429efad430168100ed000a1dd090a3fc0897cde50c1105ec81b2eb09a2141f7f8168ccfd54996912601d5b8366a190d6732c3a7d5d593a73fd170dfd66141d0edbea950d280a81e53f79c93999437ae6c3dec5a52b01251d3e32645e0d1cdccb8ad87941dbb07330f9d53bf3dfd512b4778d089ef0c284891eb2b3d3bec65f81011d143b1f8565470c39054f348dc52982914b57535ea7d7fa0407d7da24bf65e7dcf59074afba859ad08ac6c4ec3801e913b1a2545da3fa0b9f197f655f19685bc4b14d4bf9a8c6742a725a7be66b2e8c184c9ed4f620de73bfaa7b2d51bca219c8efeb8ac429d2ebfadc94f56cc5d26b3550ebd113dd5920ab5395ac35670 (by decide +kernel))
          (checked 163671 391 0x10347710cdbdc7eea432b300d5ad827d6bc5454f407f01599edf12bb971d0773f421ea3c8fa3b417ce3a1e5571c0ccc526a31dee315e22eabc48065d978cd8425d80b4aad907fadbb918a285d9dcacc73bdc4032ff5588557d261cba5723fde978cd4e7a69f7f2a74ba6934770e7457c2f94657e8ea3f711adde6da6b150c2c3ee318057ba7bd066660f7d2110f4174b02d7dc01e0878e080a338e4b194002e6d6de7df423f029fb3565e108ca6b0dbcc461468dea4469de89626cac935a3b3faffc1da83187b07cf5ffee1b1f3fc2ec85700695d20f2f5608dfc2dfb5607ed6ab1d166ec2849a1e2e98629398f1cfab8260293ef5e3b32c1216eccb88cbf43edecca7dcca9e7aa43984b836e9e81cdf026d3477f1fb43eb49f159b1f38d8221bd8903e894a381520a6700f27037fc6badccf3a506eb4a920c1a9c4978321dd47b342e0a16e36ed6c8c20f0a64baca359c8cc41ccc788d49071de9ddaf4a56484b82b465c83635905584ba84d787880daa137506a1103e502c4bf33bd99c839d67 (by decide +kernel))))
        (merge
         (merge
          (checked 164062 390 0x7e5bb05b7304e170f8975467e702b35288a9870ba146257613a14279a8257b8fdd360705d6466825795245d2999bf7f042457b39d256dcb02d3b30b22488383b5a12b2adda9fce495a06c607ed7055ac6756154392a993bb91a332d4007c3e0fc12a227bba83a640bb54b70d5bd9f15e93c78d37472f9e41f5a1da387da8b4cbd887448606218ab2deb63683aca07744bd652334692cff969015200ed3a216a32f991ebe4a35fa596a658285fda3273c83add54ba483aef9396077d1f9ae63c8e273eb516f777891ad904588bc554884a050509932d70cee152b452b5eb631f99caed7d94447f2b753fff7cacedef9e9c0b27ba2b3c4b6f89793d38458fd6dbcbe9e2a36b87d6706f8becb7185dd9a53b0a73b4afe584622f265318be820fcbe21ebe1d2ad46dea447588bf63c5dbc50fe9582670e969591dad8e85966c7e5cf9c8617481887c1a5764477f68fd7ec82ec9dd1dab55ceeb1fbe583ff9128d06b0df4ffa4cda13b1ac7aa55f4a43073078e234f86de380e684e1c08e6d2e84aec320ef0985f3e8d3993a35ed471ce195a674d08ea0b27782f6916b (by decide +kernel))
          (checked 164452 391 0x4b0fd8b8f7d5d1d75e22c6eb23e4bc54c0eff223d64582f63f71819b8ef2b1e6de5448bffd1646c34152ab6836eeb915264268511dde8972b252acb50f5527520f541238a51a66d685cdee09fab723587b9d0fda085b89f25f4ec1aa3d2c6c3c04e5c8599a1cd338410404f6fbfe954512200f6f6483479196830fbdedb849c933f24e8624ecdbc7b2cd061ce995c86a4ef49e1429ab8e3828aa9374529f69e27b36fe7375567c511215c4ae4509e6ef72c6c64f193e34880d6110ba887aaf3d24d0890a4da6d3443d78f2cd06f7e2b7f9ba375aecacb4452e5a138d72c45495ecb1e75e31bb49ba9f3c5f638452bdac456371940d56af8711dbcb172dae09eae8a7643868e38151edf460fc7aed9ba1506bfa6f939c5f72b49f7912801a05d70cd8d96914fea7a319f61ee2170d33b71dd33418defd9022eb2e9bcb0749b6f5a13a917a2eab72b52c10a0c4d5559aeb6802f28aae159eb460e92b8bc8b0bbc82d84aa41926781da7575d31f89de8125674d95cbf390d6f986afd4fb8dd8544a1b46a8eb5ffdcf06d3b589300060200c52be2 (by decide +kernel)))
         (merge
          (checked 164843 391 0x4bbf02847ffbcb83866669fd3214b13267e19d7bdc90768da8daebf91afca335256658886a2fa0cf66df9bd940583f704c98bbfed7f9c8978e750a97a6541d816bea65f789b022d40657af6646ac6f6e9ea72c7248d192f5fb48807c2ef71ce13e2198707765de3288128afa1cb6b6aaaa103403f32ab75add0569832557dfe0833a6215d9bc8f4692614e3c9beafd096d7b606fa0f8842b3474ebcb33c2a4e26a1d9845d45159a989eb680c234a9bcbdfa20d161ea91050442a7eb8e472fd7a5937f701651e81ae65b1ce1a77b6a63919f0ede06d79ff5ebd4ecb233c713e9917256b58a1468f7a83b1f256413d15edf0157d9cae970d57a0bb46a5c5fc6fc38a470ffd8a823faee2ef4d9708320da81808282edfe1d203465f3d150ae5983fd4bb5e0c125a69bea8025f99a5f6b1e8bdd263c0421e708384f13f4ac5975294043f8e75613869c818183ad659c7e00b5176a67533ce94769b271e227c74b044343e611e476ada0d2d47892bfc5928571f317d6f5ebaa4ce3e8676afd8ca9eba12a301d96e42983009b41881b766218b1c9345b56 (by decide +kernel))
          (checked 165234 391 0x1cd55146e311f3c61fbbb26346e51256055bae58a0d92ad6c322b18d0ad636c65864397879fba4efded6b52bc32c618727c5e0b007755c4d12a9e884ea16885492d030908e6ff929f0cc8fe182adabe7bb2f82cfcc27c282479362b3938b2c3dd3b01a35ef55f3a558a098fe580d83a8eb0f89bc74b1ed253c5eeec61982d4dd3bfa3fd5c0bd3b21059abd214402b15c10a0d0057a1cdabd1ab68dcbe485ff611bf9a663a721205cc8a25895e0b43b1cfe00b081e5e65287828d78d1eda68800c9fddf20cb0cfef76184ddef10da659d6ca072da67cea958cda28e1f3aa39365fb6cdba703a5071f0e02097bb462f4ad78b276ed948c8624e788e1a540a32fd95135819af522b6c6dbfa5669d1182aafaa48b7e4e2ed126c8b43b2a6674ac12ddc9e4cea37753ffcd5017c0c49e2a91a0ff957f96f2c21cdf26da7da38d315976abd0e0e40642275665d0bd8bd3781bd4f09ff8e67fb6aada9451b4a7e50baf4ad93e66a1ac241bccfdad83d6a0d7590d9147720e7d3d65f7dcf8bafa77b67a10ea585293dd0b4c44ca80d41a2864e3a59091ae2a3a2422de71e1d18592939b10 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 165625 390 0x85b22a70d5363a2662768f9a1691e81137e522b2d8b8d244a9e131364f13ff3f45eee6ef7dbcedef65a996e4291fad5df977b3e8f8691c79cc0578bb81f2ab575e8c8ef177d47788a8d6b36d4be6cae1fab303763b57d432edba1eebbf550d8b553c07c30d091d19e0263d9e93282e707c3c695dc9a32a24f9ae521ad63dc77048978a7aa1c556534f862e91550e5d62758a55d13fee4b294b03f8c7975f1dccb54a6b415d827f44677537751af4cf6ac767756170c47b5fd793979dd5af4428e3979e04b7b4635aae1296c4651f97e95edb36fcbc19608221c4556b59bd522ba6d0788ddebf01a0a0484de7c3d7d6958fdfd40cac72b1d5a2573d82dd22e404bc46f86be53a78d08dc61a83d101ba41fd8f5b16eae83e9e78b77e0877dbd686d255f93670275c42d05e74aac5b55a601499b9da3246507909b6001d298aefae383a57a2f53e0d0ce961c2d22d7b0c023aa189fa04e71f7cc5e5d48eab14ed0e0aef3f3d06105b6f4cb0a4fdab7abf9839aad302662213ea3fd41d2bfbe41a6bdd0576f41bd2e6459564a9d0 (by decide +kernel))
          (checked 166015 391 0xf28a4776deb7acbb5f2b5c39e1de48ebba1c486c35f113077160f7793142c3d2c5b046b31f28216fbc7dc37b229000d53497a9372fde2224578faa677da83382a98df18c8b27ac4dec5f8d1ffe34fa1261d73a6997a6073fe985d855c210eed7ea2437e60df19e0bf1c9cb7453447cdbfda0d2e786f3ff6e2d4edc09098ea5ac090a86bf212237aa4ec581127d433b65fd983518322e7d52afa05f0152dbbc36ec17e1f960a3247d66ed8688cb3ebfd287ebdf9785b6ff2f8976e0be702f80be95d5d25ed5d17ce3e7ba78ab703de3c2f157b4513f7b9a70ac1e294990113afb2aaf73fee8e18235abcad269fd3365eca8878900f98cb7c7a012f0ec93ba4082925439eb12bc5764604c6b84d8493ad9b934799d4782c9eb3fc43d04b652c45283d389927b5c0ca67ba85eb9c70236f36836639f0779d1400fde3d692e90101888d9bde91f5bb1fef552f57b02b301999bf3305691fb3fb9797e837ad48f95402dde8cb76f2406e43cde65f7ddb30d8c1755d1d77aee1ab9f7fb6a076e6736371b52f4b3bd660236b1b923b3aea6b6a46b9a8fa8aeb5619f56f553bba7a1ae85fdfbffa1ad3c7b1fc1d9920 (by decide +kernel)))
         (merge
          (checked 166406 390 0x3ae71dbf90a875f50772efd78f13e4161e25b96ca1e94b01aa74de4908dbf5a15ce2862c2627819e86f2338b65deffd8f6c6acc9b5467d8bc4e78ec6e5a69d12b4b58950a8c51fd6db1b3a8e61461f58ed563a80d2e56b425069cce2f3e770040f6e2a9774f4404529b7d68181bb1801a2cd0090a08c032893d3dafe4c2353db48b954c87f1786824bc066547f05eefb3f32a44833703440fee9462062c0c42524fae163b712a4d1efd0fc2b7507d20414a6161cde8cfd3ef6fcfbb0a9f4e38e4640eecb7cc419334a10433313d5429479cb836a4972e988cddd96881a0bd56973a1a76dfd44fe6e69a338cb3d38fb6af89fa68bd20b79947f0ac5cfa688d716bf92a44c0e080f7978f5da16d100a9efec292b2f0ebb3e5c02b9efb0300d7c3be6f0400e44ed80e0c645509a7e0e6f5c93a34f8908b352c1d8a8c4108d7dbf5aa775514c5cc8e096656be7563bcc2055a33ceb04f26b448f8d0ceff5003fcec777f833596758c139c02be1d0325a889bde0529221f92f91ffe7cf7fff20c3c1f4ad82585a39c6bdc78b0c5f1e37863 (by decide +kernel))
          (checked 166796 391 0x15a0a67259c1841294386c637ce12d263f976f12bcf8ae6d4fa0c74aefe98e1f1bf8707725f11bddbd6725c8a43cfc9d3316e85e10811685b7cd6e3193ac3eead443a61e9de23ae00c1f663faefa4242d774983ea6d40d91df696fa4122abb808782eda7c911ce2974ebf4b3a38596cbe6da841ece758e91afb9a0ba019a200226e0b5b6601da7116c2df793b2cf5370a5f184b31cc5af35bf311eacd36f65915148440497d0535e990c6e6c48f4842a7284aa22ec667b0887eec00f355556879d228567ef3818073f622e647f30152e6fd1e5b811487c2eecbabe87d1b406b7458f381d8e1891d7f4309ae8925a0a23f5bb7fdb89a8b9e30c9a528eb6d3e2741ee4b003d38f43a61414526c117eb21ae38defc7ebae3b5eca7bf5f1e5839a67ad7fb77fb098bb9b07b0c7e859015f606017b5477947c8f3122d83762ce1f16d3929e3f384e74d739a0cc2a2237eee8925fb882c5721088f729d2ef2f9a33344a2c6ccbbc73ee5df2d738117044a6665a5762d70d7ad03e155e22d18efca29c23a383ffcdb59db487616ebfc027de70 (by decide +kernel))))
        (merge
         (merge
          (checked 167187 390 0x15a3f36885f30228504f82da50e4dd52845a7bdcb689659b2ab78545d1b803799f30211c6e7d3179155ea86b3bc4a26a2d9b7155d08cd624d7f697365f73df85c5894595db73cf4cf99eb388d03a9d80efd8c6a74d7d276ed55467f8b39a514851e2bf7ae624e0079985a998d05865be9bae1b95338ab3921fe302c0c3bb1848b023eee80a817bcdea87161703b2a433a380459952134943c31c12368651b4d230468264d24e3aa7239c23a3d36e90e86c3e7f5ab370d51b68c0f4e88f5ca1a27299e94cf33eab8451db5988a3ea5e61dd929af9b36c52c8563491d223538d7897a6f34a7c41ad70b7c4679960c4096dc99456880cae20916aa18fc462bb51670527f10fd759b411e94a81f91ef13e189bea619fba47f39847a4a95096480f9009070bcf7aa689fdd4db2043af514fe1c59817fb662d11ec3b1408e80ce65f267fc8c457f2e8c063a650879a2f1102456780881274bbc66efbf3ab22efce9bb2e31fcbb481f09e28824142bd938550943b5d137ff1c8f837828e16826852d025fa455950942d9495d99da60726886ecfdb3609be0 (by decide +kernel))
          (checked 167577 391 0xb7b768671e14a788dc1172843e66bd851b2df43e5f8d0fde39f414f8fab019084e8f879cbfc94fc2577ea7850e31625a44b3aaf7adb1d7f9d042a06e2c21d070f75d55d249cb392ecd6ca0e27713917d8fe7c9f5b9137557ff744df125f0b2e03f8f81091399b95748edada2aaab4f5f11518d48b89d9e2d0f38ab4c1235af36fa0f5a10725f3993b395ae88ecd3d9d52ca0536c67be3e9a60d7b61e66d9efe0f7ad5660b902dc1402bf0b19411c210dccfe3b243bcf1672062091dcd5c44b3f5c8e1e58bd71b054c79570b20d454a8f2dd8b3da072a1d778181da9db819333f10ebbab0b84664d99a7bbb5525caf3c053340abba5f7badca9e6c8acf5b86f9e3dc3c849b298c8439d18db46bc9d494c92763c93d96c15be5678eac5f8e5aec508f5ccff5e567f778977829ba700eaf2bde003166f891287d881b14cca9efa589680a7df11da312d9c95b957b69d931bb78e412533c4eb7c046135479d409799473ba94e026b1e829cdbbe7b61c0c326dca577953035e9dd1235ac4a346bb7878c80050f43ba044f7b9dd1115b9a3224728413275aae2fe21205be71412e5c7fdc86218a36 (by decide +kernel)))
         (merge
          (checked 167968 391 0x71c93f9ff3ae10c0652d7dfe928266d0af7db5c630bce5f3307201f9dde283183a038cae8c8e04650d2667d3584b2ff028c9c6ab6fff902ac1d63f727a890a7c706cff6facdd31625c6d41456dfd3a72b7725161e115123216ee1f5c80b0806934a9b29dfeaf517ab456f2a0a601c4162d13ff34fc355b29ca56e38631388c2d9fa4f729f24a2acba20723a9ffe8549a044231b93e73c77f66474a2f7b295d1cf40137547c6c150c847fa044871afcd0d40f4e122ce7bfa7df792807aa9e1131be802a0a9c378eb8205273bccfcd89a8b756d558cdc2660fa457ba77430e1f6f0baf545f2462613a0afe2ab45d4cee3acb64d7a9a0524b06983ad66993fbf0fe40fdc8b004404ddef4a25212e6831e22620b86ab935ca4a8e943fe8f789d8f76b45d2c35dc091639908e252e12c0f43a6d3971b2e4609098af5c64eeae2c6f059fdc5145cc0dc99eb7b92c2cf896d3cf982f4b23a7f05f95d3ed2b35cec2c1200767744dc4f8bacc1c32c7140059eeab2203c20db6284bfefb309e78c364878eeaea5c25b8c114 (by decide +kernel))
          (checked 168359 391 0x11cc37631e7ff8e72f6a09e45b5d38c3bcc1f0f7ea6f48a40518701f00e821b4f71df11b6341e9e38fecc03f77941ad5b03b33fab715e57db8494fce29982b73ded34dca89d6988374f0cb3b962101dd8ae6c0b2db8d18d9fcc3d83df009db31bc20e24a7c6308b4546d7eaf8ffc80ed7b0e8d69979ca668b6dd118743a599dde4c0b321a1cbf3fbf316578eb2233b870fc38219d4773f72b780a7acdab53174351cad67b08c145980f4fb027d86471a93e687b8e1bebada9be6cb51b3b0c8b62b94a029890e8b841b658821dae546035ff466f704e26ac793a6d03615e47450646edb792068d0e00c6ad2804eadf8dac00ebf58aac1ec367a1f31aa8c8d6466eb263b3a008027200ff71904b9703aaebe621276772de2a1f47d70ae5dc372ef174876ed2d0263181dab67a2ff08c0a35df8361f1d85a5daebbf19dca3b2d352b8c2a5085958b3b412127ec90def0edd4f9a6afc55e40d07925b9c698ca8fc82924759e7f274ac5127dfc80ad7bd399349d0fb8b217b37042225421adc2a7ee348b7df34cb05af04c41136a5f35a623054e29b3af270c5619102ba164acd04a216620 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 168750 390 0x39d0b481eaafd7b712ba605ee36843b3d680f6338900042f1cb4f1aefa5dadda3519eb7c9b02ccbbcd9d59c5eacdfb97dca42b3f23e2ae30617fb34b501712d39d6af04bfa4d13937e1edb47e388bf960348a499d2e519428617a7a92802965aef2b2052c4691df69bd0b4c0d6b976ad8c4f0e035a101d33a265f060c967d0c446dad337239cccf746f8277d1ba8ef93b5758d91e88c3f35a8bfd07a774b2dc265e24d854796f56515512209b6131a207e9f4e3bd28dc2485bd422f55097a9d7ab7e2ee52d757412c67cbe243d1c63fbb6dd02c518909057e1b4c64bcb16f84cebbdd39b9a262ad417264170831ddbab1d1d41e8433295dfcf520e9d8a92cc16a01846071b6a924826fd23c04ec36a78f55e4367e5a98adee325a35fde05a5c875e635060777ecf6ade92faf6d7097a9378a52fe40ac1fd423ebcb91d1d9a9370572de54d71c36c20e4f020e39537afe584b329a96e2dfe60d8bab38ac2263a7f40c1e29d0b56a5619b838660e639876b0a6428fb054a1756fb9bcb8dc73684f50ef193b8940a4311539d6f54419ca7720558cb397889aa9 (by decide +kernel))
          (checked 169140 391 0xa8531e85932af0bc511f43afa00abb2ca0039509bf8bed10f44f54ee07cb1393094f83b8a3431b30e4ab644e3eb36ed43338ced66e2b70a1626405bb4b2f94ba5c4a6ed8b6915f8d65c0d6ae7f34213eac163d7a0743678c1cc58aa93b702cf741ec3b349ce52db0893b89e28c0d7a2ed980254bd008056fe2f0ca40827580c09ff970f401e2ebe82f2b7f25fd4bc7e660cbf80e739440e55661eb11be2f06d76fcf69c0114f2f9b189307966d33ba4939a17b8b0c7f83fcc34659e71fe4c56ef4662a55ac8d896f305833def8de859177e787de28016c092725414ab7a1fff498c6784c97e196ba2b39c2090b690de89221a7e45647f01c72f47022375c8901b0884c1ace3f523de91bf15015533c9410ac6c29a93b26c9923abfd64bd0c8577d869e59cf91b2ecc811087ba13b2548920d476a89ac513ace996daf8d29f6142fded64d9a4b01a52d71b8df77fb732cf24933bc03a5ab75beaedc59c454e25056afbeda1f657eb80186212000f4772dbb465e5e6a6b522fb331774dfee5cc3d559f634d417c413c561831a6af44a7f2 (by decide +kernel)))
         (merge
          (checked 169531 390 0x13a585e65ff30a73a221cc1b8c8b2075d65a2f308ffc392c52e279c763f65595f248318f50e5385e08f2e3910f1b5cbf8a97d3284cdf76127568a8d96c25c9b5b860c719ffd5e061e32d180425980578eda09b203ec622f6658fe907e88bd0b7fa5b2217e6461bceeb8332d654a9ca33377931c6d45376b24ef2b382524910e0cbbbdfe70512f029568c9a28e37d1c392ba611a111ad1d27631d8fb0f77198b082ae71f364ac59a7b3759318f9edebcc83c116ccb2e8764ed33f4020c143062372bd87d5fa15b2245aec1b4adfa96cd59e9a094b6666e21c95a7d44faf36a68318ac12add9e6b5e8e0a3118ba47b42a16c01eac22fab150117858564ef9cd155696d8e95f6d55a70756ee56dcdd3fbf5be6d67c00e5796424570d37d0d1994946a521259781d5b9b9fb8836c12b45068f4ca47fecdda35b832dd4f9e3efc40e2e30d1d0e8017f548b4582a55596a65f2caab24cad7cdb42b00889e4ddfc0dcb642c78bf5a5898e23b1175a96c1ff303d52112d7f0039d679e4ac01e57e159e018a33457a1aa11956ac231e3e099314ce60e7154e68e7f10be215d555e24971e7d0 (by decide +kernel))
          (checked 169921 391 0xd135e8f8a5d5d0024b327b46048fc3c458c82312b15bb04c809ab54e5c040cf49ce1b7bbff273e506fce17d51e1e3df0c12372699fbba9d4aa9447090824180ce3c71db52029eab245d53b511fabd734207e71ca26ef2913ae148316464997975bfe94563cfc069239ed9d2388606bdb29a580ff7ca02ceb10d018a128e7f8d5374bff8c7241b256b45c1ca78e9c4006bf5b359f802dfec8af9b222d31cfc61467d7994400119160db6338f8f55a4d8e459671c107ff3a04ccba9a50804b8d05afb1277514d8b58eebf04623d8db2ee26d79c25ff65de7cba9496e9a9fc3ab34e60722ca5a7a0d5aac104ca008e9403ddbd3452cd0de098097af2cbeb9bd042f246ab4e733c7b82c4c2ebd420ee10b8d79fd2dee61c9f9cda9dc6da3d5ad1bb61f635f465e3aebe57b0c59474ee67ec9c73911340252aa8105b57763d8dab0d184df9bc2cf4548cc4a77edd91d7d98488eaba682328d2eb93beba29b3fb0d28ff9b0781cf3d1938b076925c432e80f7f7a1ef63e9e38c71f765bbe87b97db3de6077b7e489b67c49abea4da6d7d0 (by decide +kernel))))
        (merge
         (merge
          (checked 170312 390 0x17fe02ed6285b2756bc55d6830baefbed8f57ef12ab264aa0984b4c8f90d76bf85537b41609f98c8a14401b820c7a434a61e5224d748b4ad6a5d5cd389428d49224cac60c0379dd78f93d230d2d266e18c29c04adf64cd19a9dab8b79c83b4b25f75d0bb671d3ca1c35d2f9f711cb50948f9dad66a70226aa203735ff97bc838c01958e7269925084c3ece5678485203278b908fb9364f7e203ca0ccf82d0deb0bdc964a07f1b815b1ed8dbd44922bae0a84751c6397a1749b36814e2d32b77289d9c95385b6a29448ca5b02397f8a6554d43a8cc9b2a9be66caaac975ef458df1f0271b8282ec3726c5492d56c66579d2df90d7729607e83016c953b393a5f3954fb8815c8765c8784db415d2b59c2e50a8b98352446f13d65f6430ba7d5a0a738dfee465328234cd7c0599630bcd52d8ea8fc7cdb4d67619d312fb634cdd2a5e2470e39e6a9e395c40904e6f2613b21579514e3e3167e3ffa5ae37bf55d48f7bca09d8988100b15d21ca19a1505bd8f9802d09a59d47a756b51f5a42920aa169f048c166e0f889fbe94bf2e7db5c95d38 (by decide +kernel))
          (checked 170702 391 0x561815809516f0ca8a1309bc1039ad281eb225e5356e661ff63ee59eabc1c986b72e1d222ecfb3a5402cebbe3bf58a3ec6d8d2b572c710d7056654e78c0b20f9dfec6b9e4bd1e5ba25c456b46f8fab9321b06fdcf7035530b985723083e2f4dcfa83657a1e3cb617cf40a9cba820725c43a724145b7dddc9e92eadcac73c9b060b6d317ab397bf3ad06ea7c5c8f7f6613ac4ad516b766be3a1af98872f0cd0c61048889041b9f6806e72f96552b348215012601e17064d038d357e24c6f43e53249b7ef289d2d1180fbae9b5fcddf49b75876fa8560a12bd04d3ebe62dd3a6b4c86682b779a4511dc17d667c90bd830364369844274f3327cc4a6f6076311e95ce0f77e71c544de0b62d16ddbdad85be256988884ef6ba7b14cb87be38808f8081d17f645605dc160c39b10a050efde16ac35b8afd63bd7ded75d155218a19fddbe38af4af38713548fec92132f25d4f8700948bb1ec65dbcb4e5e4bcb3ee85aefaa323900ee2f633d943e0688f8136139d0d8398872799dfb0ff0b406b5bb9de86dfb12868ba67eec0d35b32c0497c0831f4fd2 (by decide +kernel)))
         (merge
          (checked 171093 391 0xf3bb98e019b183f7af5c0ba582a1036691dcbd46cf4211480510918184671d4b2389fc37370ca3ff6fc8f516d4298d28072b27821f640d6f63d64b8139a16808fb75133d37cc97d31a7e57d5b6e3f7973c25620c10e8bc1a696eda500c2badc5bfcd5d25e60f9117986c3ca82e153d8ccbed7ec5f9f09c81632e4a228dc808b040351c586bee59a238dd70738334e97b1887c2a12cfe191341e9df4d7f1dc787ec84cdc685e3d7580932e1d435160cb06a53e6724156cf2cdf4295abe18c4c9965be314f3a6a30989545ca5a28b27d3982cb57abfe960155faa782df30c2dff39c32eacdc1d5c8517924529b2a8e810ad98f869314d0b2728d061f8398054394666255444da1595df78bb5332426250fce7370845f4c8e2c628b831495376e9c5b96726da86d993567545de3a130c3af614d5793617a891365bf409f42ff160833957971ff6e719aa47a18ef69376ab3f4868abf6c99b8d945572cac112d7925df5a6a5e1c7b608676ed730095439638a4c771d2e7ea111c1f94462f59f364f5b8e9ba05fe989aecae918091804f5abbb828685297b2c3ee25 (by decide +kernel))
          (checked 171484 391 0x2cf03883b0b6f24f25b54010834f35ec53f467b4e9a9e52e3bd1ed73a73c58bbdd99a6992a45c80db623dff74e74e93dad125918c4effdac438eb81a50f7d50cf2bef1d12784e5703df4071670d13f4f12f2dc7ab25c785ad134bfdb2b1f0bcdcca65745c25f896d4896af60df320a6272c69d76dbf2d0445555972ca499c56fc10e51a9d029a7c598506bf0a484f63eea3d6448f4ae56573cc0572003a36b348939c55a08a77337869633f6bb4d16c2daa17c328956dd104d8c0eafa9b25c943513c39df87258c596f551c48ca9b0ec30eb483244f5d9d4139e1b3acaa9c53a9de7f53f77547bcea174fe115ac77987674cbeca83b35f6964d146b6ea687a40c86e27ca36710634007b15ce85fb1b2469f003aefd4c06d167c4ab83161a52709bc5ff3056ccacac55605ebb4cf837c9fad6315f3cf4228968ca7066116645df8c40d23fd1102bd2f739120a9db5af8881afd4cf6dce996643bd5edf51e605633091be624761dfa8f4162c1b4292ca7567b7113a1d6569cde6d5cdee4a368121cb3c48becd98cf291cc9a6606fbc4b87bd11f1bd20fcc486a89944bfb2 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 171875 390 0x1b2ac9826f15c4693ae11dba4a1a6edeb70a8c76236f6e3f64de840d90299a7d2697c85cfe02dcd18d2ceec3db49359171b278af1a27df1de3e724139a3e8e45e016dc2e1046819ec6a63e2236ef0a065db0d6b84339008d918e5dbdd0852ddda3411841bc60ec432a6aac617d7fa13c11548a96ec2758a9a92d820a478ca98f31ee94dff4aa6f28e2b1a359de30176f4c657a1b13cda6edc04679ea504e24a90a100a6cafe5e23e0a5e326f0564311fa85619d74ee409673086f09d284357b4f3816282e85943a1cf00567031a79259478dcb1e6ca400f06deeeb6c1c41e69598ed42d72476ec4c11904befb4d7c373406169a3b9b96c91eebbd6fb721fc5ba3880e0201e2e694e0db89c8834b3d84ab6130d652eb502c1afd061e02ee60cbe19b636ca80ae177d2abab54462d234dea22a37112e8ccf2955621c81964074d85d31de0df6e6dffec278a8e6c9716b0b2a1efecc69491580dcb02747434297585afcc57ddd44d66cd95556f528d66da2e80578f30ce58d148091326a85b065430e9df6cf686723d20b61a2d65 (by decide +kernel))
          (checked 172265 391 0x8015a61dadc4fec3050c8e5211fd7937b0d8e7ee4eb774ad0f3152f70b8915aeb9b88f1801a64c14effbbd4f3f13e7ed59fb9e640af616a41d6d1d32c1743f4b9b26d2fa378cd990457cf1565e8a011a3ab74e2e42becc5d9a55c6979d04b00c34b3fc5fd5215c77bc82a5b38eb2626bfc95bc03957ccd0ff025ac436026119de107efd28da35abb1fbeebbbad4b56f9d8efb56a345015a94982debc22bf042862e082a1c34a5aae7113018fd2b4adf23aee606f1dcf60031f79e202369c0bf149c6b570f4b96453a84886734f953bd4403b05583dfc788ed7601a7dc353723c984f50105b3bc8c54559994c6e3872bd2f97d12656c2ef6f7b4a347a68878039353249aecebee3861ce6950e99f5fce41ec418f488bc20b8354892d6d38a0a9fd7019db57ed89a03883147409f332c39132e9471b44cde08a4a53c73145978e6ca412f1fe404c0b03b079cd55fa8e15b126bd510ee7f071d7d3ebf521f03fdccb4b00269e9411adfc2872e6e141955ffc26bac0dea1e2633861e526a3bb3b9d5e78d72ef2530d25170b97d4866547ea2be70b1a2c6b5310 (by decide +kernel)))
         (merge
          (checked 172656 390 0x28671ada64b9308df93430484b9b045ba768ab32752d904140b13733d52b87d417610178f3f6c712ed2780a8b23bab17a658a2b537ffd7bad05472278d96d47819d88f3e9188a05e0b849003c5d28f343ffd7d12d56f109686cc8734472882edb947dd1997dc800d9d734442b8c188836527e39c001b44878a6fbe553ef128ddf64cfe06bccbf32a7d326b68ea27fa385028ace6a0bfcb67d629409399a7ba3108ce1cdf6d320e5699271e3f2d4ccb975cda34d3bfdc25c934e2948f9ac8bcaf3b85fc8f38f1dec78b15967c59c5a2aaa17bfcc4b2d5795ad65db03c8de21326da6c9fbe8ccc77346757b7283015d7a24903e793b5fc674d39666de235d3c3bed97cb0652d205385ca4100e0f3810172694a156970732b4e552807a82a3fec9b0272d2cdf8dfdb15641168ed75140cf7415233254c1e5723d7c1af509bbadb79408c56ee77d3c46dfc68a28653d4e13d2ca75041678f357a4b464b8645464287dd193832c490f9bcb92bcfce8094d7ef0f88a13a067d3fef33c290993562a65945e3d2f0e13a254c00e899bc61f (by decide +kernel))
          (checked 173046 391 0x24283567bd409dc22a49a8e0e7478c177a905acd434a28f527c13488c2bb5b065c72922ff6bceabcaeeb72cd0ab600d2ce6e8b6a9cddbc049762537a75028d5dedc3e503413dff22229ca4bc8892817086f3da5f2b7aa785a36ed903b9eb880102fe93b1be14431907d3be3bebbd612992288fb7f36b9c6e31df5704b8e94e392bf5f83c5c68b51ef4fe6d1392d3b3c43a527bca213696879203154e49d55cdb663267db0e533a57053b76fdcb389efa6f5d29c2b0b7d961766ad127bc07f49df4c93245c6143f4fc52232587af8f2b08fedf4e8d5de0f7d8651d3cfd1c46a6650aff2f6d717ccd02c20f116b78dd2f4c070b04799088f01691b84e0d6b07112820c4a8c05ae1e239aab9dd156395f59ee73e464d78048d2beba1f42f20d766cf406801d19588ba480e2aeb1863cb3fa747dccecd3500004096a629693906ad10f184e466e9778a1d96c1ac0084d9a1c0e4c11ca3fd1b1c6d5428f5166392eb31ba52ba90128718f8ef28eee51273ff21107bb7251d59eff93967f506db6555b4c7d1762059981ee8d869 (by decide +kernel))))
        (merge
         (merge
          (checked 173437 390 0x690e42c5b94607875e8436603e30df84ec01c3e2e88bfe97359143a8aedb82f047847128b86fbad1ca1bd774e426413afb87f8cca17e0f8f48a9c2965c72945b3803307ff1a618dae7e1e9c1a4c611189a562c716900f5b334a8c08761dadd3da512eccc9f31d7a59ea63c18e05db9a0343d9dbfae01b9f4fb6bb7d3c2c6611e9f03a57df920059134415b72b7a8265f6cbcee10acc99c73fd5b4a7a325e0bc90a788d97e81fe7dd1b6c283cb1e33db183be4186db1cf3915197b5d7236356275040a4dc3a5921e3bda99e6c16633f7f2e0ec560d44ed187edaab7ebabb75101f4ff9f09d0adb3dd3d452d35a6089b14d4c0e2a757ee99d850737458c2c515cd62fb4631fcafb486601fb9424e25b929d1d9b8260ea665ad231a3ab83c98581dd4e20c1dc2b20491bf74a59993bef03b651f78467a08f7bd6cffc05fd598dfe68cab0fac055ede2b3d16bc73a307a6634c2da5c4ed3928cf114cf9e194412302a667e486052c0d13e40558aa895bab22d95c5050329e354d0024a56150f7e101b7902103e4738adfba69e8c57dc033b35180afd7102f173d548e079a1714 (by decide +kernel))
          (checked 173827 391 0xf2cf586334ec784a97026524e97eeecff5dfff6afff1f5af01827683706878b81c2e3a6a99c47d3b20d4a0ec4aff3c6ec8b21274f3e24f1a294f03dda9d3b9835638a0bc64793508b8ecf18f687ec64d19771f867c01348148fa9ff11ccbb62ed9188725fd362b885100d569b3c076c4401df37a29407ac0fd514e801942ab5a8454c53b49cad291a56af3b82403c077e104a0e3c6e1b468cf94a49201510f0b71ee93aa6959c30432d25cabd4296f3fc83cba6ea17cc1e5acf491ac79f9daa4b9b1cc963d1d50fdad1d491a1bee05ffb4d334256973035e5a40a2cefe6de9657a361354f1f95a2b477da152b72de8d8cc6cd0122322c2d366a62c7460de43b9a8f7296bcb4c1b61183e0ff78e69c76d9d7aee866933f4d9e2968aa87cbe2c3d0791c4eaf605955b92ed01e85cb3c5a71435fc9eb4906ea4b775d338e3bbb4248ac1ce3a85f7c03654482cbb37add5b832262f27e3ca31a3540b22fc0b96161f6aa72b9047df18911e53d81005eab8b2a3e4e6a5a497f76a731c2da4a8e80f5e18f5b9d36b37dc3d12bbd3a22e1cd7156455be47d8d7529 (by decide +kernel)))
         (merge
          (checked 174218 391 0xbb3d8ec345ad1561162f5c1163a853df0084c633740c6a58a1072df181b25417b06c6abdf560bd817d705aa06227452f4309b5f27d0cf89fe675cba4de135471341dc052efecea6f6895117a34cfd69fad398740695c80d725e225300c71ebd62cc3a49eba07bd160cc62e5c3267199dbc63a69546deae42fb0bb132e294296a1f122f598792bd6eb9d8f48e8a30d2e0f9c2eef314a937ac9d66a213b6ebf1e22d4094eee9f313ff9268ddce1dad3bb398a471b3b31f147f0dc073739dd9bc1e4a94ab13288e7d5fe1d444e24a125de683480306d8c86c02a82aadaefd33fb948e6a60381f56c1393f8e233d6b532199fb0fd2cbb90f4f1f882f1cb7641a8bca7c229d11d8576f65c06d19d4d97edb09e302b3cf0d6788ff73c5d9a096497b46f62f091c34770e4b5322931e58962113a0614260840133090ba2c14e4829eede316c36e72d4aa2dccf3d7d7d3f9447d9ce8d03789c16818dcde898c6cf44d9cd8c4288b0250c0508e1a035e7ae7593087a8c3a86a33c02e8a8ab1762344f5cfd34e9feb9529fb8010a50419c50dcec50b774aaca23deaaaa3fefa150 (by decide +kernel))
          (checked 174609 391 0x19c3ca905114be03a1f2bad2e7c8161cd5b01eb83dc16a4b48de9cbc36f2b69ff52f8ccb4fcbf0f93076e10a63f009f330f58577360bf3c6d41d7382678ba6b1ea09d6264fbd098cb77e05817557dcf87032bafbfeb21abfda5483f6018dbd9bc5bdce498b61f1d28c08e88e8ceb0cb1ee425e275254fb1396f5c6b346c66b5b63d39de3799863a69d1c8c334947f75c1d14edf3da48dd654c610f5a75e3f6b48fe1666f77f52f4d1b928c9a139ed2e4652f1b1995858b66239b05b824d93f1b4484994240df773d25664aa7af6ce2c0856962099558439ab78080dd1e8149fc03c9560fc3deea2fa98d55deb9d4b2301717360150dc03d5511c1b5b47bb1d0bea1c25f0be1a18b027280e708bea7f50fa46abc7c04dade9f2c8eb18aa6765c69d6a541bcd0951a0995443956394771325a10f8a49ed3e1caeaca28bb38a2dc70626355e0be5f83d9309bd71389eed3dc355885f721f4077bf41f7096a0ad150528e3580b1770f4f0dd1b79d94843099d9a93109a5a091030b8d3d690d4268516e12 (by decide +kernel))))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 175000 390 0x4e48e73198388bb27123e342dc968464f6be4e2d93f5e37d3073d04b3fc7df4008bdc71851790797e8dbc966eaafee7241e4dfeacf12c0176a20267d2b09e8dfabacb17040621b9a22122ed0ecaa0995a5eb3d30b8b54184984a8f83f96f8b9399374692dc1d77bc597f7d26cbce3ea1ca43fab5f3ee0e3dec5bdb308d203106459b2536abc8e7b5c715e713814747c049e6e61ff327cf8a2000ab646a25a0c2b9056a3dea606b86cfb7dbdd595b5eb504d3f746fd86613b8cf26dfc5d2379740cfa27e4e4106b70ad905c1349f84726d46815c2d4d54a1b7e87eb148e16dfea5a2096e873cbb68e57d6f2c4528332e28c3779add2d65a7a9d63e1563155f352c71a3a5229aa2c83903218d67a178b67033299886e57242e71fd1776051639e5ac904c1b578d92ffca5d042e3e615e822f2733241ecdf6ee751da5adb2b7d9e147966feb7ba8054758552fdd276232b86868603e10f35d4f7bfcd82aa006b7951cd6e2c5bb52bae3bb7f0efa889fdf9fd469c3901478b5c539dd9efac509f3b5ae9d2e4f38105f0c8889ed468a9d9f316a7dabde (by decide +kernel))
          (checked 175390 391 0x21d0a255d2ebe017809a7611d82e0804500beb47a54134ebd2aba780ca5076a51de1c547a81372a385ad90f54e16d20bc3bdeee3ab434063cba1be9fd172c5c2655c61c08a3d092aa0244f06dfce4a1b876ad03e99ece0cf96c60165708514da2765d7c9c7a6001a012822ab1e357a7251329a14668d616dc32762354391788196308e90bbb7422278cc82382a2f5d7ba710a9a7bcc2bb05e3d880097f8e2e4876548048203d0e6346df661edb36c050c5b0bcd279f4b72968955ee15bc4ac6dd4496c3679f4f69d6f47ee6beb01bf9c607d9d51ea539b3796257759ecf3a84633ab91eb4caf93735af729aea04b8af91532580a7dc90dc170d0b5ce8f8bf4409f3658efc9ff2cdfdb117eeafccda650c53e879928ec29cad3aabcc0ab705eaae06df834acff5e8f073696fe37d10e56bd4f79281172317dc8f88e0037ac0bfb2606b5080648e66928c6c50ad1abfe74a0d171735e3673adec40742bbc3b84cd93b9d3a3d62c9d0034599342f0968eb8fde0b061f12c5933accb9cc30c63ebf0c895a6137f2a80263f0c141f6b69f6be372672fbab4ca585afa10 (by decide +kernel)))
         (merge
          (checked 175781 390 0x19cccdc349a1ec2396a5de8e3eed17799d1022c5ce280b20b83bb817e1a95a6b42acf8dbd62c19ab6623e4c82c944ae51dd98fd7937532c121009632d36dbb2d1ce3b689c330598b4a31997d06b15bda5d76e945bf5c509fabc694d10fad52f699f564ee260b7cb8afd04566266207e2926e358e3b79175a7d64e59088d196b0746ab47ee7642c31113bfc5530f2fa9c25a3ce6c8159f7721e49152d45d4e456484f55c5f040a6282cb32600b2e6a2580f2f4261a690165f1b17f495b6ad4ae70b0a4e394cd7bcda48378472b2cead121654f65b96eeae6f2b5aaf84e07d513b4ac9bf210cd1ce4dd4e6e72a91c38253910a32434b5d6b92421dc6ab064e7dc5d591fc0b4d0c196710de8b60e08c0c7705103e142adc658ca03da557536565c36fc154f1fcaed7075bec470a376e6080b28c5e462695d8146ece71e45a6d7b37a0d4d364a33426a3a84c1fc1f9d7137501eff6d173beef40b19ebb1b73153362081eaa419413b2615920ceb2eeff4a959f4abd142b3702bf1e28ec9abc5318a89518981b5c2d2786b4c37ef2ca067364b9548db52bd10a54c05fda558ef115538502638 (by decide +kernel))
          (checked 176171 391 0x4a705131324c7f3499a298fe3f3e0f955e93e88c6b9c638309f6d9e632309aee3ac25c28a562670c7939dacfad0e19bc7a6b750294e6d94b62346ad4273a8de4b732cf73518f0871a0548299695cde991309085547532257e813c8eab1c0498520422c4f59562f8bb770d57b03f611af2c216b7755c978eec77cf32a91b05be535e62b37b48df6d051dcccd912ee7994253dd80103cb890c6e9bdc6cf1fef8b7ed8753eb2712b32401a8304d7d7eb998a71dfbe631de28e9e4950f8e51ef0141ba7c5a64c86405f38e305479fc71f1e142956467427ac8191997f6db79d35fe7d72679e10ea54b0ec005e945b94e92a5cf63db4d93accfecc4087cf09d82cb4c2092b06eb9449bcf0c52e72f1fcfc13fca7cf47aa30309346b06f32417212ac3857ed2ea3c557a5e5178544f8f1abd25449b21a5826ca43cfa0daa21131a36fccba7687f7e2b9f5604b37d9cd2a6005394766cdb3bbe42071577f4fa44d20e2eb51c4fce0d9223536d641fbbea7bd732fd5d043c934bd800685c4818219307b80f92b7adffc70d2f5862 (by decide +kernel))))
        (merge
         (merge
          (checked 176562 390 0x9c63172cf503b9334930a5d6e0620008b21a2a9517d415af121ca28771ebe7df2e927e9304a16f3169a4d5ac706b6209b35bd8d9dd435b9842fb2ff81ca5bb06127e16a69f8fb4803288bc16d4c7b5660518ba8fe7aef95bba6afad5f4b899e5debf2a1fdeab02a8e280ab87849e54cb267539f2b74cc45c71b94f552a59b8b4032901e5625aa4be0b19f1cab259494080c30d41fe278f31d0f9ce924d5f754ad8be14638367345902ad30d6c2b3c7ae7a6a360f58e34781c2a89676deaa63262c962dde02423967071f5cc2ce6e746ffe9d3a2cf90a61d555a7b062d3df51cc0b645199d8aa8f57a9187ae8a3ac3f2a751b38eb7292ba01190c795755c17d23ed1211c606305c6fcb4731a6b191c93940dc648328c8d7bfd11102ccab18475d01272e454a33cbb681f50cbc5a465d83115188348efa4aff37a50a36dd8669f61407f7805e2fe7e3f13d3cae29c34a4da07f6588d160cd04e968974b0039f60c46470c1059b0512bbd170a58e62b5645c67ca6218ee717525de8f1570798038ae9bb73c74a85599a3cdf9104823a7ca2523 (by decide +kernel))
          (checked 176952 391 0x1c775d0e03832d51d07073ce42bb04a36792b702a3c82f2933a4fe3d66e97aa72ff3c3e94ee4762ae33ae59ab3387d2a64dc1e1748d46bde918f62018b8be6b9291d4b5d095d59910d274fc3aebf96b6f4fde1ec8b007e304ceb7117231574a6a28f79b2ade8a4e04ec4ae1c104784cc3cea5dbb01da3aad21eee04b9166119a6b3c752ea485a80b6afe693ef6b767cecb12d164353a260b13d36c16ebbda023152cb6d51eb4e06a15feb82e4371cdbf012e97ac37cf223ac486b36bdbe0ba5f7a20bbcaf8d2c9a3cb184232fda8c781253cfc4620d020df18b3de3e1e00486d1a9639a5455458b1b19dcab775d4aff4633e527c28aacf42f7d0265dad32362d2d84208e18f9e2597fc7ccd26ff522c2684228e72d16ab5ce5aa9e4c88a96a7b9a89a82365bb0d01775c86151d7bdae900ef17e6e1cb083952a5f8e782cd8d25f9b666f641f033cc959b019b321c5546f234af0209e4c0dd97e255e063c441d6dd97067c961a88b0807e551e25a899a24c581b5009d4c64c35d196380f117a557cb6f45774c9e045da30180dc88fc420e3317e2b65a (by decide +kernel)))
         (merge
          (checked 177343 391 0x333a2fc06c40019d0579d31fb4e0fcbb758cee673872751c23ebfaf374f3835442672a1b630a5f0b23dd09e6c8f334f41ca4f3eea052a4bf37591e248d9667059a22fa4130ee9b07e6b0327e282e39a7a3015c8fae005976f8d87c509222f673236bde3251260cb80b7f919e9e631ebd3c9a9277453dae63c6a1f138b5febbcda7207c5e19d10b96cbe2f6658fd2163c4072a2e41a2540ea0aada6c25cbd63d98dbc26c852611eb6db34ef02d0aeb953060f710c1f308b437841bd698e1f290087b686902abab7e12479ec4682f6181135cff94593ba25a4c796a3b848f832fe0bfeb573b45d6c745a4be053db86cf7b9cfda72a0f6b08df1c4c7814c5c0bd42cc3281fba956bca1d042183a25897a5425439850c9c634ef700a111581ccc0859f2b9b3f75f15b081bb098cf7bbba17be192e505eba47b31ec4351d4267b3c5f1d5b9d5760165466b1007ee0b61a6b29791819ce9c29cabbc88b8c9e588ed26f98c08029fb83f6009e413e66ec25161d738cfffdea07bf0a257d194c97903d39b435a55a3cfbe3fbd0be6009516f810ce29f6189295206d566b9b89e649dcf3696e91db6518fea3 (by decide +kernel))
          (checked 177734 391 0x16b17009e6144419792de9b275fdf3686abb7dd00157448424c88ebc7495dd044cae7473b8f1378e1b5902cb24945738c0061fd97bd867fae1cb70600531bedc48f2e8d4eff79f9b504657c723e5c728d5e736f95a2ded233ce3f67bb4f730f0f39dc9968cc37395f853f1eb8d000e59845045a2afad1aea7446cc4ca48a9db8affbdec9695a264245c4da79d6f71ba3f562441dd6c335f5ac03b2ab1144edac9783e598f09f4feaa7433107a41c4b5e31e7846d74bb6db8ee00511c5975d9362866602833b8087694324286166c2c1af0fdfeb4c0fbf34e7316c128bc1cb5fd6ed2c955b858605de780def7b088b15781144dc96b1bd72a156963db29c1d3a47f3bd09f00213fe7de63e25b5aa20e382d4d65df91656c033d94a914ac9ac0f2fc31ab3ca4106e98a6a7f171568435a8759b547c08e14bd30d9e6d8a610a13d1c4368f5e7ddcbc0c3853cbc0aff3102a0577f4622a89107e43a0447989884f7095d09840ceb10e7efb903d7a0650c8cc1b9eafe37d01f32d539c8aee4f0282c5e2f3e7e5e4a90f21b3d7e3781dbf2253625 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 178125 390 0xbc76838debcf24b8e0a0e9d997105349094113c67e476ac53989ba2bdf2143a65e7e670412d9677740e24e550826c40be3fadba841190507289fa30a1ba05b12a405f5a8608375f3f8fe195450dd09edcbbd73bf49cc8983ea174187ebb39ad082469666322ed72b826ee3622c6fcdd628274901e8ef7cc24acfa7cd94ca79b5f3da49830fe9be072d8f3c201956a252616028ecdd1f653a25df5d4184c9b51dff6ba688b9a916de0cfe671d0118db474b27d38437b68b9d5f20361663cd4684eeb942e047cc1607514b0b54df67962f35051cf048b2ac5dc61279a293cc407c4389c294eafe147a4aa42ac7fc07c843770dbb4b8982774b99ec8f7e91bb0095021e30f34826c198bdb97cd49a91f625c5b70f71f3b86ba8a0d69d4b2107f92513592dfb3d6150bd3054c827739dabace84a2f8d0365c72105d8da36dea89b62cdcd8bfe4e2bae9b0c8b2d516df586153f9845bb8b6cd5f6ff52899b25968c5f36480fec3f0e12c67d5ef4ac087de10658c8e7f074a8519aaa02d5429325445ae5533da6d555b7374bfbe16ed8f10 (by decide +kernel))
          (checked 178515 391 0x5f77ce910710b4afafd9391dd34e60fa39cebdca39e692cb8c5093656512692fdf74f87294273483e3df09fe7b2c4e4311a23bc0723baca222c8102efc70999e5f8586729d016b3d7434d0b08ba65e9e62a414632f02c95e3614950bf34503cb41a29bc87861a84ae243eb9881f71a094c2bbf748801f245bfa5d5e34b12d8cc2ec6e664fa924e559fe613cad59b1d5d978456620464fdfdc5b7ac9c691cbcee1f6428df5c6f9f5fddfe154d60d446a375da3dfb7267807c1c747e4964e3d3358974bba3102d46e77ce3cbbd2e5155274b680da00d5375167643fa75e66320709ce815d1468553d2036c3e80f37c8c2ca55d41b8959fad6d1cd0ba3e9f32fb47c05384da070a30f4d274ef30d0de1f17a9a7b574c2b5e7a06761b7d7c8da0e9225e952d045dd0d7f788986430101821543493a68fd997ce4bfce49ed9bc6135f3551dcd4f361a3cd750d147691cdb421493dd90fbb7893406ed108946a5f50364e3df3871e6c516651fb975a9b4e27447cd3c416c0eb31af92f260892ef0f298ee8398dd02a93abbf5f7d754d5d480b1c6833de29fa2 (by decide +kernel)))
         (merge
          (checked 178906 390 0x22a0d3c6ce86ed79dcfae6251b2a3fa45950ae844c939e4a46b564814e7f43ddd37be1e90c10d1f8820e78181f40c7db62d5724b28c464c7dae5f543914052e8d61f093cec39e9027885c178db45c0b5f8487b26925bd200155856f4d0c5ec9922117e161df614dd263d6ed5f57e65f44eb40a6721d6cae98b246ce3136c01a2e787a8f3b6c4bbb0a14d84d68a86d00ba598249a537a1c925bc99d048dcdb59141a617bb7862a6fcae4c19aea2ce519ba2005aae751f4aa521dfe92616c4a64867ea99039547d4eb01427acc4aee5648947211f1486b52c991e1d0b3759afecc76c9184f6e91e82bc5e4e96d5be7526690adb5bd854db5bcc2931a87c351f44e87e8e1923e36ac569da4dcd6e316d78b2d3a70409f0c00be46b8730be7523246b1af69f5654bfc32a5962e103ec22a2a529d57f9ec9cced41a57f47337ecd9680a18053238b1bd970e65f55dd45d82a6f902df862a97581c692aacc722c438c43002c051acce9217ca1e0169773604812122399cc7fdb6c11c31e9776397d640540f5f2 (by decide +kernel))
          (checked 179296 391 0x3150c10d2f4131556798da74b500a527626a040dfada65516b160baed6498c4572a9b0515fcf09e9d41c74376f54fe88130142b695e6e397f02542e67ee50010cebc0fce5faf6593c86b4a101a8bbc5d6b8896a70a797b0d46519269856765aeb837686213c7fe9315a60c1a0c84c5b30d1063c20d2be5388bb15de3a03959563f9b23a4c0d86f41acf3a83966249f14b135a704131100593c75bb302fcfeadb858200af3b55f7e247213d345b1a2364dfa5cee60277ca763d5e3d25ef6e563221098fd649f796849e926edd7aa3ba7bcde3618b0c325e6f50e64e66aee29ca9f90d839324999f4d735b8b01789af5a1ba81b6b6df8bca5c9f961716296288317d2a3c732629f3a552171662fbc938df24a8b8071a922463e9b13cca0217e4b84ba4be31327f1395103fba79c5d9566ed0e4c311f2f5b7f2338321796a653e07d165236520cce1c4ca37e1ff088cd35e5591e64e6cc45108b19e024fdd9b20ad787ed88c475123b2919d3580b9394f25124c08589dc2943e502523f2b67039f5af18e71049fe018667ae16d7f0f829962432028443402a3915f87302906515667bc2ec96963 (by decide +kernel))))
        (merge
         (merge
          (checked 179687 390 0x909aa3785bfcfa683b179d8557b2658d4768b22d3de0cdc14afabfe0d511efea92543d1648ec3cd84ae14aebaeab4a5f7116ea967ab7ed81c28698db60d2d6e717d5fcf0b6954c36cfa6bbdc360902f5702fe968883b3293468c70d5a41b81db8303333e20ac538da81843644fcd6e25ed9ca8f56db75317cb3abd13639f233641227e0395d6dff645b6a686d4ee2a6f13799625fad854f8d9dc2b3d8a08be3d698778c7ec623bc7debb1ff29cf0c29e5a867cd7b1ab447b740cbf3492abbd15f8c9238109e18a2771c6195da7eb3471b650d9bf028eecff34fcbb83fee2b8e04b478e12c4a0cb83a58a54fcb3153f7ca0601bab53c3ff755e2e40983bb30343dd7fa430585a005b2b5328a038e79ba260f9827458ede19a757ce3938a98fe9e31746770f6ff1b1654290487ceda95975692c816ea84460de7f67235a9f019e24671415a6deec339aaf87cb31af6dc92b6e14c85724b7be5518bc7bc2b73557307f1f50896179a6eeae5e211e944da593331ce4c95aef169ebefeb50d33444610364668be62b50e500a69e950c7545b45a782e3e56ad7b6 (by decide +kernel))
          (checked 180077 391 0x2e387d22cc2f95b8017aed49175bb8e43a53c4056cd5b9bbdcd80598c91ac81b6d3e6aca999491bfa016ec804d16507c2522264c5c1457bac1824de924ece4f4f9b657ee35e22068c931f3303c116894a060e5dd7f5838c4fcdffe71ba7b92cf1b8584d6a70f139488f136d7f58fa23349e5ea8833b72c8f7b28eeea1770175b3f2da3e940c57eb8056d396136c3cc938609849567cca5ebee38c720c28b4c5b7f2dea3a591f61b21e6f0583bcede78637285024a258cfaf430a0ce3b581230aa89c5356f6828e53e4384a60cb8f4f056c84fb167f25c0e66d20e3a95bb081e38e6db8be28cbf553b2f646634b7f4cc812c66b77931a3124dfa4edd737aa575e12e39f38f8675261d78ae37a019ec74599076bf90a34d0b05549f4e5676b6dc51246c830854083f17305019248b71811984badb99e6df77951dc1b708c21596c6678e3f7e89e8d6cde7e3ae5c5facd8c3f21c1454bfdbd38762973402cf673ee39a1d734548a1b63bcd5e431796a0227713850b1079efcb57bba81a2d10bda00cf59e073749c4e3936e3d7aa82f2351eed2408daf5c41a470 (by decide +kernel)))
         (merge
          (checked 180468 391 0x1198492c5d522f0fb9093cc62b0e1b2c17c06f92bdcd2f7cf619c88399f9970a26621a888b036bb3f843a084ec437f147f6640d23a5962fe15b88c39a36fdc912d1122500ca6a255d4cb05abd786c1f8f5ba1a1a258e2fc696f7dccb89c2b63a5b0c8ecee26dfd8fa8aa06f50dc9aa4dc0b7c6bb09114f33c53e0ef214344665b9821d18d67409108c0ec9a1fae5371e540c70b3aa1ce7a5d9eaa6ed92ed188fe04fc9458f64dccc87a3d974c85f0a58757ff760dfa19efd20da4a67ac4d1bb097dbc03ff52abf30d540fb0a1fa955034774d2d8a0ee7195d4a7f80db56895e567d5e91bc6443502d26da4d304174c1c2738ff53b8fb4672d32b28e1426b428b1c5fbb2d10bc3587846c60a3904fef691c5c17ac5fd328d45b7ffc33c2461a24a7a10a4bde39f531b688be3990d1e40cc0048d6f511db542a6367d7a89175277f89e3bbcce558d63e41bee206c53414a2797c4ef53f48cf240dff8549b0e3b54a3e16eea8284b1d3af55a3b63a4ebc8cd6598d737b616fe953cb6d8282f82931b8952c521c830c900a412 (by decide +kernel))
          (checked 180859 391 0x6850846bd19ddf66a8011b52f7399d15b37ddbec327a307aa9372b10f0942921f4c71952bf5aea602cbfd930a390bddba4049a45dacc96f028b1bae0787ced8df3b83bae5b5d5128592c12453eaf46911d707996f7c0a70dfb21f42305a3264872a6a2634db9921bf176f47c64e09450d2d6ccce6a449b6daef8e5a70e0244447a4a0134fd973e833de3dfca65718230db1e7125a38c92f7bc8462b57292e80521140b988e44f041e85807620fb15fad914a72ade19023f242c66f4326c01f201c3279c05df48ac36f6f9d7f6bf9adba43266c35f3798177b05bd40f4dacfb2f1e3ec9eceba503ecab70f6b8700fb0f9eeac63ae338ef91c4bfeccbec595a34dc35417a6f1212e8250a73b65011a1784168276441eb603872bcf19cbacbf2c4fa4e7fd89782e4416233760a275691a71451236cd9ac7b5d16e2972b11fadbb967374d268ffc97866ae153f7064f94e34e1bdf37b22170dcec68202a0d9d424d628fb3b80a3bb270e31e953f68008c8620d93e9ccaa545a6888b38601bf4ff49329c466470843df5dbe76c8a3d28bf166e2f34bf984ee6e5424def3a184393f0 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 181250 390 0x6064f02af43fc73a0fcb8418013985d789ed786e5c3e96a34d94089e1894f9b6f7817ab97e3bc7a8bff07004552aebab72f12debdfa1930700eb5a4785e1a3cb76420fab6f51345a27fad97e3b03b0e90a84d4124ed1f2677c3de3d9c459ac551e953780e92b4b24eda9b24f9a41446a764a468b62b50846ac29ac6778ae0a852a62a6e9c1c56abc7c7996f50880ff7e465a6ccfe7709e496fa1f59cfd0511b017732cba1c12358254dff4197f1d6116b6d0c74fcade1a3c6544cdaea76daf542c2dcb7a00875d74bcaaa8d7cf43ad5cd83ea6aa1c78e8d82bb24634e2555dcb3cd8a42e6a352cada32dd54ab3a8108ec2ad4b05951d7aade86f76d6d4a9afcefbafbb36ac15989bc57439df17546afd38fc84311d67e6b78b9ecb8a01f6bf5d2c5ab93d6599852021fb3b258fe1272173c424efccc7383cc9324f7118a9fa8d3a6db3a3bff32634d52a30bbd44b39d5eb1ce13381019f5fe1b978f9572c1425044de293a50bd9b4249aab04ab45f77707a9e80b300d0b451386e76c94ffaefbbb96cae15555b2fbc87cfab3f860c9c8c3964824c5650f6a8d238021b1bd3ac8e7c581567f41943bf0 (by decide +kernel))
          (checked 181640 391 0x13da770c7450aa91e15e2dd84bd4cee1629d7f4dcf8dfee288aa62c075217211d39b66d774769e1fc885a636bef08b17e86f6c4533a72f4a6437569e4f15b20d65f3df50c2beecfb4e4f33532b4948a6c5cfb2e126f0005d4e21102807392f47777a1e9545af8645fa73b507b6d5afafec7af4b2d31786fd392f208fafd950f5632003c2db68cda34b2b0fec531e410b035f78fa8e92a8f8f9768150871ada44763f208bc068ae45bcce0c3ad334cd99cd3cce06ebf4063fcf674bf5508728c833009a1d65ce7697c99f670edc3c4c9b9bea46c05b7a55d78030618f975c2434b4fa7dddcd24b90aa84c14c7ddf06fe910aab8e0120b401a01e06e6216b82bce90b5c46ec3e17be0d9e910652683ce9efb56282a7b74b1acfeab32445777257fbc45d6fadf2ccdc098872e7fb001b4e764df668667ab730560a3cb7f5ceaa8d9aaf977b03d60b758569c422d26c46033b9014e0f83d699e7335942405dc503d58bb4429503912526557cb04d06aed942b540074e66bdd19a092ba5e80f9316a1c4e724a8055d0 (by decide +kernel)))
         (merge
          (checked 182031 390 0x7034428277dbaa4a428ed54673e42ae037b0e941269df82bb435969885755a33c436c48fd561b9451af312a2642d5a381a7131130b8a14c57372e85d9f03b4bae208d3d734116d1193ed710b49e31fc77dc7b96c0ae0a1fe2c6ccb3c62848a060b8168032533e444d1697ce374f32074d05359fb042f609c3555e3989236a62f245c88bc7ac881249ab8c56fa74f0c41c2fcc8242444df3459e7a2ce8326f8075bcf56204958923d6f70a955d7da5b3dc15199933a77f2257349b3704990dee31a6426a0f2d8793e82f28154781a47c3361b08e26cd5f232619529314adaead8696d3b2d6fd3b4a2be471dff50dfe7a2a6d2eba6630cea371e8b721f16b1067d81da9e83c392a09f1ea52dcafd322543e1fb82f7ee536b64391278c90424b48705acc7c5f30aa98c234f802ab0a70d5a9c6a6428444229fea34207c798bebb2eb3c1f9a1a6eb23a3d77a8738e7525535a01df84ffcb817ff0af30066f496352e369ec30571575d1d92aecc1e44253476e9a8024575bd0c386983e6c44fdeb716d5050442ccbb52 (by decide +kernel))
          (checked 182421 391 0x588ae92e249919584ae47ecb616db5c75f80e1dba4e730931763629ca5d135558ee1a39aaf0ef2587044d0498fce19a7573bbb9c97c02121502a187c009f6ea3fac8a6ff9da5e39412a53b3546d3597188a9800f6a3e5a1616c722e2e53bdc15087e07b8185dc4a8f7bfc269e3b755367e5dce71ae6e14f91bdc75a5159f1116485ad10b28dbf29c08296b042b4157c61d7308d4fbf13e4f26ddc9e305391cade96628bcf6a285cca57ee84b32cff51aa90313f966e3ebe53fcd6a2a6e72cbdcc748d46748fd4943fdbecc1075bd0123513ba1c77f48b8c6c037bd0933487730549b3b361423471df2f93cfe5236df921f19b551e284893f217b00ecdfe29194ff391ec94f3ed85cc6bfff877ab72949114eef0d8e8fe5325a2105ee355238cbe08da7d6a07335864a0c14b211a4667836eff0f29d1fc46f3e57739796c3d3c6688d32b4b6b4b4498e5b6482e7470908e88625c15c0c9559feb5bec2ebb6deb90595dfa3cc5e10e52d24d2c20258ac4fa7e6f9396148b605897206dbe30aaa6cb29b9e5eba668841bce0812070 (by decide +kernel))))
        (merge
         (merge
          (checked 182812 390 0x5321c2158c9ed0942d321926cf8d9c1860ae61c2958227e7a8537e2d997751033b06286ca227496e674a22fcb77f897d20335483963dd87497976b3da8761d32cbd2b1d10adde847a1f297d38ff6ee25b22b017f1516635f42c88b75fad271e93b6a3d93132a9613b845a994ca23e9e90b78724c2a53d2783834718c9acc54652616d5779d9f0faff7fa537e55202254eef40cf4af5c6d147ad93438e2e8d051d912bf0857fd50f5711908c1439c58415671a088c626800d8bd9f31a4bcfabf9ff69df8b0e8c6f19264c1fb1dc01cdcc9cea15991ecd300132bab956e99df0c04999f27c750ec771b61bb08bedeed808b9caf13105b1e42f1c4164a22102c84515fda4a4705607700a8d3d6703b8d4c33049f044260070dd6e7c602ae984a179deb8cbf183442a4f80e6f7e46af23ada18b900ebb0ee99bae3e15c28854c28a1e1dfc46f60963dae1939cb5b81d7c48ca8e073c35ea9f379dc54ed89410722f15e0c941fdb23b0bc578a0155cc1ab30876b0e15e0eded422b48d8438ae7f486cfa759197705ffa6e1893380ccd7aced2a8ac73cc440b829e9567e555b07b75b438f52 (by decide +kernel))
          (checked 183202 391 0x1167773a89998d2ddab65be18731b00d5013366d247250e54def08897cec06e40f95e82aac1262bc71f70ee0a5fd2a09487dbbbbe6b70c6d52823378e7f3a7e2f29b8fd2f3ea265f964dc09e140a69120fcb81daac1e51a66d717b473094ae612fd79c996be20f423cc4de6cad1b9d7cac8bc57eb12c5f2375f7a83f96a428ae4236a9c91f9c1a1ac4442df5466848d0c66e606ad194305f5d5f20b90f039c7db279c7da662f4f5f5c979a0640b3fc2c439081b52c383607614c8b2b56248e2348c400c5e5484e681c639dcfb7a6380d80880ebcdf225cab570c4fc1585450ea845b751d62e5a27b544564363368ebfeaa366a663a609a036be6c22abc986f12767a09e41c8761e56f7d816e4056f13f9a20974fc2857b9a79f4af0b77a93d1ba2a4cb41ac7855740d4821ce9cde2a79298ccf2ba04ff42c1552fcf45cd209a9ae84d6a45aeebaa274af7a2f939c172cc759f16dde3231b0a51e588ca186bb037c26e4d6a4ffb1297c79dd09655211fd9424a86a0f66d40ffe12fa2119752e46ad8762621b0 (by decide +kernel)))
         (merge
          (checked 183593 391 0x2eb78c90eb908fe0d26d277fb58f9d715af97cafe9d7e9c95501f4e13d5750fd9474ca4e86c8690c0d5962836254e76e01185b01d9e5bd6bdc6a705c8ddf958b89cdb83531fd026823dba749a3b8ebd602bcf8e3a4f68d1e8559a86556ec7ca816c2e381a175161ce602b03351d71202083b6fdb9d76ca190acd901a668de785d6c160e72a6619c8f9d1e905b6f6e78a46cd7d2b04bdf69345350b9cbfa7b43acdd033c436dc8506ecb8f28f903e0978bdccec2583aec2ae8a50dbb6fa4738f9971b3704a278504c0e888b7261e2d8837efc6e5fa591e61025f805dcbae5d01f25ba201a5ed9c89a0aab23cd39cfb2d900b66d57ce4c0cf561d331f7eb08c3445e01dc8956cf8aa4c5952f15002dd728fc09ae7775b10aeaff01341fadc7230f59b4de262efab30a78242dfcbd4021afee255bdb403217860b5d2e4d07b4a6b5d338d20b8a02f81c5a1aebf10cf85d6c321b890ec62b0e7207bae03292159dec7c4979220171daf2dd9845cfcb15d353ea9d4c9076894a66bb81cf146ef47eaa50ee346fad02d3ae556432049e2a66090a33dafce2433e2cb828f7cb7b690d456257b09cfbd7caa00f7df0908c819553c390 (by decide +kernel))
          (checked 183984 391 0x5e627ffb44106327c0889de53325e04fe88a7b1fcca7b9272a019af8eabc4c1c631aa48939483bbcd1542578fe64174d6879c2dff2d3a6fd058b5614e4a9c00fcbe53c7a810e33133e83af6489f9427edd0d3dbeae7b5eb3ba692d290c7f185307303a36e0dda19015cbc4dd7a37d3c0ae29bb9b69e39cb3dc9423ffb5d2072de42f78d4806a4897d19cb38f71b436e0466bf160f88c2236e13d1a03ea68e0e33097110f0ac7ae0a1390d9fadc3dedb3e379de1cc76e19041668c9926dfb91acd6edbe71f619b14280e03a661741fefb9133cbec10e9b81a6aa01f3d0f969c4c06d49480aa8d7abdc34a7b1670dc3ec2e1e03bc78801ccaa445e2365c64d3d3eace85f63e3c9bf84201a522a25b8978e67e638b3e181a7051b8781a56aebcdbae344c24c65a7ab3973c7f991ec110fbceb6cf2c9b2e3baea37af3ddbcfc1f216b495fe87da67d1cda2d0839ab37a547be843d13a0921b7f544122ea7b4d740128eebff332c4d7f8c45a0da4d4fa08ddc8f70b2e3c010da991d0826d1aaf61d4db095d91f0cb13af60a420d6067c3a982263f625520 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 184375 390 0x2215fe57d35a87cc51d3df3be930fca267e53fb16b93d6d87c864b5179e6952f4f40de47a5a2862bf71e7c82d181a2ce60c3dcb7e190189683cf63ab5d2e5853eefe09312d759932d583b32bb8e8549d8c634525e92485c3055285f1049232a00a3035bad372243df3a0d47f9c659e0ffe5013091990ce25845aecb6de1f0db86b8a57422ffb463a372048f833e01f6843eecb92dbe4e5a8d68ac8a30593ee54650ff7eac325aeaa347c011e5f9d132155ad4d468bae595b483dd0d5f43c69c19ec0b2cd3ca7fd459182d19b8962245178c513125d99fbb917b558a8951a91373417a3a3194c90d4c6853fe6e9bb7557dd9345b3107389c2ded025d681c1965bb8440384d1d1f38db92a74cbcc42a6e96d511b82bf3197c5a5222159f5034791597b80fb2255006730f6abab236456e93927865689e3d57b4fdaf9516ccf45dba60e5f924fe6df6413106a819c83037e84157fa650c08356f094952f5e71fccb14fa29e615bb568666b320374fa78c8c4aad17329eaf4276ae03abc613db4e25aa1c680dc32738df03ce4464012 (by decide +kernel))
          (checked 184765 391 0x5dd75c5303226b9f93f3e94cb3269f1f4fbb5edc8a1cef35cb5be649fd516e010529a83e28eb8b126554834af8d7fdaea40cca39bb0a4e2da4965771640ddf56e79e284768147497df377862865b5fb50e8d8bb49af9738a74979ac6cb86131c9e51d3aea148ca662fc0c82e945d329e174f9a8c0da3004ce35a99c188901a9c27d455bf144d494e9ba403841dd85d0a4d5bd2a8c323b3cb0aa752848d392852139d261080765ad3ed6e84223b60df3b5bf69bb509a456e17358b42467ffd6166fd9e2daadf258d761da833a210d861ad3d7a32ce135115ac6374bd4768b45672c0cbe6842a89a147bf1cb970cd96ba898ff5ea1e8c57ddf3a148f527e8dad30022e67ffa618aa7df451b51d11f8bd55e3b40d32cc33b068d05593f03aa94c38fa85e4c5cc07bf27d7f48d8f13cd1d12afa6dac56fc75893a3614436b8960c827aeaa48e64cde85ce8a75356c88e3e50ac782c7dcacb94dba2230872550fb99f903c1db47580fc61a2485cd97cc9a808c8602e51703ab1934d93b1f38202e472f55d35cf5161de12dc2e364baf3d56f61c0f6e3a0572b3f280de96d5c5c67 (by decide +kernel)))
         (merge
          (checked 185156 390 0x31034a13f346e762c840ef7fd4940641cfb1b04d07bf019556dfb7c7b52e1958943cfd88c34fcdd03311b7dcc3bcd5ad6238ff34f9f91c6176aa154c51546a0aada7d04383be255d6c3acbf03aa99b930b0a430b80d982802d19771a7a7381d19380d7eaf79c02ededaa59c209187a40714b89b095688f0eb10af1b2f76f2e8bb5dbc9a3674ecf5d19e0c7346fddb61cb8ca3cbc081dfcd3e1f18a6e785041447b4d8a6e6cc12e2fd13690443a3a5bc661084277377ae06e6a08839fdd83ebd4154199c4a40b1c9351af93ec814e308f33237e425af596198f4ef79ff77e3a37c11543366b22f60a5926f21a8f9ede255030814363e442264e86011be2f8f087d7c48a06148d5e198aa32893186bb6588ebd5bbb377eb19436c170d8288f9b5acc1d5e8f629d769ce820cc906873ff918140fd2a85958b1dacda51cd0ac674e3b4a0a30eb5f2cbc3794c00b804e0b80100dceb19f3feb0b7e0bce1b36305fd63ef886fcc55b67d1db8751fee41ea6ebfb0c8c3d9c4257973652d9579df7fff8188a07dbfd1bec6e6e900 (by decide +kernel))
          (checked 185546 391 0x15253800e17adb18afcdd4c4e4fcd3e601b3ce82b347f9ec93673fbd9e39fcd182340c5136b86c27ae68e7a8d2713e7409311a7e82c5c6ed047567174d956d16e68c4a0da5c7d81bbd21df0c8011b8bdbe8e578e6a14e7fd00259dcf3cf8e306cf61138b8c7b83c8b460043fec67017138c49d0c8578dbc871055ba52457ff3872db2d5d343b79a797a28a0f56232e92fb2875fd9bcc66bb11dc65575406458b906669a9ffb20d5003343b8cdf0feeb9764a1e31545c1779bda38e4b1c373df54be1b5812b317d56aed4de6da81b84aaf2d01ea5a25f4794628c2eeb980e18a2fe983c3bf765c03936e7b9ed3e5ee3d3021c077622353f0aa45151ca470c7027648b01e511e811bb8a624a3fe6624a3a4359d2971e62f4fe12edb323390c4d2950bbe5c2ba00e94e3b9d2e7104fe24843c0eff22e8278314641e8c045c059e9e5e9608d52a620fa3864d9de805333dcf594a5fda0a29b2695c44d98f4f27dee735c1255f34b3454ef6ebcaade4b3a685a7a02a8bb46cee86589665892ea8a78ca8a2b857bd8c17f309d92724ebf207fccd6b5511dc30 (by decide +kernel))))
        (merge
         (merge
          (checked 185937 390 0x1211d3acdac0b8c7e310da32bba397f6746479f5f8f7f0ef2f0720559b7f8bad1e479da89a900abeb668ce87f5fcc56658171dcc939a9d45ea1234c3922a432a938054e9a9cfccbd5327444f09ec1b6a746b70487a0f42a0fa3aff063cfed4c460faff091b98411fb60a6ebf9360bd1440eeaec1d3b25446cadfa6f8f251a520c7bc836714988a890222d289a734aceb7a5c3864475ea54b2b1cdc1c5151831cc7e5849bd53d3002734c7df1452d7fd6c5f9813401f57320ce31ea9e3e598cc0f3711a4c7b72ae760c38eab26cfe2089d53da3157d8ebba20e2538a98205444cc9b501cd94d224b0c2127d34d6a496c3dbc11c08df4721c549b8ce241f94c8ffbf34897486b334b3cfee33e05e65052be2532b6582b83fe80cff2ef478a433e73f28a824e2c223fcb36684e3c954e291330f4bc7a2aa5865791ba2523f143fdfd8e7b12454bcc79cb42a4edfc865c2aa6a5dfe4fd3cce85a3a919fa9d44fe3ef25747830d3ccb2305190359bf7d6da23c4628ba7d7e3d9486f5606dc4338361b1b9bfc6e8799c9958d54ea74ff784485558e0f0 (by decide +kernel))
          (checked 186327 391 0x46e1465df2d44e990fb62298e6843efce4cde67a474640997f4e5c1d472aba7f1f887998122d051aa20d53a2aa2df42e2356ac76923cf5248e5353500906f10d6f5bb13d7dabe45765ee06387060b764dd97fed2e920d1973b41485450030a2e010a7b1dc5fc9aae7c2a1c19cb2ab5ccd69c239de4339459b0fb335b80a81645877c7e7b02af7c8f786a0179b16d96a7752968d4135f20fbbea243424d032e2a9aa7e6410d540ab7e7d4ce53f74e1f6516c900c9630b08fd8483c194ea6c0c2ab95832a4e646b082c28727919b4bbb2ac58e94396ff8fdcbbcaeef5df4055045298e2572bcfb417eb61568d9e4672929b55b3504853593e1c4070de4df928bc89effb3e34a6bccd6b8882cdef5f222ec1e6cffc75e3ba43078d32bc20d045d2fcee1a4f4a85f68f98cc3338baae9f9fa2526d31b1fd1287a0812e1b4dda78a29202283e9d043470f3b733846e37a3f7906de67b7ca1a8413d02fe9a2da5aa86899e92a1e036671d85ada1ba45b60cdb014e93744f8c3ec53ccaf966fcdb0e4fee0f725fe4bc617ed5e52bbae2a6aa428248e433625f551867ca4badab2 (by decide +kernel)))
         (merge
          (checked 186718 391 0x13f77e515333fb593cd7d1ad828ba6a75ee702fb75f2b80d28a18c3bb2a9235499a2a092bc74300d98123d0d3ceba91fecf0a81ad56cc4c6fafcee0654b97c636934f6e34b1a08df28c7385176f7711376f55354dc9770c974e5ebb9793cb1ca79a2a2c82e6e2e80d2c86b8141843b5f41a577e2506ea2d2a5b34fe4c709d39bcdeaa8ecb2d3a2fa22e3d44a081b95f73cc1283eab50c5fbda66391e10be96675b7a0389f4f0d2faa2750a0b04bf935f88c8ae89458b5326362263413ee6b74724399013160403fd688bb1508a1d301afc844fa0055767e60058d8266f4cc4b4c220df4f8a34731552ae737dbad5ebe06d0f120cd1081224c6377cabed6091094c3eacd3a3de1627f60087c7282d28708ae186f2a825719751e929bc939fab96fcd75a0b701e1d9186ce86b5be9e8be207ffcb13177b405812f66a39e596deea47f7367c1de6eec53373a414bc2fdeb76e1e29629cd84eb7761e414fc5b712d6e701901c5fbd84d874c8eea34f11bc654f02fbbb9d55dcdc367648c24764c28dcdb85a90b752b6173d574d3b3cfa96c847a977e3b2a3ca624e5 (by decide +kernel))
          (checked 187109 391 0x5ad9d82dd3c00c0689b6c5260aa9d187b05494942b2d5e74c486eae0ca993dd7f011ccfa300cb61a423d4f295a8671991c922217b5c9db5759f74c32497d3abcfa22e6874227d689fed498b0f7be8fc9be7fcdaf4b6a4ef02dda3424c31051c9933b863aa177484979e6c898f513b109d53abcb6a101cc5f8016e6dc480e26ed52bb6cb2d0364f72d4c0295308dc91624b534cb94d2212c121258011e326872b02ae36fce2069d6d6085f6589be63c0351b50c74cfb55deaca44660628dcc0dd563445bce9ef5c958246b93e9a4d8edd52a2be13b0a38e1013535ca0e7d65e10287f7a9f1d2f38194c8de8496244d8821f8cc8696ed21d9a7b3d0abd67130108f35fb60ab696a27539613b69b638b98e1a0e84c56a3ed7aed51caac88dc191a9e5bd37fa59fedbd0f52904ac79a743ff62ae932bbd0b8ea6e9bc6c3f80907f9b633736875198c0f25b6942d3cfe3a02d50311d3d60ae37f7d8be4d0e72a858101ad49ad7582db79081d76c342287ea64c92faaeb2951be23148cd641277e6da823 (by decide +kernel)))))))
     (merge
      (merge
       (merge
        (merge
         (merge
          (checked 187500 390 0x454099ab77c579e24f658df2048cad88b053ee2b0487b272bfded07743e84bb0f4e84d6f2c4574e238ff2963b6be955c5f37403e52d0045df1f872dc2486f4c7d499916122b62148ff24d7d182c2b3885107636848c3f2a3f37bbb1d5d944c037956e631f9d77cea647f13f4472cf608bf6c9e94681f6148384b9d7c19f7f700686f9a4b833ef85960a6ba86ebffba99e672f3fb29e7312d8c98d90cc3877863ca4c22f3f45b274aea731553b8b7d38394ce7880269eb70755834bdda20c65db9ee3a6203964e46cf77c846a11bf20cad0d05e5a792b9737e903a6ac24f36233626b09c6b6cd5c820e9a6a1e839d6ddf745438b1a9ca0a99d0710c2bc09a7cd178b18069f43bea8fbccc8b306249ce989e5919cce147e501081ebaf1c77ce90609a60266b44814de604481f4a96db2c16643fc30745a0e4be7b916f011d96accada281485b8d844c81dfe8a25eb209ad3c30617310d12d8daf40a69f51599ec0121b105d062ac56174669128883c0ec4ff677ed435fe608de5dc1942b6aa0ab8c9f659b399dd22590f11af6bd8ac475e25 (by decide +kernel))
          (checked 187890 391 0x32f11da16427a80db226d7c9a9a31c427de8e4a090e75c6a71fc093627ca0a29662491534f76e6377dcb4a58f6a144b4f0065b5ceb5a7609d139a56034fc80d48efe66965f0d1f27c70f67f316a0825a153fe74dc1c975d820fb808d79e16b58c1da8b35b0f18253f367d46375af734d921b08a2c5c3fff4621d70e78ec3c5545af012f3793ce6ad4e08f5f5bfba245e9b4bfeb59d69ed7735a74ebbeb06b7ab51f53e3e32ad3f230b51776d3e308ffeee264480f1bfd50d0e7703993cead9cd6c0679d72ab4768a239ea1ed5ff38f71606e28da5c8f5766655a997537447e107484edf8b949946b68501679aa0b15afa5ef08a7d748fd4d8404c4afbf28bc0fa3748a4fe31ded9a9ca6f144fecf8030f7c70ea1de15a7413c5e5b66e092048912674346959db83c3600f385f1ba0995fcc2b68a25bb801d2f80e20ca52a67fd94c984a42cf07cfb2e7522b63583e333b84166f57f85aaec94b38c1c00461de147b36bb389ca5b5b5dcac92efef3124fab699f983d04bea9840c2459c0c5f743e4cbce179cb6f8eb46e833a374b27d36391838e74a41b7e1 (by decide +kernel)))
         (merge
          (checked 188281 390 0x5d3e2a0eb6f07028801708fe93830d3bfc090e218c4cffe6055c3915a2e256a3888b9a205ee6779800520110e2861b75211fbbc1ea6cf320a85735ea4d3b63f0061556500429a89f6f0de1542a4ed10beac61c8772878528f777fc07d8921ef84297b36342189624af8833f4c4533b91bb12487a48686152909ea833ae161e9f2b0b3dafce667b77641cfc36499f08f3f7331a8cd72213c4f19c34154dcfc31a6005858f3ba9da059a83b860a72e262008aeb630aabd8d2e5aa29bf9d520b3f4a1aec5f9d656e172d7297f90faa917242c4b3753a435dfffde4de9f6904aee61fc197f0a671c1e8a45dfbab8f1f7e4c57f7ace5f2d4066340e1219ce8eca073da0ef4fb1b384f5bd318e48bca0ad1b127d25841999917f0878ed4a20a4114e9fddfb06f531b2073f805f164f6668e6885f9bcb2b5db57ab540fd6be0fbc4bf9494276961614fce77f2ed089ec90524fcf778994fd73954bf33717b0c138f4563a076c33c7c1d5f1cc2c87e6b29bc31bbc5fb0cf31a87c92ebce20b450cd34478b301a3aa476cc72c4a94007376628c48f946d2 (by decide +kernel))
          (checked 188671 391 0xbc68c6fa7b40cbe00a2b8e14778da97e2d5b42f6602b229c3cc9e9b92bfc43115575ca42cb8654be4ab64f88dc2a71c611460c6427e890362daf3a9faa7c3b3e27e543c198cdfba339ba347a3db7797eab2551270fb3bea0a3321533c380ec8103ca962605d2018904c3e60b0a49d4310d60ef9d6fa8ee59d618274f5442c273a8ed88b96c158f423fbae4c8e4cb2e12a874502781a7c86bd5aef6dcbd58b0d05def699c7b20fd2c0d1ff011b50887d4c4660b3fbe9655d95e97525a07728708076ef762bbb0c519d46fd3da07a4ccfaeda782163bdc11240bdc40dc8f1ca00023d2ff937f70e873c6fa20b735bbd33d469086770749f07f95d40458fbdbcb81b1c9aed96506cc87d46e34102bed0a42cacbffe5fd77515ffe9a2752d3a0661c81e8beeb3d8d5d3c789eb9468f30695dd3b3b7f3dd96f4339b816b8c57dc64e34c6e40080426780173c8a3d179c2659890e931aa12784073f7b44580c71116119ecf1b97888633b2eca5e4aebe72fee44687be2bac0dbcdcde049f226f9fb12da9289421160e47f495b54d35c79bcb4e053e0c7ed68e3 (by decide +kernel))))
        (merge
         (merge
          (checked 189062 390 0x12c682a4aa2cc7b0d2a2b1c0c63bbc9f9372ce56d14991bf13584e5190e199b51b9ec0affbb1939dabfa6d122c3b611d32367f075597cfa398d4576fa72eb740058b6142580d4fac6ef1a323287aff2b4ffa5de5c0aaa111b500f93d359420a922b39e8d08de5f3444670e606f7cc7275e0775b1fdd10eb78079b719d5001b7bc5215eb59619717c59efef74469e411129d7ba3857b14bc80798ea611bb6cc4e07ad1a7a5c2fe7cea380f9399462cc652b771ba0882b9be53f3309f2bc7ce944aa552d2e6911729aabfbc709f520dfdc4acc5710846ea6df23d5aa60d3071f490b54b366afee86dd206050d9b2379646292b95b53a48c22a87db2e86f80d1edf32dd3c07b2f6f0de733759a4d44a41af1f24046bab3d7ea8493e00085986af5effcfbd2ab447fde45cf8021af0b482f74bde6768b6c99f3a91fd9202f54cab60b22726a71db2fc80ebab28c7399f8e41d07c504b268739ca41120306eeaf5e2162264d9f8786f8c81e5fd0eb1930a04c157fe72c70ac3cdd3a9922f6591227ddba237104cb1a9123f6347f496d296b62ecea23aa171247e702832a72dbaba3 (by decide +kernel))
          (checked 189452 391 0x369d0309e3dfd4f14d53f2c2a635cda95a384f008a5a5f22ea0cb846cc9ee6af516659e98609cebb2a51d1bc52f2bb4323e455bcbef51701942e1b6390541cf9c2e5747c6d90ca432bdd4af9f576fe95584851c1f62313730d4dc96254fd1daa7628c1f3f6a17ffe45f4e6adc301dde6dc770e3a3c7e157d70b9ada84d858ff6070fa0d40daa6047efb174db0388551c20fbaad7b8effa036746f6b2a17d3335a16f409845d948cd24956703f2fe038662a1c5a81e8752acc47da7ffb12a2a5c048ed3e95c3bf6371be22704575f5514540a5db3bc0a42a5dde498f775f2e0cd095867e1961af4f7127c650b0d56e87c33e210e21c68c12f9f91e0226a828fbaca6c51fe6dcfbef9461bf3f075a153cd7c6f72d9fc9e76cd3a65208c86d7ab2954952decab3b48da3c104c60006410be8c97efc921303d03eb2687e07223ca27f2cc98a08e332bead1e101391972534689a442149de42416123d6e3f85c9ecede8e11ace0175ebc277e62a4e72c4144855252f45b6e6b00046701d128010b63ed6d2be41d8c5397c0098dd31944ad6139590572fc3d315a35cf16ca0c55acca0c3b375e1ec970 (by decide +kernel)))
         (merge
          (checked 189843 391 0x36a76d11b651fced33ae6f22e4eaf55642b3de3743ec3f495f016c5919bb3b67092fda0d7a358d16d5323f5cb9b191c2c5c66cf7c2be40b7ebba24a507a4f470ee9c08d678986e5402730329008fe5ce09f3769a470529b723845dad355323d2d8104de251b8c3feb8014fb4838ba8d343155bbb2784b4025ea09b3a50906c477769f69d263a1e53c3a3711466983367edd08548ccb681249a3c989e75223ea51d8044e34b20698bf9e1c20594fc7110017199310b1e38543f9c92c1014965a80cd7cb3c68b0e68d041dd36ad58176ae88002ee7f59c2c557e4885a228b8fb29ca885b5d9e4b8841fc140547b6eb1fbd706b13ceb23ff8149cb51abc2c893b6daaa909f06b6ecc2f32f2b5c7d7e6a28cf9ba1556b9bd970e409559f3ccf21e11f23b5c832639c10c96b2bc6320a87cf3908129cdffb25a06fdd0bcb96daa06a3fd1529abe69d9792f4d61ac44f7309b5d617bb8dd22444b2adac6b08f28e33b55053bba46870afcefa7c97d471c28458245ae81c2847a25f0865f41aa64cf700e6497c206d22d81adbe6220702c2b2 (by decide +kernel))
          (checked 190234 391 0x466de46e83f52a745dfddd25a3672618eb36471e9a5b0d37fadd1225e126f69801ff445aad36416fc7354bced820fa2d365883409a6d8c09ad429fd2f2e31385bceb4ebaed8cfd20b2413aca02321051f054392213ec13a52322e1f3d8ccf8b582ef64509ba09307e1891f9677c57019e190df554c409d288ace4a7936292b79194a565c148e1013c9d1639b006862998f67891e1bf20257b31b5e53879f7d651a7cf2c357a34ffb5682897434bd7872da35355c233f279faa66e596b975c6266b2071b909fe3a037f5ccaf10c54465f2b6554aa20d72f6e49ab2a23726254f8ea8a9ed7a14b58b58dd147c15fc3d9306a7c7578545ad57c302b94484194588865ccd7bcba1e582efc47557fb785983d7ea5dadcdac67b5c4b6f5a40a18e353f361e5a69b39a615ed9bb8631bf5236e14b0e182250181c65dcb1d4e343aa83ef65d772b72f24557b915e17353a2a661f4f013542bc65a90b5daa0d33e47f8c8e48aabf6becaf082887fe911e2cc8dc3948c56f8abdab3a186e4d8bf86d7e2268a28225205be84dcdd85ad8616a8248e5d42296493429bd2ec8b7d4bd5219c902c1730f71b566761 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 190625 390 0xfc984441ee6843f827b63f36552991acfe9c3a63b8c89151e3cba2ec484b7e7409f32783f9c1649bf18485b6056a0ab407ca665752273cbbc08ce4f596ab29ce103c0479219eab3301ad0319aeb85c25d6b2fc759ccef07436f008d1b62fd4af3ab7535519aea3e309791e1c212bb49a73f5336536ab4eeddc3637ef4f739d7a399163b05199b43883903feef85607bed5fd7061bc6ba1e45c426a8afcac2391e3a698a25a052864421d5b896f093ff6a416704fc4969660aa6bd08dee1e3d90027dacba5b907497b062ce73f43600903971f9df45bb21c87cb7fdacd12898503ebf506a9889e51be2e8f39cc6baeabde741f2f99919dad82be61ae21b68cba09f1766ece24a7f608ce54b4e4f87ef8ee6a1b518d1fc65d339853e9892f9937c40291d52632ba8ae8911b435b2037502ab242e705bf5889cf303d394a75f92fa085093271ca6ba7814589c8427403eded045c1afed5702496ca99b731b3fe4906cd70835bc9695001f7d4fd9162b7e1103293b6c2f0cda480c37e2a24c25b48348382fb76de86ad87e463d3f1f140e9c430e04 (by decide +kernel))
          (checked 191015 391 0x14f163709d79c601b9b1d1f710ab4ed62da66c25d5036bba7111e35f9268f171ad1a785a5a868944e7be3e4d85201cda8f9f3c826b958c04e9b7685de9a2891fd7fe133e6b9246ade5fd28b1049e39b3e072cc56b308fac8a00ae07b965eea8086c010b31edaabfda02a3666a6fccd7b1ead0c48129d1533f700becd392597bd59f4711d483d5c71167d5bf1c9c886d2a2e08598777029da1b3b1c2a79f22e8e353aab63c25d679e0dd33584eed9b3205f8887d29b1a3befa617e8ada29f23d80c0e29cffda8eb375d9f3680c0282cfb884a26a1a823d1bba4a7e4a3d47f2397cd92e19b7ca6060216af83e09c9fbbdb62d9bf66691a39e0c25c19c7a801ac86d3eb7fa4dc4b002bfb80a8188dd69a5cf2ce9f58fd4c09b5ebfcb2de2e8136877ad39774bec20035a1140e0e9543967fecb800c4e0f6b91be07f3a96253c74d0e3b23f6816c4049ca913e155ddf22062028d4e3c8f0e27d6f2c27bdb3f96d17d88dbb707f0fc21b13425f22a5843534441339e5b80217c8607e3abd5e2 (by decide +kernel)))
         (merge
          (checked 191406 390 0x747145a9a83b270fd4968763f7ce12910b7c040f36031d521c494dee665246d5fd0ecd271ea33bb8d552ce7a4f6a376944c19142ef7f16172578198e7dd1f0a3ee88f88471484c824acd4dab680158dc1613e52e6d295753cbfc39c675b9a3b48940338b53d3e5a4eba86e8902c9aa90d2d540cc2e3c6840ff50150c98ed18ae33e5cb1651b92cfb07ea35489da853f5ad4b5972e36b0979d11eab4c39edd28e8802428396b7e11cc65283a49860f6f4f3388e55e4a5d26b5acd5c9e66b50164a9ac7dfb4eada74c8bc31c4b8d50811ebeb3e6562ec39451d64cfc8f8745b3c2d9b5d1f28f672f6839293935997dbc77135ec3fbf6ef423889c359692f8237c0d10544bb6d35303afd5f9c193eb760fb65fecc3fe551e93630c7baf3298b2ada81289ae3d6ff6288fb149a4ec79985bc3ebc41f9c5892fe3e5acbd4ea2087a2d00ce955f53099f461e355fee92fdbba7ace8493c3e3513815e744c0e1650e8db436635fb96b89f09d654dbd0c2c46c80ee8ccea1fcf3db0467 (by decide +kernel))
          (checked 191796 391 0x534ce6363d14de94842b77cecea985a7a09ba868237b52c0fd198a9eebc2d32a809815a7fcb45c93311ad4b29554f8da9597e3c95a4a066c04efdda1cdb14002d5446cac71679d1b111fb32eb204e965968ed3864fd623676fde3c57edddbc1fd760c27cdb384c34eea06ea589a65220580e25069c3bb1fc63f60d8a8a4c89d19d2428223acf3521553437cac43f0b91de7db63820c21c6bb656f655aa81aabd1b0e1748d1427bf782e148deb59989d6b0a04b93303f6c4a06ee62ded53734934c87f81b3b2eb91c38657cd670048f39b5428f5900dce1a3baacb77b7f1b06811ad99f3c0bfa6e8f7cc1d8d216b02f5b9fa625819db7433ccdc43c5cbafc33e514469e652fb6e44f1f0338089a00fb4ff1758cc53a8139515ef49949415927c198c452aa29f98aaf55775b223e026ec66a603ab80e2af7c255904d392571c44e669d34275b592e22aa09c8ba19086521a49135df3dfbcc73d5e7c4d424a1f11e46257822fae9cf59f28894982809fc261a45a68811ebc62f0e630f882816af9fe744f3f730a7764320657d1ae3c1bad5dd1296af64c705835e5aecec70 (by decide +kernel))))
        (merge
         (merge
          (checked 192187 390 0x2509ac9ba2ec8483530482fa266aca2099ed376aaf30921a28455b70e8c8074900794cf9149dae4685081db6e901060a577ef34443a2ca376b74ccbd48d0afe6a7d8b1939dee07c2bae2b4519a2e94f5a166fe4f930eb9a8cb9f58dd2ef7c285b8d2202e1b12291330930c064ed907ca10ce26512009443751ef26ce356fa4b96a3bad7a8004b406a6c21e76af40cce28963b13a426ad95ffd9a4e9c59f46892533ddad7f3c2053671ca3d65725213a2435b7f44f0638d42d003308b59e4bfd27fd3d33f1e431e1999f41b84fcbeffb758724f46215f033b61031447317645285369ece332aecf37fe745160d86c216da206e4103b71219d16f66ba7b6f7f3f5a6e602c40579f11d4a617929fd84bbf38616fe22458ac41c4fe8923660a1c59a7525ab92b0ef492ec774ba3ae33f2ef01b9a3cca00d5c0c8ab1438c6d3f315d570cabac8473328c2471cdeb1dcab8d668116f77ff1290ba22af69c80aca685a62534b796b326a3d303074f4cb5bee2bf7f3aede0e9278c836a51e0fd09790bc81c70da686d67d10b452c87e4d276f486cfda04b5c69c2ca59bdf0 (by decide +kernel))
          (checked 192577 391 0x7c804ec948b9c1db93df49f4125c6a03e43e67031073e93bf6df1141d21f35d2587a8b75637150437f58cb83177897977f9bbf367f412c6dfe582114303c68fc50e6c7e6cc53a3084062f797eee283818336e170713801641a7ebbcf7eba5b7d6d0a3682c82968d42bfc504734a967f0fa8db8fda697a1b214883c4845694e3b436d4030a727eb21f40c9a3fd3b8877d280295b1a1b75b10842a3dd07099376bb5f5d12d451fa8a91c0a59b0c05437f7bfe2d76292d55f2abd35943715e11df8b50e8bcdf6325d02421f4de34c48d112b69c02b0910c4cf1d099be30c489c76e4ed0ec282893c24e0d357b9805991fe079c2ebbb15d1c66aaecf3600e87f74a83ad89b3821e4827b9c4216698f441f6cdb0654ef03c2ec7513469ba251be69980036dddb36eae9b9d341a866cf689f393054747c1888211c6620cb112788a082749fcf0eff2b31b6e5ead3e8f3187fc2a6d4025353d8386583e86967d3f5ba9a47b0eb1e84b7ea3037405988c5e50b26464f2db526ef1e2308751438fcfa6176353504bc499fb0849378dce07a0a447d8e774a35c770 (by decide +kernel)))
         (merge
          (checked 192968 391 0x69e12913ab5f6d4b90eb6f7b085aa648d21fa53d5df1ab44009175d14e164daf040b670c054de754733daa553e8e4e0e98cc2467b5e641b170425bb803bb1158eabb3266ec2ef941f8262d769ee40229ea7b81d10dccb8f73af591a28e38f28903ddde782dc634a45dc8d2a8e63310f615b5b3c30e09a52e08c451f4317ffc23b8a21b13db31db757deb0b660cb1de9b98a145de2a863a3f5d9bfb9e633594d7aa99c5a5a2f7f7769d0b81d95e93c7b5803d920899a25a7c884abf0b6cfc2c7a96d243d3302088d1c481d2e9492421383221ec4bfc4ffb6e040fe837618c160ebb13d0669d147dd808e6c32a882664ad8e3c8894fecd8aa356b7fb91d52d92d6847ad5f21c6fb0079b52b3dd70f449132f33513e5bf108d7da83c05faa9e0e008a023f388af68dd499dd81afe06691be29e7bf3e6b42831b9d6e9993e6f8242b8361e940f6337e1bb16b630919be9579c72e635b399446c73fa559b35ff9574afadfad0912ee807f72671568b01b5ca1a35e432569884ddfbe83146d03c6194f98044d2d80526d245066b231c40194e57cb69e546c1e9ca25402362646b0 (by decide +kernel))
          (checked 193359 391 0x2c41da95a19377d782963b17aab18ec1fed188dff43e9b41231399df78926523e6211a56532e628ba3fabe0c8dd00be3ad67f5abb75499614fa6a0f0bfcba2cb829dde55663ccd1521692ee2d83aaa208cca74595f4892ab40737d145cacef6892b863a845e0dcca223fe64038aa03a34495d234d2b37d27913c40ba15adc193e9617290f5594d8c607bf5803abeef0d38be8880cee24df0c089327246fbde9a1197c3b6e2662c30dc7284ea68c2ada063337e2e8be1568a8d79b11c6eba3e91a5d965d986b2942e1a046bd539859c4bd3efdaceb28c257636201e3a81a63a528f2a310073b467ed9cc2fa5fc461e66ad0c5892cbfc1098ee277455002a12abf14eea08b6a468a840af0761a003288519140ab4e61ba3d31f98eac5e8dca4a2a0bf74b56e158ea9da7af2c9f17d5166245fff05a95e3e98a059e74d239941d68307ab03e0a389a44cdff93e701cc9608e747c17d78fbe5c457c917d731798efa507c071a3a8ea19ebaf308090bf9443fc56b99cb9471f88a0f10ed1c1e62901b7e4278eb08216e69e4 (by decide +kernel))))))
      (merge
       (merge
        (merge
         (merge
          (checked 193750 390 0x19881f037aa57a4404e765c9e8a421f06a406330d26366857c4b71a306c5372279e1fb650c8aef489116a9360cb12ac560f26462bee61ff078179cb3fa259f27605420a45b8c844b76414bd39bea37ab460af3a9d665e8cb6ed7f0a1b42a39d4c1cf7c168e94130dcf037f1bf9b063d75e9919dea3ab7dae799d686a363a9d3bd346803f9d6c22572f92d94ffc7b9811f89c070cf1766bb9b8bfa76e289ecd43a1a5355535fd098c295b1a1389908f92fbcda7037c0910a3a56aae3c5dfc4250c6f50771de74e30ea9783b1535819954f3704d87cd3a50540211a041455d39d7c92f8ad95c8636eced29f8329866d785fd9be8faf0111022ac71f153ba9492bbaec12bb91d35f6693e9fac7f90da0f7ee3e8c57a3f1795217d6c8633725b15b685e94d8ae824a3cf2a158208a310ce228565461b5af750895013be34100e2b1ced41ec4cfecebd87f7af7f12b0dbbb93629d151ee75b2bd76929590e80de4de94a3bda44729fd96e9a15892f779dc5a719c4fe0fb84b2c25f9547cc03456b367d4ee78a88c281a93059277bd0 (by decide +kernel))
          (checked 194140 391 0x7884cf95ba22e4adebf07317d15db2fa429d2d2f99a84ab26279a768b6b2d86c5cf546279741ee27a5e547e84241ca1b0de23a28e13ba2ca2ad0b9d465acdbc631657c31af2c108d8af4c29fd3ea1e35ab80a1a639223dbb9f8c6c8c4d4e6a2f7583963706b7e85353aa49454a83be22b53a89797d5a1e87631d72ace14cb49caf870c23574aacf4945056e939de97727eeeeb0c24a91b2d65d27cd58914e548ec4866900b4c6a435f6e8f92e521960f34b061bf5eb41be838499da9db043e08b24a0b46a87ea1845ced7dee5d28c8b41d8bbec8793ccc9c1fc7cba714466c358fec76abfd5ad66cda48443695d0fa9b297d4b92b457974697105a5f73f4dcb58271fbbcd86f62967dfdd183b210929370b9ff2f09b4c19a878a01d268dc7f906b41cce4386fe3c8a8d27bb401ab3cacc7ca8bbee7fc583612cfa9f124b347242be2f7221c219d440fc75f092117e5a75a09b2e645a5950b63f45f7e5f6f8d67e3862dabd04abbdbd04117474603ab54fc4ed26e61126927b9a13d58d698b7e948765015a5ed9502c51186bed0753c3bfe9bc216fb168fcbf25c2cfd2156362 (by decide +kernel)))
         (merge
          (checked 194531 390 0x119951e1fb3505543166e8c35964e8bcac6f52838b752b0c13d8aac09ba67851891939e02d1d79ffa7f95a500a9e21f1c5a7c561094210e5981a1d17bd25a4c2d15058a39c5dbbdf429cd20d72e8da3105a16fca75faad05e5570da90655e506f9d3f266ba0c0b77d27c3019f5a7502044fa0031215c353f4b90f03684e6333634c933252dddee50079b8e9d6b42c7a12306d16415803ee9fb520f3834a575724ff52c1deae6acc2c33b2cc440e9a48a3cdf0da6cae1211a5b0dcb975aa95430ab93b94299501beb58a2a5086309d58a11fce2079fdf7f1d0c4bf66f630cb80339479f41c02c1cbefbad5fab9205cedc836bf31f3f719c0cfb2d00e8171f3f3a866cb689ba5bde8020c5da660215b0a81b1b788482915a96816222d2fb647076f40c508160f084de8bef6a7fe343184a8ed92fab4a6dd950fb23790284c534a9320905f0fdcfee957c3cfa77d818dc01e4827ee8ec57035f880b1f0245acb4e6c1093ad7a2cfc3c179781c28d589cd3202bc72c9cd802d78506a9f0848fc45f75c4eb1d95d13ac7bd673b0c8bc76f3d72b5c80e4419dedb6a0f4c6591de464b602467ed2 (by decide +kernel))
          (checked 194921 391 0x244b7805e1afc623d489cc84ca52c363230e24ba5134bff385bac7b02b532d511a2e698f7f824cb934a9d52c02c870f0dcc482ea6e00905786a953536f9ce0450d68c70cb8c438ac80e2bd91182f88b140cacc068d15dfa29b51c3894cf06d4e8e9f7860ba061beb92a5d90cf48a61954a06c24cd95d780d6125369977fd841a7b09880f58e950b132312ea0c397cafaba5dda86a8aaec1578045060e8a0fa6146ece80ff635afc99b93dcbbb958b7e9acc447e42190290a239806ca8fa190c66fb00fbb44ccd225873caae827a845f5119a5dab58af16cb95a0ca142154cd801addb3c03f3a876ce9856f3b95c7bd4e6e036b9e6f8c2702505dfd281b6e9f061108e700fc1c42966eb1cea6126f7c44fcea3704a57979d2b4e6c2621e0b99bb77b9e7f0f9218b60022d4bc5d77255e3bb8fdc400d3e0d1dee1c88b798f91cd6936f4c311c103119e126aeec1a43b37af28fb52f3b8b571b197d97535e30d9086c15b120c7830ff9c63a754bf3e3d9e011e5630c9526d883a357d66243fe6acfad48170bb85d0966963c2d472777ecaa897d36e1a1 (by decide +kernel))))
        (merge
         (merge
          (checked 195312 390 0x863f08a6e3c3977882de704e2769b35c61f7030fc977f971ce959f7c17beaebad4ebc3edeeeccac0ea4468e6b43d7f67ef83f48cce8239a9d5cb5966a2fbd2c0e9821cf827d0fd784aa9a378ea5d553453359d7a9a902acb505139ccebb834d3d1d0d8fd49d936e697e2c3600c3cdc854be26dee9e43a9025218f1a935cd251d2dd89cfd63318490b1bbf6973d8c40e9b0932d1c13bc6df7cdb8bb7d91205dbca804bdb3da1ac472acff7eeb682ae38d066fa5af277c2f42dc42e008996c442b348505ce5b9f8ecf4149c8bb4d169c9ac48f507daee6f53657c1e58dd663d0a31d0b0d4c41f0e5b7f052ca0a40aec1e0f0904136f9c09373d8164ad90b939ce03b14a7e247ff98500881d2a3ebfd41419a81f12d7cedc0fd03682d46895499659b8e97a508367237e99db8a245849ae9f663408133cece1bd4abf8abd20b2e6ed6cf24c75f2e772c1d2224988dee49c42d6e7598cc910792e2ac73a074b1244f97d40f0b7e39fef52385696cbd330cc2d0d72d20838454f4e18966808a583783252f0d0e0d5de7bc67116c1ad2 (by decide +kernel))
          (checked 195702 391 0x2793f50514ef79901c4a05cf6c525096ee0ba5820f238a4265ae3f2a8925c121ccf1a2fb4d4f165409d696bb1f19cd0b4faa67425a397d3b7971baf66bd2dc8fecea664facf58fffcaf932a5c98f9d4f13dbcf5d97b6522a6b605350e83a4088ce03db62bbb945bd6ca9339212ce5ef36575adb70bd2ea9434361171874dfd545f99c5ae1e8b1ce888ab17c5dd9a99b40a2582cae706240cc6f9cc499789aeae869e3ab98b3ed80548bdc6b22ba1269c36fda19dba08e4d215bae5116516b73c7774fc13403e4dbeb841503389876003e0f665610a8a6340abf035d3c8ca9115c52b8881f29eb06ffe8dc8a27ecb86a1e16a203c1dbb2bf79c469f3c025d13aa928fef239603ad18b38b2ed9d2235ecb25170475104e1a807bd1ded2c5fe37a8d988a6a5e623d8f029418d92a6817f29267558a532433e6ab5064587fc3f0f980a5755571c272a2c8d56e963fa9b625d6bbb309cc250892782156101de65e51ead8ffcd34c5f3f5534b03170b8ca8d820d5339bb703a13a693422c6c4e8a0a544b6ae13a14b0cbdf868ecbe7f71efac7af8a7e09e5b437a9 (by decide +kernel)))
         (merge
          (checked 196093 391 0x4dfca28ec14abd881d69bc1dda52970cd5a316ab7738a8485ce9e39393b05a5f2b1cfa3c3b93d3c824354c4ce5bf2c205a128165a156e5b306a2774ca0528b9acc56cae6f5c85faff8e33ab995e988b32c4135c7be2032d33ec2bbd664f6d44d215efabbd0b2cd247315323adb61b4b7efb6216c20d69bacde3fd5366b77b7b0f0b67c79fa65ea969cb2efaba141dba2a3e12fad1e2b9fba3a6bd1424d925838f6fc25aaa45ffe2bb01ce348aae811c656c13b188e8ef607df9cb6cd44ff8e05194f99c155d85796c2ad4c2c5e840a61d8fa636ef70f5e4db577715460af65390906ddf04a145be3e4b44667146c001f468d020cf770f1b0e3041a150d325b0f2bdfd0518eb002d35e40f00e050dde713007250feaea73f27b8c74a1bc6f6dee17b2de2cdc87895349f8a192857705c94eb5948270e2ff8c64ecd88b70e26b5bc503f213dc83faf27bd8b553d9827ba1c1e3ad61b291728ac6e5a93ab5c6ed936cee2902a6aca6681ad0b96e474f8c245ea2525ca8f65a54c8b092e3377c002cbfae0541377c29b120d2fb14ed6d038a9 (by decide +kernel))
          (checked 196484 391 0x24e93c22a1ea0fa6364ef3f5e9d9ade93c5f43e0881bceb804dbe0e69a7b6bfca004fc24910cf3400865d64904e239e584f9b542965bb409086fd1a2678a8d66cb83a4bde3a6c9216a1b8472baf1afb8ee402d19bc19ea5acbc8e4391d3c1ef318f84b047b6056d3140871ae448a1691812849ef65e600a8e30efd507d8c5e530738222a72f500ecfe9a607329a72ad9a8b5a3848376fc4a5eeda1056e525f41e034f3f2d69d832deac93071a329369d40a730dc1d992812cf21ffb0f544758bcd990583ffe29e213d20ae27db9f1597fd425af9e83608d1eede7f9280aeefd824c79573d31595882430dc52d816dc05aba93b83f3a384d81d5def5aac81d102464bb6738e469e2deb39c8a1056fcdb9ed2382f294bd870db8b71252233dd7758a0ce4c3789b13a1bc8f0b309f35006d42ad14f82c7e5f58c60615b9e3451c88334ba4ac78ecf6589777d5b6d2fc4f3a04ee52e41625fa82ee5f2fe663043fd0d9e417f08dec639219e981c1a5d58726de970d62361e1913934ee66b0f1a78d632ec2a1e190157c0c2a3 (by decide +kernel)))))
       (merge
        (merge
         (merge
          (checked 196875 390 0x145c4f48a1b06e3572bc388a5a4dbed3e78841eba77699cc7e156d748f73a88f1a082c7ca43556fe9287c6bbe8da45689fdfe97a2af2758b1be62b405fe8d988ffb89f891a24283a018f7cfdebca32940bf5b80a28e670a8fbcd78f95b064632dbd5fdd71a588969c693a3ee7bb39e0d5f0946ce3bcf5c3362db908ca4c7dc6e0b5df1a72c26d128de08448277da1f0c6857d4cbee1e46b47daa26227162827ba6268c5277af828f4d73e33d2fc31c62b4497e334db648e31d9a9eca8a2ee3c6081903bcb2daabfcde903c82e8ab3792b5c416b0a15fe6a5644cce56e2882c295f692a5cb3186bb8549fca56d3dba1bb92bd0a3581f2d793b6397b792a9521b28797ebc62e874f6c1fec3940c8207234eb91ab635570b4ed763a91a13dcfa53a7881409e8b11e69fab88558c5bfc8d33f96d8f23213c408e85af61eb46a6ed598b2f45e4f2885af075ca603ef7227b11a4503db9294dbc86b046764a842dc82596fc303fd85655035fe1e15d7cfe27a1ded2f6a64fb276631f3a09da4e5cc10cbee86bb780431756e286f00c2005ad90 (by decide +kernel))
          (checked 197265 391 0x3d02acaf2b77c7ea560b9dbdd36e04519f244b6d816a99609624de4faed166885ea69ed20b50fe8ad58c8562fde96ae8ff6f8bdeb365d60098f9bd97dcd7adc2a5fc3e339826d501253e4762fbd4d98d7e838a3c785322a0e9893f5b20a91ca0cede00fca0b7b377bda3b9116561b2cbf378e852fbb7c4aee45c84f1ff356f72e75e13e25cdc0426205860ea799ded48657d4338af8cca7ba3572ee869e2562e860e37450b51fd8f2f407940de3c19ec4aafe69411a6c6a43bd59c8e53a98521b150adb71e85abc87e09aa2fa1d75f756df3260837d43c37ea668398f7a0d630763fa2781d51ff41dec47bed2edc9d68e46cc6efee78513b72e28184fe524cc9b7d2f7e90716e99277b0f61e6af77a51a6dc66009c9b2bb6b44c72a1ac29258b492b32c12f306e48ef2090f65413a2560ea0d8fe2fdd8a38de84b9f25053a0962a5c757ec860fafda2c7f552a54f422ca47683d192e2c378782cd3c908194089387e1f78ed3547bf4ffd695641bca4639dd5cbfd1e3f7673704f571a18dc97af67de02c3f45d8d66521cafdb11c242bb13d807b1a81a11100bc942d9cdb3e22f4 (by decide +kernel)))
         (merge
          (checked 197656 391 0x153ae221f2e7e0c27108966178e84b8f2912745d8352b05fdb10ee872620c7bc85a1c6017f93e919f4cc9cf4f1884050aeb82d5bcbc7e28dea723ba08b2bf6d470c79f24705f87b13216f28b6ba3d4bff925f90f0c6b3da6a7fa15a8fbe2cd85b47c77f3c13749ed7b49f2d56fbb2ed972a89dd24b80b3d5964c2692c82c5e1f18ec25c496a276d25c551941c240882d2d2192492a9bd3f9cedb71581e745d52d64049568c8f403e01b8ea85d72c50ce951a277fec7c25d8c896f6ab18456140bf53e249cad50a3686757c14c30a5fd5732cdae2e38a18ced1b5139ce957c128421e6fe45294a495bcdfde2c69b7d90f565c5c7778e215759b1be00be07cc29b9a9c908546f8d766194cf0ec030d617f12fefb8031adae0beba9736b381fee1717f3d3c0a5386f8ca9ecb5f5554bdc298ceea08db6debd48f3f79bf0a95be446b240e328680abc3b7981b0f058e5da15056cc3cce25a12bb71239efae73f38fc6d5f08907a62fe6999d5c96e658032b99bfe2e1deb33546e1f376534168d840972c58ec4b12970ae5b68d4d1ffcbbb2eb0cd4 (by decide +kernel))
          (checked 198047 391 0x6caa99c7864f96ec4666567918e844b2c526681e1c5f777dae79ebdc2651b5fca30651773521045158950dc5183a2f34f0ab97d1f3a50151856c9924d97521c6f4ebb9bb48c1f4451126fa3d56904f5a0bb5e2bfb77c2ee21822c47625079310a8616c1cef42846f003bcff2f8c914101d43ffdd0eeb66fd2c51b12f1eabcd92a404bd6a2c13b779e15c0bbd8af3908025719c10e6355130130f9f5d3838c1bdc28a21efa8d8ba712702fa8e1ded26954eb6c1d0071d43f83b412bb1d2056889b41a75b444df19c8ace94597c164d88e825446673ef3ebe1cd086c78f4e1a00e43554622654643a7351fb2394ad5ae9eebfb7ec485dca994ad44f1e83396b0b1a5692e3cf34bd2f472387616a929323868d5afe24875f17fa9f6ae91f8111d4eccdd8a95ab4a35962df9a2b56beb557261631c5521bca77bc07c816c778427347b1504f41c8a9d2f6769583cc650d926d464f37bba19400a07711995d7855ceb645dc6c9bbbda8310a4a913007915525734e2bdca8130e64373424721b7578cf991973fb7a2b5dd94bf326b606c60260b5de1713a06f (by decide +kernel))))
        (merge
         (merge
          (checked 198438 390 0x21a273111a04cc05048d7bd318392fa3d2af0422c23edb0e8046c22212197e4cdc1cdd4d458f7643c0d6025df4568a8adc8246085eeb3ec19c93af7318f0640f69d6348766ebc78d973d5510dba579ec5a12b2ec70be3406f69c2c675aed154f1f7f4e349e7b20d038b7d55a73b5e16bc91c4b5660442c6a26afacde07af71fec79d183630369c79e56c5d53df17c628621fbd363c65bdec4eb95b022bbaaaf8734f5c9dea9f413a611f8433a590fdf21b89731ef6d9b35d68512b3f999351bcf23e7b83a60c149b93ca3653a1128d5f76b0b3bce73b2377438379df0151841dfa10e789b20fffa949be5920215d9d46cd027beecbd1ab3d9e94481a7c99af1658d9d690fd015432f6b54a4cac6b0f98c66660df7a3c8cc911c68a74e0b891ed1de3f2d3a1cd0b051e145bc8d42576e08faea4b3c5913dcdfac2c961fa99b41eaede7e9e93e4a9504edbf53440aa4f4ba9bd1d50399d4b3d7a63b52c0a5dbd7849f3d8304a9602e6a3922eb3792bc77f549a007050de75ebf41bfb6ec38825d3e130c8e704151825a081d1641ae54a540d859541fe0469dd721a364f255e8d0 (by decide +kernel))
          (checked 198828 391 0x57d0f7b8bbe991f8bfa57cd363b87c758e9fea5bd1b9ae060890960e708499e4962ac7c5ecf4cb21ca78151a3809e800612194e16f24152475c2f4427be34e20f477dffdb00b1ad04d5d256b59dcff98e0fe30523cd3a77ebe6642310ccb242836ad2e9825d66cb75edc886630186e5da5ba1c7b1c9e76ec9d79c565e15c3b1e0e5bb08e1cbde0b07979e8a3a1378b83c50262273b8ee728f9dab1aa133f74d4f2c6dc68ec1c7fdff5400cdad000232108705208f451ad80aeab7316bde3a0adda54bb0faea2c974abd3de9fb10e2ff803a3fc9c8c79acceeebdba0375316aed4eef09a631345ff9446cac806ea58390f64dacf22f5e113e9154dbbe3461bfa5117545ffd767e5bad87832db14b25c90da0cccfd29f94dc0713079f44274478cb7c9bd8aaf003296eca41a4304b8e6910525ec81b4b36df712895c28c624e8f31e13f37c3ca4c9c752f9641d373716c9415ec53a8150fc5b26f5689d51eb0bc57cd05e3a3ed9f213d3a18d2afc453fe75b6937104b2d00f173b28dc20495ed2a19bd70922ff18927d9cba1f04086091dcfdca9a38a1640f525799fcd509f2d03c23336 (by decide +kernel)))
         (merge
          (checked 199219 391 0x783fd648d1c26f473c6b906833175217f693b8e2d90d24e28a426db6802d7e510901ea229148190ba39ba38073071f9dfbd3b69fd0affdc7bf26dcad1928826dc7c67a2245bc3bdb9013dad6f9f370f1f04705ac3c17385f7125b8046a09bf6c6c442637b93206053fcfffeee372fcdeb71e7500daa1ffd0a5537cb2192c9a925d784e22ed9592e8731b8412bf48280f88515f661e0aabe9d9bee677706c6f0830fcb7bffeb8cd5bf550e1aa1887d855fe55040a40c614ba60a48de02bb7c5ac325a097a3bcf6b533c169ada287e3a954b0fd994002dc59e2934f9da1773f07157dd42ca2536706dd15cf3b45510ff0aa5f3fbbfb4e1ab498356ed670b741de2436392021bd962532dbc3ac4333b1743eae662380b82a4db5536ec3ccb7eebdd300a0a8c20f14ec93b2fcd9602c2305ed9e99eff646dace258d58631e271d42333b1cfe3d328548b06055005ff5b4c22f84a32d3d2d9fd951bf7a7e0a56cf33b31721ff69b68b2a13ff2ed494b9f527b6140f53a0b17373a471830e4a010f32b477d9fc4c5a58ac873e2f1bcb84f5e436bdf375a56db522 (by decide +kernel))
          (checked 199610 391 0x1a624dab3ac173ea7ac5ec5fb892792563ed84a787a793ddbf0cc2b44bf704506ff35841b704081a6f3cca630d15e2c6d6bf353c91dc246ff6d2e19c58c9fa09c6ab09ecc0025bac9bde6b3de5dc38243d6aa07a997e9f68345e0443f7e76e270504b91ebd254dbc16dbbfcbfd6a60076e0eb688a4f0019f4e0a5adf482559b26c9e8a047051ec329881f7f6ea21a929cb4ca92768d7dc39889bc269d3ee52705fb91146e0d4798d2285a4c587794a91cbd2689d7f01f5ee3dbb92ae1de6c23611c915ebdcebf6ac5a0c23e0342ff2c0a0157749a0a69fdc7f2105566e239024e34f83af990b7027e3b5fac9016741a0b1c01b2cf8277ef8c2855608949191a61b3655a1511c2f9b07e51a867f211f96c614bfb3dbe9a2e334df646c43660626f54112e0404f9b9ff11582a24b6347ee065bf695e0218c6cdb8a4f256570d69046c12af2b733f9d172035fdc50afedfd7ab89140375c21b26043a56f57317d79bd2834206da5e3b5ec4fcd09c0e27fa041a8016b8e58f5bc81157cadd392183e46992beec523d1c3628581506f16cf7a373cb0 (by decide +kernel)))))))))))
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

lemma fScale (p : Frame) (e : ℤ) : (p.scale e).F=e^2*p.F := by
  simp only [F,scale]; ring

lemma cScale (p : Frame) (e : ℤ) : (p.scale e).C=e^2*p.C := by
  simp only [C,scale]; ring


inductive Move where
  | exchange | negate | plus | minus | up | down

def step (p : Frame) : Move → Frame
  | .exchange => ⟨p.a,p.s,p.t,p.d⟩
  | .negate => ⟨p.a,p.s,-p.d,p.t⟩
  | .plus => ⟨p.a,2*p.s+p.d,3*p.s+2*p.d,p.t⟩
  | .minus => ⟨p.a,2*p.s-p.d,2*p.d-3*p.s,p.t⟩
  | .up => ⟨3*p.a+4*p.d,p.s,2*p.a+3*p.d,p.t⟩
  | .down => ⟨3*p.a-4*p.d,p.s,3*p.d-2*p.a,p.t⟩

def act (p : Frame) : List Move → Frame
  | [] => p
  | j::w => (p.step j).act w

lemma stepF (p : Frame) (j : Move) : (p.step j).F=p.F := by
  cases j <;> simp only [step,F] <;> ring

lemma stepLine (p u : Frame) (k : ℤ) (j : Move) :
    (p.line u k).step j = (p.step j).line (u.step j) k := by
  cases j <;> simp only [step,line] <;> congr 1 <;> ring

lemma actF (p : Frame) (w : List Move) : (p.act w).F=p.F := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [act,ih,stepF]

lemma actLine (p u : Frame) (k : ℤ) (w : List Move) :
    (p.line u k).act w = (p.act w).line (u.act w) k := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih => rw [act,stepLine,ih,act,act]

def axis (e g h : ℤ) : Frame := ⟨2*e,0,g,h⟩
def origin (e g h s r : ℤ) : Frame := ⟨0,2*e*s,h*r,-g*r⟩

lemma seed {e g h s r n : ℤ} (hn : n=6*s^2-r^2) (hg : g^2+h^2=2*e^2) (k : ℤ) :
    ((axis e g h).line (origin e g h s r) k).F=(2*e)^2*n := by
  simp only [F,line,axis,origin]
  rw [hn]
  linear_combination -2*(k^2+r^2)*hg


lemma costIdentity (p u : Frame) (k : ℤ) :
    p.C*(p.line u k).C=(p.C*k+p.B u)^2+p.C*u.C-(p.B u)^2 := by
  simp only [line,B,C]
  ring

def Test (n : ℕ) (p u : Frame) (e : ℤ) :=
  0 < p.C ∧ ∃ m l : ℤ,
    m^2+p.C*e^2*l^2=p.C*(2*(n:ℤ)*e^2-u.C)+(p.B u)^2 ∧
    p.C ∣ m-p.B u ∧
    ∃ v : Frame, p.line u ((m-p.B u)/p.C) = v.scale e ∧ l^2 ≤ v.a^2

lemma ofTest {n : ℕ} {p u : Frame} {e : ℤ} (he : e ≠ 0)
    (hf : ∀ k : ℤ, (p.line u k).F=e^2*(n:ℤ)) (ht : Test n p u e) : Good n := by
  obtain ⟨hp,m,l,hq,hd,v,hv,hs⟩ := ht
  let k := (m-p.B u)/p.C
  have hk : p.C*k+p.B u=m := by
    unfold k
    rw [Int.mul_ediv_cancel' hd]
    ring
  have hnorm := hf k
  have hc := costIdentity p u k
  change p.line u k = v.scale e at hv
  rw [hv,fScale] at hnorm
  rw [hk,hv,cScale] at hc
  refine ofFrame (mul_left_cancel₀ (pow_ne_zero 2 he) hnorm) ?_ hs
  apply mul_left_cancel₀ (mul_ne_zero hp.ne' (pow_ne_zero 2 he))
  linear_combination hc + hq

lemma byRotation {n : ℕ} {e g h s r : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (he : e ≠ 0) (hg : g^2+h^2=2*e^2) (w : List Move)
    (ht : Test n ((axis e g h).act w) ((origin e g h s r).act w) (2*e)) : Good n := by
  refine ofTest (mul_ne_zero (by decide) he) ?_ ht
  intro k
  rw [← actLine,actF]
  exact seed hn hg k

lemma parameter {p : Frame} {n r : ℤ} (hn : n=6*p.s^2-r^2) (hf : p.F=n) :
    ∃ g h : ℤ, let e := p.a^2+r^2;
                g^2+h^2=2*e^2 ∧ (axis e g h).line (origin e g h p.s r) p.a =
                  p.scale (2*e) := by
  unfold F at hf
  refine ⟨2*(p.a*p.d-r*p.t),2*(r*p.d+p.a*p.t),?_,?_⟩
  · linear_combination -2*(p.a^2+r^2)*(hf + hn)
  · simp only [line,origin,axis,scale]
    congr 1 <;> ring

end Frame



namespace Frame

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


lemma posScale (p : Frame) (e : ℤ) : (p.scale e).posF=e^2*p.posF := by
  simp only [posF,scale]; ring

inductive Change where
  | negS | negT | plus | minus | shear (j : ℤ)

def change (p : Frame) : Change → Frame
  | .negS => ⟨p.a,-p.s,p.d,p.t⟩
  | .negT => ⟨p.a,p.s,p.d,-p.t⟩
  | .plus => ⟨p.a,2*p.s+3*p.d,p.s+2*p.d,p.t⟩
  | .minus => ⟨p.a,2*p.s-3*p.d,2*p.d-p.s,p.t⟩
  | .shear j => ⟨p.a+2*j*(p.s+p.t),p.s+j*p.a+j^2*(p.s+p.t),
      p.d,p.t-j*p.a-j^2*(p.s+p.t)⟩

def walk (p : Frame) : List Change → Frame
  | [] => p
  | j::w => (p.change j).walk w

lemma changeF (p : Frame) (j : Change) : (p.change j).posF=p.posF := by
  cases j <;> simp only [change,posF] <;> ring

lemma changeLine (p u : Frame) (k : ℤ) (j : Change) :
    (p.line u k).change j = (p.change j).line (u.change j) k := by
  cases j <;> simp only [change,line] <;> congr 1 <;> ring

lemma walkF (p : Frame) (w : List Change) : (p.walk w).posF=p.posF := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [walk,ih,changeF]

lemma walkLine (p u : Frame) (k : ℤ) (w : List Change) :
    (p.line u k).walk w = (p.walk w).line (u.walk w) k := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih => rw [walk,changeLine,ih,walk,walk]


def direction (e g h : ℤ) : Frame := ⟨-2*h,e,0,g⟩
def anchor (e g h u v : ℤ) : Frame := ⟨g*u,0,e*v,h*u⟩

lemma start {e g h u v n : ℤ} (hn : n=u^2+6*v^2) (hg : g^2+2*h^2=e^2) (k : ℤ) :
    ((direction e g h).line (anchor e g h u v) k).posF=e^2*n := by
  simp only [posF,line,direction,anchor]
  rw [hn]
  linear_combination (u^2+2*k^2)*hg

def PlusTest (n : ℕ) (p u : Frame) (e : ℤ) :=
  0 < p.C ∧ ∃ m l : ℤ,
    m^2+p.C*e^2*l^2=p.C*(2*(n:ℤ)*e^2-u.C)+(p.B u)^2 ∧
    p.C ∣ m-p.B u ∧
    ∃ v : Frame, p.line u ((m-p.B u)/p.C) = v.scale e ∧ v.a^2 ≤ l^2

lemma ofPlusTest {n : ℕ} {p u : Frame} {e : ℤ} (he : e ≠ 0)
    (hf : ∀ k : ℤ, (p.line u k).posF=e^2*(n:ℤ)) (ht : PlusTest n p u e) : Good n := by
  obtain ⟨hp,m,l,hq,hd,v,hv,hs⟩ := ht
  let k := (m-p.B u)/p.C
  have hk : p.C*k+p.B u=m := by
    unfold k
    rw [Int.mul_ediv_cancel' hd]
    ring
  have hnorm := hf k
  have hc := costIdentity p u k
  change p.line u k = v.scale e at hv
  rw [hv,posScale] at hnorm
  rw [hk,hv,cScale] at hc
  refine ofPositiveFrame (mul_left_cancel₀ (pow_ne_zero 2 he) hnorm) ?_ hs
  apply mul_left_cancel₀ (mul_ne_zero hp.ne' (pow_ne_zero 2 he))
  linear_combination hc + hq


lemma byPositiveRotation {n : ℕ} {e g h u v : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (he : e ≠ 0) (hg : g^2+2*h^2=e^2) (w : List Change)
    (ht : PlusTest n ((direction e g h).walk w) ((anchor e g h u v).walk w) e) : Good n := by
  refine ofPlusTest he ?_ ht
  intro k
  rw [← walkLine,walkF]
  exact start hn hg k

lemma plusParameter {p : Frame} {n u : ℤ} (hn : n=u^2+6*p.d^2) (hf : p.posF=n) :
    ∃ g h : ℤ, let e := u^2+2*p.s^2;
                g^2+2*h^2=e^2 ∧ (direction e g h).line (anchor e g h u p.d) p.s =
                  p.scale e := by
  unfold posF at hf
  refine ⟨p.a*u+2*p.t*p.s,p.t*u-p.a*p.s,?_,?_⟩
  · linear_combination (u^2+2*p.s^2)*(hf + hn)
  · simp only [line,direction,anchor,scale]
    congr 1 <;> ring

end Frame

namespace Frame

def ParabolicTest (n : ℕ) : Prop :=
  ∃ a d u v l : ℤ, a^2+6*d^2-(n:ℤ)=2*u*v ∧ 2 ∣ u+v ∧
    l^2=(n:ℤ)+2*d^2-u^2-4*u*v-v^2 ∧ a^2 ≤ l^2

lemma ofParabolicTest {n : ℕ} (h : ParabolicTest n) : Good n := by
  obtain ⟨a,d,u,v,l,h₁,⟨s,hs⟩,h₂,h₃⟩ := h
  have hv : v=2*s-u := by omega
  rw [hv] at h₁ h₂
  refine ofPositiveFrame (p := ⟨a,s,d,u-s⟩) (l:=l) ?_ ?_ h₃
  · simp only [posF]
    linear_combination h₁
  · simp only [C]
    linear_combination h₁ + h₂

lemma shearIdentity {a u v d n : ℤ} (h : a^2+6*d^2-n=2*u*v) (j : ℤ) :
    (a+2*j*u)^2+6*d^2-n=2*u*(v+2*j*a+2*j^2*u) := by
  linear_combination h

lemma viaShear {n : ℕ} {a u v d : ℤ} (h : a^2+6*d^2-n=2*u*v)
    (hp : 2 ∣ u+v) (j l : ℤ)
    (he : let w := v+2*j*a+2*j^2*u; l^2=(n:ℤ)+2*d^2-u^2-4*u*w-w^2)
    (hs : (a+2*j*u)^2 ≤ l^2) : Good n := by
  obtain ⟨s,hs'⟩ := hp
  exact ofParabolicTest ⟨a+2*j*u,d,u,v+2*j*a+2*j^2*u,l,shearIdentity h j,
    ⟨s+j*a+j^2*u,by linear_combination hs'⟩,he,hs⟩

end Frame


namespace Frame

def NegativeTest (n : ℕ) : Prop :=
  ∃ r s e g h : ℤ, ∃ w : List Move, (n:ℤ) = 6*s^2-r^2 ∧ e ≠ 0 ∧
    g^2+h^2=2*e^2 ∧ Test n ((axis e g h).act w) ((origin e g h s r).act w) (2*e)

def PositiveTest (n : ℕ) : Prop :=
  ∃ u v e g h : ℤ, ∃ w : List Change, (n:ℤ) = u^2+6*v^2 ∧ e ≠ 0 ∧
    g^2+2*h^2=e^2 ∧ PlusTest n ((direction e g h).walk w) ((anchor e g h u v).walk w) e

lemma ofNegativeTest {n : ℕ} (ht : NegativeTest n) : Good n := by
  obtain ⟨r,s,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byRotation hn he hg w hc

lemma ofPositiveTest {n : ℕ} (ht : PositiveTest n) : Good n := by
  obtain ⟨u,v,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byPositiveRotation hn he hg w hc

end Frame

theorem geometricReduction
    (hpos : ∀ p m : ℕ, MinimalFailure p m → p.Prime → PrimeRestriction p m →
      p%24=7 → Frame.PositiveTest p)
    (hneg : ∀ p m : ℕ, MinimalFailure p m → p.Prime → PrimeRestriction p m →
      p%24=23 → Frame.NegativeTest p)
    (hc : ∀ n m : ℕ, MinimalFailure n m → ¬n.Prime → AngleRestriction n →
      MissingSlices n → BinaryFamily n) (n : ℕ) : Good n := by
  refine remainingCase ?_ n
  intro k m hk ha _ _
  by_cases hp : k.Prime
  · have hr := primeRestrictionOfFailure hk hp
    apply familyOfGood
    rcases hr.2.2 with ⟨h₁,_⟩|⟨h₂,_⟩
    · exact Frame.ofPositiveTest (hpos k m hk hp hr h₁)
    · exact Frame.ofNegativeTest (hneg k m hk hp hr h₂)
  exact hc k m hk hp ha (missingOfFailure hk.failure)

end FourSquareRefinement

open FourSquareRefinement

theorem OMA.solution : type_of% @OMA.S_oeis_a270073.main := by
  apply remainingCase
  intro n m hmin hangle hbound hbox
  have hprime := primeRestrictionOfFailure hmin
  have hslices := missingOfFailure hmin.failure
  have hpos := mt Frame.ofPositiveTest hmin.failure
  have hneg := mt Frame.ofNegativeTest hmin.failure
  have hshear := mt Frame.ofParabolicTest hmin.failure
