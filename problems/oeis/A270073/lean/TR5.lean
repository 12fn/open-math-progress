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
def ZeroCross (n : ℕ) : Prop :=
  ∃ x y z w : ℤ, 0 ≤ x*y ∧ (n:ℤ)=x^2+y^2+z^2+w^2 ∧ x*y+2*z*w=0

lemma ofZeroCross {n : ℕ} (h : ZeroCross n) : Good n := by
  obtain ⟨x,y,z,w,hxy,hn,hc⟩ := h
  exact ofInt x y z w 0 hxy hn (by simpa using hc)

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

lemma halfPair {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    ∃ u v : ℕ, a^2+b^2=2*(u^2+v^2) := by
  obtain ⟨u,hu⟩ : ∃ u : ℕ, 2*u=a+b := ⟨(a+b)/2,by omega⟩
  rcases le_total a b with h|h
  · obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+a=b := ⟨(b-a)/2,by omega⟩
    exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+b=a := ⟨(a-b)/2,by omega⟩
  exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩

lemma zeroVector {n a b : ℕ} {x y : ℤ}
    (he : (n:ℤ) = (↑(a^2+b^2 : ℕ):ℤ)*x^2+(↑(a^2+4*b^2 : ℕ):ℤ)*y^2) :
    ZeroCross n := by
  refine ⟨(a:ℤ)*|x|,2*b*|y|,(b:ℤ)*|x|,-((a:ℤ)*|y|),by positivity,?_,by ring⟩
  rw [he]
  push_cast
  ring_nf
  simp only [sq_abs]

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  t : ℤ

namespace Point

def N (v : Point) := v.x^2+v.y^2+v.z^2+v.w^2
def Q (v : Point) := v.x*v.y+2*v.z*v.w-v.t^2
end Point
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

lemma changeBasis {f g : Spin} {p : Point} (h : f.Produces g p) (k : ℤ) :
    (f.addMul g k (-1)).Produces f p := by
  simp only [Produces,omegaPair,X,Y,Z,W,T,addMul] at *
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination ho
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz
  · linear_combination hw
  · linear_combination ht

def K (f : Spin) : ℤ :=
  4*f.a^4+f.b^4+4*f.c^4+f.d^4+4*(f.a*f.b-f.c*f.d)^2+(f.a*f.b+f.c*f.d)^2

def Contains (f : Spin) (p : Point) := ∃ g : Spin, f.Produces g p
lemma powers (x : ℤ) :
    (x%2=0 ∧ x^2%4=0 ∧ x^4%8=0) ∨ (x%2=1 ∧ x^2%8=1 ∧ x^4%8=1) := by
  have h : ∀ x : ZMod 8, (4*x=0 ∧ 2*x^2=0 ∧ x^4=0) ∨
    (4*x=4 ∧ x^2=1 ∧ x^4=1) := by decide
  have hh := h x
  have hv (u v : ℤ) (he : (u:ZMod 8)=(v:ZMod 8)) : 8 ∣ u-v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; rw [he,sub_self])
  rcases hh with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · have ha := hv (4*x) 0 (by push_cast; exact h1)
    have hb := hv (2*x^2) 0 (by push_cast; exact h2)
    have hc := hv (x^4) 0 (by push_cast; exact h3)
    omega
  have ha := hv (4*x) 4 (by push_cast; exact h1)
  have hb := hv (x^2) 1 (by push_cast; exact h2)
  have hc := hv (x^4) 1 (by push_cast; exact h3)
  omega

end Spin
namespace Circle
variable {p : ℕ} {s : ℤ}
lemma cancel_square (hs : s≠0) (z : ℤ) : IsSquare (s^2*z) ↔ IsSquare z := by
  constructor
  · rintro ⟨t,ht⟩
    rw [← sq] at ht
    obtain ⟨u,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show s^2 ∣ t^2 from ⟨_,ht.symm⟩)
    rw [mul_pow] at ht
    exact ⟨u,by rw [← sq]; exact mul_left_cancel₀ (pow_ne_zero 2 hs) ht⟩
  exact fun h => (IsSquare.sq s).mul h

lemma sq8 (a : ℤ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  rw [sq, Int.mul_emod]
  have h : 0≤a%8 := Int.emod_nonneg _ (by decide)
  have h' : a%8<8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases a%8 <;> decide

lemma anis [Fact p.Prime] (h₃ : p%4=3) {x y : ZMod p} (he : x^2+y^2=0) :
    x=0 ∧ y=0 := by
  by_cases hy : y=0
  · simp [hy] at he; exact ⟨he,hy⟩
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp _ h₃
  refine ⟨x/y,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy hy)]
  linear_combination -he

lemma two_ne (hp : p.Prime) (h : p≠2) : (2:ZMod p)≠0 := by
  have ht : ¬p ∣ 2 := by
    intro hd
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) hd
    omega
  simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ht)

end Circle
end FourSquareRefinement
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

def J (v : Point) (f : Spin) : Spin :=
  ⟨v.t*f.a-v.y*f.c-v.z*f.d,v.t*f.b-2*v.w*f.c+v.x*f.d,
   v.x*f.a+v.z*f.b-v.t*f.c,2*v.w*f.a-v.y*f.b-v.t*f.d⟩

def scale (c : ℤ) (f : Spin) : Spin := ⟨c*f.a,c*f.b,c*f.c,c*f.d⟩
def zero : Spin := ⟨0,0,0,0⟩

end FourSquareRefinement.Clifford

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma pair_eight (x y : ℤ) :
    ((x^2+y^2)%8=2 → x*y%2=1) ∧ ((x^2+y^2)%8=5 → x*y%4=2) := by
  have h := Circle.sq8 (x+y)
  rw [show (x+y)^2=x^2+y^2+2*(x*y) by ring] at h
  constructor <;> intro h' <;> omega

lemma classify (hn : v.N%8=7) (he : v.Q=0) :
    v.x*v.y%8=2 ∨ v.x*v.y%8=5 ∨ v.x*v.y%8=6 := by
  unfold N at hn
  have ha : (v.x^2+v.y^2)%8=2 ∧ (v.z^2+v.w^2)%8=5 ∨
      (v.x^2+v.y^2)%8=5 ∧ (v.z^2+v.w^2)%8=2 := by
    have h₁ := Circle.sq8 v.x
    have h₂ := Circle.sq8 v.y
    have h₃ := Circle.sq8 v.z
    have h₄ := Circle.sq8 v.w
    omega
  unfold Q at he
  rw [mul_assoc (2:ℤ)] at he
  have hb := pair_eight v.x v.y
  have hc := pair_eight v.z v.w
  have ht := Circle.sq8 v.t
  omega

lemma not_square (hn : v.N%8=7) (he : v.Q=0) : ¬IsSquare (v.x*v.y) := by
  rintro ⟨k,hk⟩
  have h := classify hn he
  rw [hk,← sq] at h
  have := Circle.sq8 k
  omega

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

def pivot (f : Spin) := f.a*f.b-f.c*f.d
def left (f : Spin) (x y : ℤ) := f.c^2*y-f.a^2*x
def right (f : Spin) (x y : ℤ) := f.b^2*y-f.d^2*x
def cross (f : Spin) (x y : ℤ) := f.b*f.c*y-f.a*f.d*x

lemma identity (f : Spin) (x y : ℤ) :
    cross f x y^2=pivot f^2*(x*y)+left f x y*right f x y := by
  unfold cross pivot left right;ring

lemma kernel (h : f.Produces g v) : Clifford.J v f=Clifford.zero := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Clifford.J,Clifford.zero,Spin.mk.injEq,← hx,← hy,← hz,← ht,
    ← hw]
  unfold omegaPair at ho
  simp only [X,Y,Z,T,W]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · ring
  · linear_combination -f.c*ho
  linear_combination -f.d*ho

lemma coords (h : Clifford.J v f=Clifford.zero) :
    pivot f*v.z=left f v.x v.y ∧ 2*pivot f*v.w=right f v.x v.y ∧
      pivot f*v.t=cross f v.x v.y := by
  simp only [Clifford.J,Clifford.zero,Spin.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  unfold pivot left right cross
  refine ⟨?_,?_,?_⟩
  · linear_combination f.c*a+f.a*c
  · linear_combination f.d*b+f.b*d
  linear_combination f.b*a+f.d*c

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma pivot_bound (f : Spin) : 8*pivot f^2≤f.H^2 := by
  have he : f.H^2-8*pivot f^2 =
      (2*(f.a^2+f.c^2)-(f.b^2+f.d^2))^2+8*(f.a*f.d+f.b*f.c)^2 := by
    unfold H pivot
    ring
  exact sub_nonneg.mp (by rw [he];positivity)

def A (f : Spin) := 4*pivot f^2+4*f.a^4+f.d^4
def B (f : Spin) := -(4*f.a^2*f.c^2+f.b^2*f.d^2)
def C (f : Spin) := 4*pivot f^2+4*f.c^4+f.b^4
def cost (f : Spin) (x y : ℤ) := 4*pivot f^2*(x^2+y^2)+4*left f x y^2+right f x y^2

lemma det (f : Spin) : A f*C f-B f^2=4*pivot f^2*f.K := by
  unfold A B C K pivot
  ring

lemma form (f : Spin) (x y : ℤ) :
    cost f x y=A f*x^2+2*B f*x*y+C f*y^2 := by
  unfold cost A B C left right
  ring

lemma complete (f : Spin) (x y : ℤ) :
    A f*cost f x y=(A f*x+B f*y)^2+4*pivot f^2*f.K*y^2 := by
  rw [form]
  linear_combination y^2*det f

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

structure Fits (n : ℕ) (f : Spin) (x y : ℤ) : Prop where
  pivot_ne : pivot f≠0
  sign : 0≤x*y
  first : pivot f ∣ left f x y
  second : 2*pivot f ∣ right f x y
  value : cost f x y=4*pivot f^2*n

theorem Fits.good (h : Fits n f x y) : Good n := by
  have hm := h.pivot_ne
  obtain ⟨z,hz⟩ := h.first
  obtain ⟨w,hw⟩ := h.second
  have he : cross f x y^2=pivot f^2*(x*y+2*z*w) := by
    rw [identity,hz,hw];ring
  obtain ⟨t,ht⟩ := (Circle.cancel_square hm _).mp
    (show IsSquare (pivot f^2*(x*y+2*z*w)) by rw [← he];exact IsSquare.sq _)
  refine ofInt x y z w t h.sign ?_ (by rw [ht,sq])
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) (pow_ne_zero 2 hm))
  have hv := h.value
  rw [cost,hz,hw] at hv
  linear_combination -hv

lemma fits_of (hf : f.Contains v) (hp : pivot f≠0) (hx : 0≤v.x*v.y) (hn : v.N=n) :
    Fits n f v.x v.y := by
  obtain ⟨hz,hw,_⟩ := coords (kernel hf.choose_spec)
  refine ⟨hp,hx,⟨v.z,hz.symm⟩,⟨v.w,hw.symm⟩,?_⟩
  rw [cost,← hz,← hw,← hn,N];ring

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma fits_left (hf : pivot f≠0) (hs : 0≤x*y) (hl : pivot f ∣ left f x y)
    (he : cost f x y=4*pivot f^2*n) : Fits n f x y := by
  refine ⟨hf,hs,hl,?_,he⟩
  obtain ⟨z,hz⟩ := hl
  rw [cost,hz] at he
  apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  exact ⟨(n:ℤ)-(x^2+y^2+z^2),by linear_combination he⟩

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma two_divides (he : cost f x y=4*pivot f^2*n) :
    2*pivot f ∣ A f*x+B f*y ∧ 2*pivot f ∣ C f*y+B f*x := by
  have h := complete f x y
  rw [he] at h
  have h' : C f*cost f x y=(C f*y+B f*x)^2+4*pivot f^2*f.K*x^2 := by
    rw [form]
    linear_combination x^2*det f
  rw [he] at h'
  constructor <;> apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
  · exact ⟨A f*n-f.K*y^2,by linear_combination -h⟩
  exact ⟨C f*n-f.K*x^2,by linear_combination -h'⟩

lemma divisibility (he : cost f x y=4*pivot f^2*n) :
    pivot f ∣ A f*left f x y ∧ pivot f ∣ C f*left f x y := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := two_divides he
  constructor
  · refine ⟨(4*pivot f*f.c^2-f.d^2*(f.c*f.d+f.a*f.b))*y-2*f.a^2*r,?_⟩
    simp only [A,B,left,pivot] at hr ⊢
    linear_combination -f.a^2*hr
  refine ⟨2*f.c^2*s-(4*pivot f*f.a^2+f.b^2*(f.a*f.b+f.c*f.d))*x,?_⟩
  simp only [C,B,left,pivot] at hs ⊢
  linear_combination f.c^2*hs

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

def allowed (a b : ℤ) (n : ℕ) :=
  ∀ q : ℕ, q.Prime → q ∣ n → (q:ℤ) ∣ a → (q:ℤ) ∣ b → q%4≠1

lemma prime_component {q : ℕ} (hq : q.Prime) (hq' : q%4≠1)
    (hd : (q:ℤ)^2 ∣ x^2+y^2) : (q:ℤ) ∣ x := by
  rcases hq.eq_two_or_odd with rfl|ho
  · norm_num at hd ⊢
    have := powers x
    have := powers y
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hh : (q:ℤ) ∣ x^2+y^2 := (dvd_pow_self _ (by decide : 2≠0)).trans hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh ⊢
  push_cast at hh
  have h₃ : q%4=3 := by omega
  exact (Circle.anis h₃ hh).1

lemma first_component {q : ℕ} {a b : ℤ} (hq : q.Prime)
    (h : (q:ℤ) ∣ a → (q:ℤ) ∣ b → q%4≠1)
    (ha : (q:ℤ) ∣ a*x) (hb : (q:ℤ) ∣ b*x) (he : (q:ℤ)^2 ∣ x^2+y^2) :
    (q:ℤ) ∣ x ∧ (q:ℤ) ∣ y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have hx : (q:ℤ) ∣ x := by
    by_contra he'
    exact he' (prime_component hq (h ((hp.dvd_mul.mp ha).resolve_right he')
      ((hp.dvd_mul.mp hb).resolve_right he')) he)
  have hq' : (q:ℤ)^2 ∣ y^2 := (dvd_add_right (pow_dvd_pow_of_dvd hx 2)).mp he
  exact ⟨hx,(Int.pow_dvd_pow_iff (by decide : 2≠0)).mp hq'⟩

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma component {a b : ℤ} (hn : 0<n) (h : allowed a b n)
    (ha : (n:ℤ) ∣ a*x) (hb : (n:ℤ) ∣ b*x) (he : (n:ℤ)^2 ∣ x^2+y^2) :
    (n:ℤ) ∣ x := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases h₁ : n=1
    · simp [h₁]
    obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd h₁
    have hd := Int.natCast_dvd_natCast.mpr hqn
    obtain ⟨⟨X,rfl⟩,⟨Y,rfl⟩⟩ := first_component hq (h q hq hqn)
      (hd.trans ha) (hd.trans hb) ((pow_dvd_pow_of_dvd hd 2).trans he)
    obtain ⟨k,rfl⟩ := hqn
    have hk := Nat.pos_of_mul_pos_left hn
    have hk' : k<q*k := by nlinarith [hq.two_le]
    have h₀ : (q:ℤ)≠0 := by exact_mod_cast hq.ne_zero
    rw [Nat.cast_mul,mul_dvd_mul_iff_left h₀]
    apply ih k hk' hk (fun d hp hd => h d hp (dvd_mul_of_dvd_right hd _)) (y:=Y)
    · rwa [Nat.cast_mul,mul_left_comm a,mul_dvd_mul_iff_left h₀] at ha
    · rwa [Nat.cast_mul,mul_left_comm b,mul_dvd_mul_iff_left h₀] at hb
    rwa [Nat.cast_mul,mul_pow,mul_pow,mul_pow,← mul_add,
      mul_dvd_mul_iff_left (pow_ne_zero 2 h₀)] at he

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

def bad (q : ℕ) (f : Spin) :=
  (q:ℤ) ∣ pivot f ∧ (q:ℤ) ∣ A f ∧ (q:ℤ) ∣ C f

def line (f : Spin) (α : ZMod q) :=
  (f.b:ZMod q)=α*f.c ∧ (f.d:ZMod q)=α*f.a

def root (α : ZMod q) := α^4+4=0

lemma in_line [Fact q.Prime] {a b c d : ZMod q} (h : a*b=c*d)
    (h₁ : 4*a^4+d^4=0) (h₂ : 4*c^4+b^4=0) (hn : a≠0 ∨ c≠0) :
    ∃ α : ZMod q, root α ∧ b=α*c ∧ d=α*a := by
  rcases hn with ha|hc
  · refine ⟨d/a,?_,?_,(div_mul_cancel₀ _ ha).symm⟩
    · unfold root
      field_simp
      linear_combination h₁
    field_simp
    linear_combination h
  refine ⟨b/c,?_,(div_mul_cancel₀ _ hc).symm,?_⟩
  · unfold root
    field_simp
    linear_combination h₂
  field_simp
  linear_combination -h

lemma entries [Fact q.Prime] (hb : bad q f) :
    (f.a:ZMod q)*f.b=(f.c:ZMod q)*f.d ∧ 4*(f.a:ZMod q)^4+(f.d:ZMod q)^4=0 ∧
    4*(f.c:ZMod q)^4+(f.b:ZMod q)^4=0 := by
  obtain ⟨hm,ha,hc⟩ := hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm ha hc
  rw [A] at ha
  rw [C] at hc
  push_cast at ha hc
  simp only [hm,zero_pow (by decide : 2≠0),mul_zero,zero_add] at ha hc
  unfold pivot at hm
  push_cast at hm
  exact ⟨sub_eq_zero.mp hm,ha,hc⟩

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime] {α : ZMod q}

lemma imag (hq : q%4=1) : ∃ i : ZMod q, i^2= -1 := by
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega)
  exact ⟨i,by rw [sq,hi]⟩

lemma from_bad (hq : q%4=1) (hb : bad q f) : ∃ α : ZMod q, root α ∧ line f α := by
  obtain ⟨h,ha,hc⟩ := entries hb
  by_cases hn : (f.a:ZMod q)≠0 ∨ (f.c:ZMod q)≠0
  · exact in_line h ha hc hn
  push Not at hn
  simp [hn.1,hn.2] at ha hc
  obtain ⟨i,hi⟩ := imag hq
  refine ⟨1+i,?_,by simp [line,hn.1,hn.2,ha,hc]⟩
  unfold root
  linear_combination (i^2+4*i+5)*hi

lemma root_cases (hr : root α) :
    (α-1)^2= -1 ∨ (α+1)^2= -1 := by
  have h : ((α-1)^2+1)*((α+1)^2+1)=0 := by
    unfold root at hr
    linear_combination hr
  rcases mul_eq_zero.mp h with h|h
  · left;linear_combination h
  right;linear_combination h

lemma roots {i : ZMod q} (hi : i^2= -1) (hr : root α) :
    α ∈ ({1+i,1-i,-1+i,-1-i}:Finset (ZMod q)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases root_cases hr with h|h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hi.symm) with h|h
    · left; linear_combination h
    right; left; linear_combination h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hi.symm) with h|h
  · right; right; left; linear_combination h
  right; right; right; linear_combination h

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

def res (v : Point) :=
  ((v.w-v.t)^2+(v.z-v.t)^2)*((v.w+v.t)^2+(v.z+v.t)^2)

lemma res_pos (hq : v.Q=0) (hx : 0<v.x*v.y) : 0<res v := by
  unfold res
  unfold Q at hq
  apply mul_pos
  · nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w-2*v.t)]
  nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w+2*v.t)]

variable [Fact q.Prime] {α : ZMod q}

lemma constraint (h : f.Produces g v) (hl : line f α) :
    2*(v.w:ZMod q)-2*α*v.t+α^2*v.z=0 := by
  have ho : (f.omegaPair g : ZMod q)=0 := by rw [h.1];simp
  have hw : (f.W g : ZMod q)=2*(v.w:ZMod q) := by rw [h.2.2.2.2.1];push_cast;rfl
  rw [← hw,← h.2.2.2.2.2,← h.2.2.2.1]
  unfold omegaPair at ho
  unfold W T Z
  push_cast at ho ⊢
  rw [hl.1,hl.2] at ho ⊢
  linear_combination -α*ho

lemma res_div (hq : q%4=1) (h : f.Produces g v) (hb : bad q f) :
    (q:ℤ) ∣ res v := by
  obtain ⟨α,hr,hl⟩ := from_bad hq hb
  have he := constraint h hl
  have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,res]
  push_cast
  rcases root_cases hr with hi|hi
  · apply mul_eq_zero_of_left
    have hu : (v.w:ZMod q)-v.t= -(α-1)*(v.z-v.t) := by
      apply mul_left_cancel₀ h₂
      linear_combination he-(v.z:ZMod q)*hi
    rw [hu,mul_pow,neg_sq,hi];ring
  apply mul_eq_zero_of_right
  have hu : (v.w:ZMod q)+v.t=(α+1)*(v.z+v.t) := by
    apply mul_left_cancel₀ h₂
    linear_combination he-(v.z:ZMod q)*hi
  rw [hu,mul_pow,hi];ring

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime] {α : ZMod q}

lemma collision {a b c d : ZMod q} (hne : (k:ZMod q)≠j)
    (h₁ : (k:ZMod q)*a-b=α*((k:ZMod q)*c-d))
    (h₂ : (j:ZMod q)*a-b=α*((j:ZMod q)*c-d)) :
    a=α*c ∧ b=α*d := by
  have he : a=α*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination (k:ZMod q)*he-h₁⟩

lemma twice (hne : (k:ZMod q)≠j) (hl : line (f.addMul g k (-1)) α)
    (hl' : line (f.addMul g j (-1)) α) : line f α ∧ line g α := by
  unfold line at *
  simp only [addMul,neg_one_mul,← sub_eq_add_neg,Int.cast_sub,Int.cast_mul] at hl hl'
  obtain ⟨a,b⟩ := collision hne hl.1 hl'.1
  obtain ⟨c,d⟩ := collision hne hl.2 hl'.2
  exact ⟨⟨a,c⟩,⟨b,d⟩⟩

lemma vanishing (hq : q%4=1) (h : f.Produces g v) (hr : root α)
    (ha : line f α) (hb : line g α) :
    (v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0 := by
  have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
  have hx : (v.x:ZMod q)=0 := by rw [← h.2.1,X];push_cast;rw [ha.1,hb.1];ring
  have hy : (v.y:ZMod q)=0 := by rw [← h.2.2.1,Y];push_cast;rw [ha.2,hb.2];ring
  have hw : 2*(v.w:ZMod q)=α^2*v.z := by
    rw [← Int.cast_ofNat (R:=ZMod q) (n:=2),← Int.cast_mul,← h.2.2.2.2.1,← h.2.2.2.1,W,Z]
    push_cast
    rw [ha.1,ha.2,hb.1,hb.2];ring
  refine ⟨hx,hy,?_⟩
  rw [N];push_cast;rw [hx,hy]
  apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
  unfold root at hr
  linear_combination (2*(v.w:ZMod q)+α^2*v.z)*hw+(v.z:ZMod q)^2*hr

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime]

lemma card4 (i : ZMod q) :
    ({1+i,1-i,-1+i,-1-i} : Finset (ZMod q)).card≤4 := by
  calc
    _ ≤ ({1-i,-1+i,-1-i} : Finset (ZMod q)).card+1 := Finset.card_insert_le _ _
    _ ≤ ({-1+i,-1-i} : Finset (ZMod q)).card+1+1 := by
      gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({-1-i} : Finset (ZMod q)).card+1+1+1 := by
      gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

lemma choice (hq : q%4=1) (h : f.Produces g v)
    (hn : ¬ ((v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0)) :
    ∃ k : ℕ, ¬bad q (f.addMul g k (-1)) := by
  classical
  by_contra! he
  choose t ht hl using fun k => from_bad hq (he k)
  obtain ⟨i,hi⟩ := imag hq
  have hc : ({1+i,1-i,-1+i,-1-i} : Finset (ZMod q)).card<(Finset.univ : Finset (ZMod q)).card := by
    have := (Fact.out : q.Prime).two_le
    rw [Finset.card_univ,ZMod.card]
    exact lt_of_le_of_lt (card4 i) (by omega)
  obtain ⟨a,_,b,_,hab,ht'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=fun a : ZMod q => t a.val) (fun a _ => roots hi (ht a.val))
  have hn' : ((a.val:ℤ):ZMod q)≠((b.val:ℤ):ZMod q) := by simpa using hab
  have ha := hl a.val
  change t a.val=t b.val at ht'
  rw [ht'] at ha
  obtain ⟨h₁,h₂⟩ := twice hn' ha (hl b.val)
  exact hn (vanishing hq h (ht b.val) h₁ h₂)

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma large (a m b : ℤ) (hm : 0 < m) :
    ∃ c : ℤ, b<c ∧ m ∣ c-a := by
  let k := |b-a|+1
  have hk : 0<k := by unfold k;positivity
  refine ⟨a+m*k,?_,k,by ring⟩
  have : b-a<k := by unfold k;linarith [le_abs_self (b-a)]
  nlinarith

lemma round_sqrt {x y c m : ℤ} (a : ℤ) (hx : 0<x) (hy : 0<y) (hm : 0 < m)
    (hc : x*m≤c) :
    ∃ u : ℤ, m ∣ u-a ∧ 0≤u ∧ x*u^2≤y*c^2 ∧ y*c^2<x*(u+m)^2 := by
  let N := (x*y*c^2).toNat
  let r : ℤ := N.sqrt
  have hn : (N:ℤ)=x*y*c^2 := Int.toNat_of_nonneg (by positivity)
  have h₁ : r^2≤x*y*c^2 := by
    rw [← hn];unfold r;exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
  have h₂ : x*y*c^2<(r+1)^2 := by
    rw [← hn];unfold r;exact_mod_cast Nat.lt_succ_sqrt' N
  let k := (r-x*a)/(x*m)
  have ht : 0<x*m := by positivity
  have hrem : (r-x*a)%(x*m)+x*m*k=r-x*a := Int.emod_add_mul_ediv _ _
  have ha : x*(a+m*k)≤r := by
    linarith [Int.emod_nonneg (r-x*a) ht.ne']
  have hb : r+1≤x*((a+m*k)+m) := by
    linarith [Int.emod_lt_of_pos (r-x*a) ht]
  let u := a+m*k
  have hr : 0≤r := Int.natCast_nonneg _
  have h₃ : c^2≤x*y*c^2 := by
    nlinarith [mul_nonneg (show 0≤x*y-1 by nlinarith) (sq_nonneg c)]
  have hh : c≤r := by
    by_contra! he
    nlinarith [show r+1≤c by omega]
  have hu : 0≤u := by
    apply nonneg_of_mul_nonneg_right _ hx
    unfold u
    linarith
  refine ⟨u,⟨k,by unfold u;ring⟩,hu,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hx
    have ht' := (pow_le_pow_left₀ (mul_nonneg hx.le hu) ha 2).trans h₁
    unfold u at *
    linarith
  apply lt_of_mul_lt_mul_left _ hx.le
  have ht' := h₂.trans_le (pow_le_pow_left₀ (by omega) hb 2)
  unfold u
  linarith

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma extend (h : f.Produces g v) {a b i j : ℤ} (he : i*a+j*b=1) :
    (f.addMul g a b).Produces (f.addMul g (-j) i) v := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Produces,addMul,← hx,← hy,← hz,← hw,← ht,omegaPair,X,Y,Z,W,T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold omegaPair at ho;linear_combination (i*a+j*b)*ho
  · linear_combination (f.b*g.c-f.c*g.b)*he
  · linear_combination (f.a*g.d-f.d*g.a)*he
  · linear_combination (f.c*g.a-f.a*g.c)*he
  · linear_combination (f.b*g.d-f.d*g.b)*he
  linear_combination (f.c*g.d-f.d*g.c)*he

lemma mix (h : f.Produces g v) (r i j : ℤ) :
    ∃ a b : ℤ, r ∣ a-1 ∧ r ∣ b ∧
      (f.addMul g a b).a=f.a+r*v.z*i ∧ (f.addMul g a b).c=f.c+r*v.z*j := by
  refine ⟨1+r*(-g.c*i+g.a*j),r*(f.c*i-f.a*j),⟨-g.c*i+g.a*j,by ring⟩,
    dvd_mul_right _ _,?_⟩
  rw [← h.2.2.2.1]
  simp only [addMul,Z]
  constructor <;> ring

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

open Clifford

lemma bad_scale (h : bad q f) (d : ℤ) : bad q (Clifford.scale d f) := by
  have ha : A (Clifford.scale d f)=d^4*A f := by unfold A pivot Clifford.scale;dsimp;ring
  have hc : C (Clifford.scale d f)=d^4*C f := by unfold C pivot Clifford.scale;dsimp;ring
  have hm : pivot (Clifford.scale d f)=d^2*pivot f := by unfold pivot Clifford.scale;dsimp;ring
  rw [bad,ha,hc,hm]
  exact ⟨dvd_mul_of_dvd_right h.1 _,dvd_mul_of_dvd_right h.2.1 _,
    dvd_mul_of_dvd_right h.2.2 _⟩

lemma bad_mix {a b : ℤ} (ha : (q:ℤ) ∣ a-1) (hb : (q:ℤ) ∣ b) :
    bad q (f.addMul g a b) ↔ bad q f := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  push_cast at ha
  have he := sub_eq_zero.mp ha
  simp only [bad,← ZMod.intCast_zmod_eq_zero_iff_dvd,A,C,pivot,addMul]
  push_cast
  simp [he,hb]

lemma normalize (h : f.Produces g v) (r s : ℤ) :
    ∃ u t : Spin, u.Produces t v ∧ ∃ d : ℤ, f.addMul g r s=Clifford.scale d u := by
  obtain ⟨d,a,b,i,j,rfl,rfl,he⟩ := splitPair r s
  refine ⟨_,_,extend h he,d,?_⟩
  simp only [addMul,Clifford.scale,Spin.mk.injEq]
  and_intros <;> ring

lemma shrink {x y B : ℤ} (h : B*|Sector.left (Clifford.scale k f) x y|<(Clifford.scale k f).c^2) :
    B*|Sector.left f x y|<f.c^2 := by
  have he : Sector.left (Clifford.scale k f) x y=k^2*Sector.left f x y := by unfold Sector.left Clifford.scale;dsimp;ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg k),mul_left_comm] at h
  change _<(k*f.c)^2 at h
  rw [mul_pow] at h
  exact lt_of_mul_lt_mul_left h (sq_nonneg k)

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma sign_of_wide {x y : ℤ} (hw : n*|pivot f|<f.c^2)
    (he : cost f x y=4*pivot f^2*n) : 0≤x*y := by
  by_contra! hxy
  have hl : f.c^2≤|Sector.left f x y| := by
    unfold Sector.left
    rcases mul_neg_iff.mp hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · apply le_trans _ (neg_le_abs _)
      nlinarith [mul_nonneg (sq_nonneg f.c) (show 0≤ -y-1 by omega),
        mul_nonneg (sq_nonneg f.a) hx.le]
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg (sq_nonneg f.c) (show 0≤y-1 by omega),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg f.a) hx.le]
  have ht := pow_lt_pow_left₀ (hw.trans_le hl) (by positivity) (by decide : 2≠0)
  rw [mul_pow,sq_abs,sq_abs] at ht
  have hnn : (n:ℤ)≤(n:ℤ)^2 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    nlinarith [show (1:ℤ)≤n by omega]
  unfold cost at he
  nlinarith [mul_le_mul_of_nonneg_right hnn (sq_nonneg (pivot f)),
    mul_nonneg (sq_nonneg (pivot f)) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg (Sector.right f x y)]

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable {a b c d x y : ZMod q} [Fact q.Prime]

lemma polar_one (h₂ : (2:ZMod q)≠0) (h₀ : d^2*y-b^2*x=0)
    (h₁ : (c-d)^2*y-(a-b)^2*x=0)
    (h₂' : (2*c-d)^2*y-(2*a-b)^2*x=0) :
    c^2*y-a^2*x=0 ∧ c*d*y-a*b*x=0 := by
  have he : c^2*y-a^2*x=0 := by
    apply mul_left_cancel₀ h₂
    linear_combination h₂'-2*h₁+h₀
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ h₂
  linear_combination he+h₀-h₁

lemma polar_two (h₂ : (2:ZMod q)≠0) (hz : c*b-a*d≠0) (h₀ : d^2*y-b^2*x=0)
    (h₁ : (c-d)^2*y-(a-b)^2*x=0)
    (h₂' : (2*c-d)^2*y-(2*a-b)^2*x=0) : x=0 ∧ y=0 := by
  obtain ⟨he,hh⟩ := polar_one h₂ h₀ h₁ h₂'
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    linear_combination -c^2*h₀+2*c*d*hh-d^2*he
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination a^2*h₀-2*a*b*hh+b^2*he

lemma unit_z (hn : v.N=n) (hs : Squarefree n)
    (hx : (v.x:ZMod q)=0) (hy : (v.y:ZMod q)=0) (h : (v.N:ZMod q)=0) :
    (v.z:ZMod q)≠0 := by
  intro hz
  have hw : (v.w:ZMod q)=0 := by
    rw [N] at h
    push_cast at h
    simpa [hx,hy,hz] using h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz hw
  have hd : (q:ℤ)^2 ∣ (n:ℤ) := by
    rw [← hn,N]
    exact dvd_add (dvd_add (dvd_add (pow_dvd_pow_of_dvd hx 2)
      (pow_dvd_pow_of_dvd hy 2)) (pow_dvd_pow_of_dvd hz 2)) (pow_dvd_pow_of_dvd hw 2)
  have hd' : q^2 ∣ n := by exact_mod_cast hd
  exact (Fact.out : q.Prime).not_isUnit (hs q (by rwa [← sq]))

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

def obstruction (q : ℕ) (f : Spin) (x y : ℤ) :=
  bad q f ∧ (q:ℤ) ∣ Sector.left f x y

lemma local_test [Fact q.Prime] (hq : q%4=1) (h : f.Produces g v) (hn : v.N=n)
    (hs : Squarefree n) (hxy : i*x+j*y=1) :
    ∃ k : ℕ, ¬obstruction q (f.addMul g k (-1)) x y := by
  by_cases h' : (v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0
  · have hz := unit_z hn hs h'.1 h'.2.1 h'.2.2
    rw [← h.2.2.2.1,Z] at hz
    push_cast at hz
    by_contra! he
    have ht (k : ℕ) : ((k:ZMod q)*f.c-g.c)^2*y-((k:ZMod q)*f.a-g.a)^2*x=0 := by
      have hd := (he k).2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Sector.left] at hd
      simpa [addMul,sub_eq_add_neg] using hd
    have h₀ : (g.c:ZMod q)^2*y-(g.a:ZMod q)^2*x=0 := by simpa using ht 0
    have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
    obtain ⟨hx,hy⟩ := polar_two h₂ hz h₀ (by simpa using ht 1) (by simpa using ht 2)
    have heq := congrArg (fun t : ℤ => (t:ZMod q)) hxy
    simp [hx,hy] at heq
  obtain ⟨k,hk⟩ := choice hq h h'
  exact ⟨k,fun he => hk he.1⟩

lemma test_congr {a b : ℕ} (he : a ≡ b [MOD q]) :
    obstruction q (f.addMul g a (-1)) x y ↔ obstruction q (f.addMul g b (-1)) x y := by
  have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simp only [obstruction,bad,A,C,pivot,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Sector.left,addMul]
  push_cast
  rw [hq]

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

lemma crt_test (h : f.Produces g v) (hn : v.N=n) (hs : Squarefree n) (hxy : i*x+j*y=1) (hr : 0<res v) :
    ∃ k : ℕ, ∀ q : ℕ, q.Prime → q%4=1 → ¬obstruction q (f.addMul g k (-1)) x y := by
  classical
  have hh (q : ℕ) : ∃ k : ℕ, q.Prime → q%4=1 → ¬obstruction q (f.addMul g k (-1)) x y := by
    by_cases he : q.Prime ∧ q%4=1
    · have : Fact q.Prime := ⟨he.1⟩
      obtain ⟨k,hk⟩ := local_test he.2 h hn hs hxy
      exact ⟨k,fun _ _ => hk⟩
    exact ⟨0,fun hp hq => (he ⟨hp,hq⟩).elim⟩
  choose a ha using hh
  let s := (res v).natAbs.primeFactors
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id s
    (fun _ hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)
    (fun _ hi _ hj => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr)
  refine ⟨k,?_⟩
  intro q hp hq hb
  have : Fact q.Prime := ⟨hp⟩
  have hd := res_div hq (changeBasis h (k:ℤ)) hb.1
  have hmem : q∈s := Nat.mem_primeFactors.mpr ⟨hp,by
    simpa using (Int.natAbs_dvd_natAbs.mpr hd),by omega⟩
  exact ha q hp hq ((test_congr (hk q hmem)).mp hb)

lemma test_scale (h : obstruction q f x y) (d : ℤ) :
    obstruction q (Clifford.scale d f) x y := by
  refine ⟨bad_scale h.1 d,?_⟩
  have he : Sector.left (Clifford.scale d f) x y=d^2*Sector.left f x y := by
    unfold Sector.left Clifford.scale;dsimp;ring
  rw [he]
  exact dvd_mul_of_dvd_right h.2 _

lemma test_mix {a b : ℤ} (ha : (q:ℤ) ∣ a-1) (hb : (q:ℤ) ∣ b) :
    obstruction q (f.addMul g a b) x y → obstruction q f x y := by
  rintro ⟨hh,ht⟩
  refine ⟨(bad_mix ha hb).mp hh,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb ht ⊢
  push_cast at ha
  have he := sub_eq_zero.mp ha
  simpa [Sector.left,addMul,he,hb] using ht

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

lemma smaller_allowed {d e M D : ℤ} (hf : f.Contains v) (hm : pivot f≠0)
    (hx : v.x=d*x) (hy : v.y=d*y) (hM : pivot f=D*M) (hd : d=D*e)
    (he : i*M+j*e=1)
    (ha : ∀ q : ℕ, q.Prime → q%4=1 → ¬obstruction q f x y) :
    allowed (A f) (C f) M.natAbs := by
  have hz := (coords (kernel hf.choose_spec)).1
  have hD : D≠0 := by intro h;rw [h,zero_mul] at hM;exact hm hM
  have hu : M*v.z=e*Sector.left f x y := by
    apply mul_left_cancel₀ hD
    rw [hx,hy,hd,hM,Sector.left] at hz
    unfold Sector.left
    linear_combination hz
  intro q hp hdiv hA hC hq
  have hd' : (q:ℤ) ∣ M := Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)
  apply ha q hp hq
  refine ⟨⟨by rw [hM];exact dvd_mul_of_dvd_right hd' _,hA,hC⟩,hd'.trans ?_⟩
  exact ⟨i*Sector.left f x y+j*v.z,by linear_combination -j*hu-Sector.left f x y*he⟩

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma cost_scale (f : Spin) (d x y : ℤ) :
    cost f (d*x) (d*y)=d^2*cost f x y := by
  rw [form,form]
  ring

lemma cancel_cost {d M : ℤ} (hM : pivot f=d*M) (hm : pivot f≠0) :
    cost f (d*x) (d*y)=4*pivot f^2*n ↔ cost f x y=4*M^2*n := by
  have hd : d≠0 := left_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  rw [cost_scale,hM,show 4*(d*M)^2*(n:ℤ)=d^2*(4*M^2*n) by ring,
    mul_right_inj' (pow_ne_zero 2 hd)]

lemma get_left {M : ℤ} (hf : M≠0) (ha : M ∣ A f*left f x y)
    (hb : M ∣ C f*left f x y)
    (hd : (2*M)^2 ∣ (2*left f x y)^2+right f x y^2)
    (h : allowed (A f) (C f) M.natAbs) : M ∣ left f x y := by
  have h' : allowed (A f) (C f) (2*M).natAbs := by
    intro q hq hd ha hb
    rw [Int.natAbs_mul] at hd
    rcases hq.dvd_mul.mp hd with hh|hh
    · have : q≤2 := Nat.le_of_dvd (by decide : (0:ℕ)<2) hh
      have := hq.two_le
      omega
    exact h q hq hh ha hb
  have h₂ : (2:ℤ)*M≠0 := by positivity
  have hc := component (Int.natAbs_pos.mpr h₂) h' (x:=2*left f x y) (y:=right f x y)
  simp only [Int.natCast_natAbs,abs_dvd,sq_abs] at hc
  rw [← mul_dvd_mul_iff_left (show (2:ℤ)≠0 by decide)]
  apply hc
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ ha
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ hb
  exact hd

lemma fits_smaller {d M : ℤ} (hM : pivot f=d*M) (hm : pivot f≠0)
    (hw : n*|pivot f|<f.c^2) (h : allowed (A f) (C f) M.natAbs)
    (he : cost f x y=4*M^2*n) : Fits n f (d*x) (d*y) := by
  have he' := (cancel_cost hM hm).mpr he
  refine fits_left hm (Avoid.sign_of_wide hw he') ?_ he'
  have hd : d≠0 := left_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  have hf : M≠0 := right_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  have hl : left f (d*x) (d*y)=d*left f x y := by unfold left;ring
  obtain ⟨ha,hb⟩ := divisibility he'
  rw [hM,hl,mul_left_comm,mul_dvd_mul_iff_left hd] at ha hb
  rw [hM,hl,mul_dvd_mul_iff_left hd]
  apply get_left hf ha hb _ h
  unfold cost at he
  rw [hM] at he
  exact ⟨(n:ℤ)-d^2*(x^2+y^2),by linear_combination he⟩

end FourSquareRefinement.Sector

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

def pureTest (n : ℕ) :=
  ∃ (f : Spin) (M x y : ℤ), M ∣ pivot f ∧ pivot f≠0 ∧ n*|pivot f|<f.c^2 ∧
    allowed (A f) (C f) M.natAbs ∧ A f*x^2+2*B f*x*y+C f*y^2=4*M^2*n

theorem pureTest.good (h : pureTest n) : Good n := by
  obtain ⟨f,M,x,y,⟨d,hd⟩,hm,hw,ha,he⟩ := h
  rw [mul_comm] at hd
  rw [← form] at he
  exact (fits_smaller hd hm hw ha he).good

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_pos {x y m B : ℤ} (a c : ℤ) (hx : 0<x) (hy : 0<y) (hm : 0 < m)
    (hb : 0≤B) :
    ∃ t u : ℤ, m ∣ t-c ∧ m ∣ u-a ∧ y*t^2<x*u^2 ∧ B*|y*t^2-x*u^2|<t^2 := by
  obtain ⟨t,ht,hd⟩ := large c m (x*m+B*(x*m*(2*y+1))) hm
  have hm' : m≤x*m := by nlinarith
  have htm : x*m≤t := by linarith [show 0≤B*(x*m*(2*y+1)) by positivity]
  have hp : 0<t := by omega
  obtain ⟨u,he,hu,h₁,h₂⟩ := round_sqrt a hx hy hm htm
  have hu' : u≤y*t := by
    have hu₂ : u^2≤y*t^2 := by nlinarith [mul_nonneg (show 0≤x-1 by omega) (sq_nonneg u)]
    have : u^2≤(y*t)^2 := by
      nlinarith [mul_nonneg (show 0≤y^2-y by nlinarith) (sq_nonneg t)]
    nlinarith [show 0<y*t by positivity]
  refine ⟨t,u+m,hd,?_,h₂,?_⟩
  · rw [show u+m-a=u-a+m by ring];exact dvd_add he (dvd_refl _)
  rw [abs_of_neg (sub_neg.mpr h₂)]
  calc B* -(y*t^2-x*(u+m)^2)
    _ ≤ B*(x*m*(2*u+m)) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ ≤ B*(x*m*((2*y+1)*t)) := by gcongr;linarith
    _ = B*(x*m*(2*y+1))*t := by ring
    _ < t^2 := by rw [sq];gcongr;linarith [show 0<x*m by positivity]

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_close {x y M B : ℤ} (a c : ℤ) (hx : 0<x) (hy : 0≤y)
    (hm : M≠0) (hb : 0≤B) :
    ∃ t u : ℤ, M ∣ t-c ∧ M ∣ u-a ∧ y*t^2<x*u^2 ∧ B*|y*t^2-x*u^2|<t^2 := by
  have h := abs_pos.mpr hm
  rcases hy.eq_or_lt with rfl|hy
  · obtain ⟨u,hu,ha⟩ := large a _ 0 h
    obtain ⟨t,ht,hc⟩ := large c _ (B*(x*u^2)) h
    rw [abs_dvd] at ha hc
    refine ⟨t,u,hc,ha,?_,?_⟩
    · rw [zero_mul]; positivity
    rw [zero_mul,zero_sub,abs_neg,abs_of_pos (by positivity : 0<x*u^2)]
    have h₁ : 0<t := lt_of_le_of_lt (by positivity) ht
    nlinarith
  simpa only [abs_dvd] using strict_pos a c hx hy h hb

lemma res_strict (hq : v.Q=0) (hx : 0≤v.x*v.y) (hz : v.z≠0) : 0<res v := by
  unfold res
  unfold Q at hq
  apply mul_pos
  · nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w-2*v.t),
      sq_pos_of_ne_zero hz,sq_nonneg (v.z-2*v.t)]
  nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w+2*v.t),
    sq_pos_of_ne_zero hz,sq_nonneg (v.z+2*v.t)]

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_wide (x y : ℤ) (h : f.Produces g v) (hx : 0<v.x) (hy : 0≤v.y) (hz : v.z≠0)
    (R D : ℤ) (hr : R≠0) (hd : 0≤D) :
    ∃ u t : Spin, u.Produces t v ∧ pivot u≠0 ∧ D*|pivot u|<u.c^2 ∧
      ∀ q : ℕ, (q:ℤ) ∣ R → obstruction q u x y → obstruction q f x y := by
  obtain ⟨c,a,⟨j,hj⟩,⟨i,hi⟩,hne,he⟩ := strict_close f.a f.c hx hy (mul_ne_zero hr hz) hd
  obtain ⟨r,s,hr',hs',ha,hc⟩ := mix h R i j
  rw [← hi,show f.a+(a-f.a)=a by ring] at ha
  rw [← hj,show f.c+(c-f.c)=c by ring] at hc
  obtain ⟨u,t,hu,d,heq⟩ := normalize h r s
  refine ⟨u,t,hu,?_,?_,?_⟩
  · intro hm
    have ht := (coords (kernel hu)).1
    rw [hm,zero_mul] at ht
    have hl : Sector.left (Clifford.scale d u) v.x v.y=0 := by
      rw [show Sector.left (Clifford.scale d u) v.x v.y=d^2*Sector.left u v.x v.y by
        unfold Sector.left Clifford.scale;dsimp;ring,← ht,mul_zero]
    rw [← heq,Sector.left,ha,hc] at hl
    linarith
  · have hh : D*|Sector.left (Clifford.scale d u) v.x v.y|<(Clifford.scale d u).c^2 := by
      rw [← heq,Sector.left,ha,hc,mul_comm _ v.y,mul_comm _ v.x]
      exact he
    have hw := shrink hh
    rw [← (coords (kernel hu)).1,abs_mul] at hw
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hd) hw
    have h₁ : 1≤|v.z| := by have := abs_pos.mpr hz;omega
    exact le_mul_of_one_le_right (abs_nonneg _) h₁
  intro q hd' hb
  have hb' := test_scale hb d
  rw [← heq] at hb'
  exact (test_mix (hd'.trans hr') (hd'.trans hs')) hb'

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

theorem of_strict (hn : v.N=n) (hs : Squarefree n) (hq : v.Q=0)
    (hx : 0<v.x) (hy : 0≤v.y) (hz : v.z≠0) : pureTest n := by
  obtain ⟨d,x,y,i,j,h₁,h₂,h₃⟩ := splitPair v.x v.y
  obtain ⟨a,b,h⟩ := decompose v hq
  have hh := mul_nonneg hx.le hy
  have hr := res_strict hq hh hz
  obtain ⟨k,hk⟩ := crt_test h hn hs h₃ hr
  obtain ⟨f,t,hu,hm,hw,hf'⟩ := strict_wide x y (changeBasis h k) hx hy hz _ n hr.ne' (by omega)
  have hf : f.Contains v := ⟨t,hu⟩
  have ha (q : ℕ) (hp : q.Prime) (hq' : q%4=1) : ¬obstruction q f x y := by
    intro hb
    have : Fact q.Prime := ⟨hp⟩
    exact hk q hp hq' (hf' q (res_div hq' hu hb.1) hb)
  obtain ⟨D,M,e,u,t,hM,hd,he⟩ := splitPair (pivot f) d
  refine ⟨f,M,e*x,e*y,⟨D,hM.trans (mul_comm _ _)⟩,hm,hw,
    smaller_allowed hf hm h₁ h₂ hM hd he ha,?_⟩
  rw [← form,← cancel_cost hM hm,← mul_assoc,← mul_assoc D e,← hd,← h₁,← h₂]
  exact (fits_of hf hm hh hn).value

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma nonsq (hn : 1<n) (hs : Squarefree n) (x : ℤ) : (n:ℤ)≠x^2 := by
  intro he
  have ht : n=x.natAbs^2 := by exact_mod_cast (show (n:ℤ)=(x.natAbs:ℤ)^2 by simpa)
  have hd := hs x.natAbs (by rw [← sq,← ht])
  have hu := Nat.isUnit_iff.mp hd
  rw [hu] at ht;norm_num at ht;omega

theorem all_iff (hn : 1<n) (hs : Squarefree n) : Good n ↔ pureTest n := by
  refine ⟨?_,pureTest.good⟩
  rintro ⟨x,y,z,w,hxy,hw,he,t,ht⟩
  rcases Nat.eq_zero_or_pos z with hz|hz
  · have hw' : w=0 := by have := le_abs_self w; have := neg_le_abs w; omega
    rw [hz,hw'] at he
    simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),add_zero] at he
    have hx : x≠0 := by
      intro h
      apply nonsq hn hs y
      simpa [h] using he
    apply of_strict (v:=⟨y,0,x,0,0⟩) _ hs
    · simp [Q]
    · change 0<(y:ℤ);omega
    · exact le_refl _
    · change (x:ℤ)≠0;omega
    simp [N,he,add_comm]
  rcases Nat.eq_zero_or_pos y with hy|hy
  · have hx : x=0 := by omega
    simp [hx,hy] at he
    have hw' : w≠0 := by
      intro h
      apply nonsq hn hs z
      simpa [h] using he
    apply of_strict (v:=⟨z,0,w,0,0⟩) _ hs
    · simp [Q]
    · exact (show 0<(z:ℤ) by omega)
    · exact le_refl _
    · exact hw'
    simpa [N] using he.symm
  apply of_strict (v:=⟨y,x,z,w,t⟩) _ hs
  · simp only [Q]
    rw [mul_comm (y:ℤ),ht,sq,sub_self]
  · exact (by omega : 0<(y:ℤ))
  · exact Nat.cast_nonneg _
  · exact (by omega : (z:ℤ)≠0)
  simp only [N,he]
  ring

end FourSquareRefinement.Avoid

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def form (a b c x y : ℤ) := a*x^2+2*b*x*y+c*y^2

def step (a b : ℤ) := (2*b+a)/(2*a)
def mid (a b : ℤ) := b-a*step a b
def last (a b c : ℤ) := c-2*b*step a b+a*(step a b)^2

def first (a b c : ℤ) : ℤ :=
  let s := last a b c
  if _h : 0<s ∧ s<a then first s (mid a b) a else a
termination_by a.toNat
decreasing_by omega

lemma middle (ha : 0<a) : -a≤2*mid a b ∧ 2*mid a b≤a := by
  have hp : 0<2*a := by omega
  have hh : (2*b+a)%(2*a)+2*a*step a b=2*b+a := Int.emod_add_mul_ediv _ _
  unfold mid
  constructor <;> linarith [Int.emod_nonneg (2*b+a) hp.ne',Int.emod_lt_of_pos (2*b+a) hp]

lemma stable (a b c : ℤ) : last a b c*a-mid a b^2=a*c-b^2 := by
  unfold last mid
  ring

lemma rotate (a b c x y : ℤ) :
    form (last a b c) (mid a b) a y (x+step a b*y)=form a b c x y := by
  unfold form last mid
  ring

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

lemma sq_one (h : x≠0) : 1≤x^2 := by have := sq_pos_of_ne_zero h;omega

lemma bounded (hb : -a≤2*b ∧ 2*b≤a) (hc : a≤c) (ha : 0<a) (ht : 0<form a b c x y) :
    a≤form a b c x y := by
  unfold form at *
  by_cases hx : x=0
  · have hy : y≠0 := by intro h;rw [h,hx] at ht;norm_num at ht
    rw [hx]; nlinarith only [hc,mul_nonneg (ha.le.trans hc) (sub_nonneg.mpr (sq_one hy))]
  by_cases hy : y=0
  · rw [hy]; nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (sq_one hx))]
  have h₁ : a*(x^2+y^2)≤2*(a*x^2+2*b*x*y+c*y^2) := by
    have he : 2*(2*(a*x^2+2*b*x*y+c*y^2)-a*(x^2+y^2)) =
        (a+2*b)*(x+y)^2+(a-2*b)*(x-y)^2+4*(c-a)*y^2 := by ring
    have : 0≤2*(2*(a*x^2+2*b*x*y+c*y^2)-a*(x^2+y^2)) := by
      rw [he]
      have hb₁ : 0≤a+2*b := by omega
      have hb₂ : 0≤a-2*b := by omega
      have hc' := sub_nonneg.mpr hc
      positivity
    omega
  nlinarith only [h₁,mul_le_mul_of_nonneg_left (add_le_add (sq_one hx) (sq_one hy)) ha.le]

lemma along (hb : -a≤2*b ∧ 2*b≤a) (hc : a≤c) (ha : 0<a) (ht : 0<form a b c x y)
    (hd : (form a b c x y)^2<a*c-b^2) : y=0 := by
  by_contra hy
  have hs := bounded hb hc ha ht
  have hl := mul_le_mul_of_nonneg_right hs ht.le
  have hn := mul_nonneg (by linarith [sq_nonneg (form a b c x y)] : 0≤a*c-b^2)
    (sub_nonneg.mpr (sq_one hy))
  have he : a*form a b c x y=(a*x+b*y)^2+(a*c-b^2)*y^2 := by unfold form;ring
  linarith only [hl,hd,hn,he,sq_nonneg (a*x+b*y)]

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

structure Result (a b c L : ℤ) : Prop where
  pos : 0<L
  witness : ∃ x y : ℤ, form a b c x y=L
  lower : ∀ x y, 0<form a b c x y → L≤form a b c x y
  small : ∀ x y, 0<form a b c x y → (form a b c x y)^2<a*c-b^2 →
    ∃ i : ℤ, form a b c x y=L*i^2

lemma Result.return_step {L : ℤ} (h : Result (last a b c) (mid a b) a L) :
    Result a b c L := by
  refine ⟨h.pos,?_,?_,?_⟩
  · obtain ⟨x,y,he⟩ := h.witness
    refine ⟨y-step a b*x,x,?_⟩
    rw [← rotate,sub_add_cancel,he]
  · intro x y ht
    rw [← rotate] at ht ⊢
    exact h.lower _ _ ht
  intro x y ht hd
  rw [← rotate] at ht hd ⊢
  exact h.small _ _ ht (by rw [stable];exact hd)

theorem algorithm (a b c : ℤ) (ha : 0<a) (hd : 0<a*c-b^2) :
    Result a b c (first a b c) := by
  have hs : 0<last a b c := by
    apply pos_of_mul_pos_left _ ha.le
    linarith only [stable a b c,hd,sq_nonneg (mid a b)]
  rw [first]
  split
  next hh =>
    exact (algorithm _ _ _ hs (by rw [stable];exact hd)).return_step
  next hh =>
    apply Result.return_step
    have hc : a≤last a b c := by omega
    refine ⟨ha,⟨0,1,by simp [form]⟩,?_,?_⟩
    · intro x y ht
      rw [show form (last a b c) (mid a b) a x y=form a (mid a b) (last a b c) y x by
        unfold form;ring] at ht ⊢
      exact bounded (middle ha) hc ha ht
    intro x y ht he
    rw [show form (last a b c) (mid a b) a x y=form a (mid a b) (last a b c) y x by
      unfold form;ring] at ht he ⊢
    rw [mul_comm (last a b c) a] at he
    have := along (middle ha) hc ha ht he
    exact ⟨y,by simp [form,this]⟩
termination_by a.toNat
decreasing_by omega

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def value (f : Spin) : ℤ := first (A f) (B f) (C f)
def test (n : ℕ) (f : Spin) : Prop :=
  pivot f≠0 ∧ (n:ℤ)*|pivot f|<f.c^2 ∧
  ∃ r : ℤ, r ∣ 2*pivot f ∧ allowed (A f) (C f) r.natAbs ∧ value f=r^2*n

lemma gap (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2) :
    (4*pivot f^2*n)^2<A f*C f-B f^2 := by
  rw [det]
  have hu := pow_lt_pow_left₀ hw (by positivity) (by decide : 2≠0)
  rw [mul_pow,sq_abs,← pow_mul] at hu
  have hk : 4*f.c^4≤f.K := by
    unfold K
    linarith [sq_nonneg (f.a*f.b-f.c*f.d),sq_nonneg (f.a*f.b+f.c*f.d),
      show 0≤4*f.a^4+f.b^4+f.d^4 by positivity]
  rw [show (4*pivot f^2*n)^2=4*pivot f^2*(4*((n:ℤ)^2*pivot f^2)) by ring]
  exact mul_lt_mul_of_pos_left (by norm_num at hu;linarith) (by positivity)

lemma test_result (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2) :
    Result (A f) (B f) (C f) (value f) := by
  exact algorithm _ _ _ (by unfold A;positivity)
    (lt_of_le_of_lt (sq_nonneg _) (gap hm hw))

lemma small_rep (hm : pivot f≠0) (hw : (n:ℤ)*|pivot f|<f.c^2)
    (hM : M ∣ pivot f) (hn : 0<n)
    (he : form (A f) (B f) (C f) x y=4*M^2*n) :
    ∃ i : ℤ, value f*i^2=4*M^2*n := by
  have hp : M≠0 := fun h => hm (by simpa [h] using hM)
  have h₁ : M^2≤pivot f^2 :=
    Int.le_of_dvd (sq_pos_of_ne_zero hm) (pow_dvd_pow_of_dvd hM 2)
  have hh : (4*M^2*n)^2≤(4*pivot f^2*n)^2 := by gcongr
  obtain ⟨i,hi⟩ := (test_result hm hw).small x y (by rw [he];positivity)
    (by rw [he];exact hh.trans_lt (gap hm hw))
  exact ⟨i,hi.symm.trans he⟩

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

lemma inherit_allowed (ha : allowed a b M.natAbs) (hr : r ∣ 2*M) : allowed a b r.natAbs := by
  intro q hq hd h₁ h₂ h₃
  have hd' := hd.trans (Int.natAbs_dvd_natAbs.mpr hr)
  rw [Int.natAbs_mul] at hd'
  rcases hq.dvd_mul.mp hd' with hh|hh
  · have : q≤2 := Nat.le_of_dvd (by decide : 0<(2:ℤ).natAbs) hh
    have := hq.two_le
    omega
  exact ha q hq hh h₁ h₂ h₃

lemma extract (hs : Squarefree n) (hn : 0<n) (hM : M≠0) (he : a*i^2=4*M^2*n) :
    ∃ r : ℤ, r ∣ 2*M ∧ a=r^2*n := by
  have hi : i≠0 := by
    intro h
    have hh : 0<a*i^2 := by rw [he];positivity
    rw [h] at hh;norm_num at hh
  have hd : (i.natAbs:ℤ)^2*n ∣ (2*M*n)^2 := by
    rw [Int.natCast_natAbs,sq_abs]
    exact ⟨a,by linear_combination -(n:ℤ)*he⟩
  have hu := divideSquare hs (Int.natAbs_pos.mpr hi) hd
  rw [mul_dvd_mul_iff_right (by positivity : (n:ℤ)≠0),Int.natCast_natAbs,abs_dvd] at hu
  obtain ⟨r,hr⟩ := hu
  refine ⟨r,⟨i,hr.trans (mul_comm _ _)⟩,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hi)
  linear_combination he+(n:ℤ)*(2*M+i*r)*hr

theorem of_pure (hs : Squarefree n) (hn : 0<n) (h : Avoid.pureTest n) :
    ∃ f, test n f := by
  obtain ⟨f,M,x,y,hM,hm,hw,ha,he⟩ := h
  obtain ⟨i,hi⟩ := small_rep (x:=x) (y:=y) hm hw hM hn he
  have hp : M≠0 := fun h => hm (by simpa [h] using hM)
  obtain ⟨r,hr,hh⟩ := extract hs hn hp hi
  exact ⟨f,hm,hw,r,hr.trans (mul_dvd_mul_left _ hM),inherit_allowed ha hr,hh⟩

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

theorem test.good (h : test n f) : Good n := by
  obtain ⟨hm,hw,r,⟨d,hd⟩,ha,he⟩ := h
  obtain ⟨x,y,hx⟩ := (test_result hm hw).witness
  rw [he] at hx
  unfold form at hx
  apply Avoid.pureTest.good
  have hp : Prime (2:ℤ) := by norm_num
  rcases hp.dvd_mul.mp (show (2:ℤ) ∣ r*d from ⟨_,hd.symm⟩) with ⟨M,hM⟩|⟨k,hk⟩
  · have h₁ : M ∣ pivot f := ⟨d,by rw [hM,mul_assoc] at hd;exact mul_left_cancel₀ hp.ne_zero hd⟩
    refine ⟨f,M,x,y,h₁,hm,hw,inherit_allowed ha ⟨4,by rw [hM]; ring⟩,?_⟩
    rw [hx,hM];ring
  have h₁ : r ∣ pivot f := by
    rw [hk,mul_left_comm] at hd
    exact ⟨k,mul_left_cancel₀ hp.ne_zero hd⟩
  exact ⟨f,r,2*x,2*y,h₁,hm,hw,ha,by linear_combination 4*hx⟩

theorem iff_test (hs : Squarefree n) (hn : 1<n) :
    Good n ↔ ∃ f, test n f := by
  refine ⟨?_,fun ⟨_,h⟩ => h.good⟩
  intro h
  exact of_pure hs (by omega) ((Avoid.all_iff hn hs).mp h)

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def ratio (n : ℕ) (f : Spin) := ((value f).toNat/n).sqrt

def valid (n : ℕ) (f : Spin) : Bool :=
  let R := ratio n f
  decide (pivot f≠0 ∧ (n:ℤ)*|pivot f|<f.c^2 ∧ R≠0 ∧
    (R:ℤ) ∣ 2*pivot f ∧ value f=(R:ℤ)^2*n ∧
    ∀ q ∈ R.primeFactors, (q:ℤ) ∣ A f → (q:ℤ) ∣ C f → q%4≠1)

lemma ratio_eq (hn : 0<n) (he : value f=r^2*n) : ratio n f=r.natAbs := by
  have ht : (value f).toNat=r.natAbs^2*n := by
    rw [he,← sq_abs,← Int.natCast_natAbs,← Nat.cast_pow,← Nat.cast_mul,Int.toNat_natCast]
  rw [ratio,ht,Nat.mul_div_cancel _ hn,sq,Nat.sqrt_eq]

lemma valid_iff (hn : 0<n) : valid n f=true ↔ test n f := by
  unfold valid
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hm,hw,hr,hd,he,h⟩
    refine ⟨hm,hw,ratio n f,hd,?_,he⟩
    rw [Int.natAbs_natCast]
    exact fun q hp hq => h q (Nat.mem_primeFactors.mpr ⟨hp,hq,hr⟩)
  rintro ⟨hm,hw,r,hd,h,he⟩
  rw [ratio_eq hn he,Int.natCast_natAbs,abs_dvd,sq_abs]
  have hr : r≠0 := by
    intro hr
    rw [hr,zero_dvd_iff] at hd
    exact hm ((mul_eq_zero.mp hd).resolve_left (by decide))
  refine ⟨hm,hw,Int.natAbs_ne_zero.mpr hr,hd,he,?_⟩
  exact fun q hq => h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

theorem criterion (hs : Squarefree n) (hn : 1<n) :
    Good n ↔ ∃ f, valid n f=true := by
  rw [iff_test hs hn]
  exact exists_congr (fun f => (valid_iff (by omega : 0<n)).symm)

end FourSquareRefinement.Minimum

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

structure State where
  A : ℤ
  B : ℤ
  C : ℤ
deriving DecidableEq, Repr

def start (x y : ℤ) : State := ⟨-x,0,y⟩
def disc (s : State) := s.B^2-s.A*s.C
def nextVal (s : State) := s.A+2*s.B+s.C
def step (s : State) (i : Bool) : State :=
  if i then ⟨nextVal s,s.B+s.C,s.C⟩ else ⟨s.A,s.A+s.B,nextVal s⟩

def score (n : ℕ) (x y : ℤ) (s : State) : Prop :=
  4*((n:ℤ)-x^2-y^2)=4*s.A^2+s.C^2 ∨ 4*((n:ℤ)-x^2-y^2)=4*s.C^2+s.A^2

def run (s : State) (l : List Bool) := l.foldl step s

lemma invariant (s : State) (i : Bool) : disc (step s i)=disc s := by
  cases i <;> simp [disc,step,nextVal] <;> ring

lemma invariant_run (s : State) (l : List Bool) : disc (run s l)=disc s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact (ih (step s i)).trans (invariant s i)

lemma invariant_start (x y : ℤ) (l : List Bool) : disc (run (start x y) l)=x*y := by
  rw [invariant_run];simp [disc,start]

lemma append (s : State) (l : List Bool) (i : Bool) :
    run s (l++[i])=step (run s l) i := by simp [run,List.foldl_append]

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma good_of (hs : 0≤x*y) (hd : b^2-a*c=x*y)
    (he : 4*((n:ℤ)-x^2-y^2)=4*a^2+c^2) : Good n := by
  have h₄ : (2:ℤ)^2 ∣ c^2 := ⟨(n:ℤ)-x^2-y^2-a^2,by linarith⟩
  obtain ⟨w,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h₄
  exact ofInt x y a w b hs (by linarith) (by linarith)

theorem score.good {s : State} (he : score n x y s) (hs : 0≤x*y)
    (hd : disc s=x*y) : Good n := by
  rcases he with h|h
  · exact good_of hs hd h
  exact good_of (b:=s.B) hs (by rw [mul_comm s.C];exact hd) h

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def aligned (s : State) :=
  (0≤ s.A ∧ 0≤ s.B ∧ 0≤ s.C) ∨ (s.A≤0 ∧ s.B≤0 ∧ s.C≤0)
def ordered (s : State) := s.A≤0 ∧ 0≤ s.C

lemma aligned_step {s : State} (hs : aligned s) (i : Bool) :
    aligned (step s i) ∧ s.B^2≤(step s i).B^2 := by
  cases i <;> simp [step,nextVal,aligned] at hs ⊢ <;>
    constructor
  · omega
  · rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> nlinarith
  · omega
  rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> nlinarith

lemma ordered_step {s : State} (hs : ordered s) (i : Bool) :
    ordered (step s i) ∨ aligned (step s i) := by
  cases i <;> simp [step,nextVal,ordered,aligned] at hs ⊢ <;> omega

lemma run_order {s : State} (hs : ordered s ∨ aligned s) (l : List Bool) :
    ordered (run s l) ∨ aligned (run s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    apply ih
    exact hs.elim (fun h => ordered_step h i) (fun h => .inr (aligned_step h i).1)

lemma aligned_run {s : State} (hs : aligned s) (l : List Bool) :
    s.B^2≤(run s l).B^2 := by
  induction l generalizing s with
  | nil => exact le_refl _
  | cons i l ih => exact (aligned_step hs i).2.trans (ih (aligned_step hs i).1)

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}

lemma final_bound (hd : disc s=x*y) (he : score n x y s) :
    x*y≤(n:ℤ) ∧ s.B^2≤(n:ℤ) := by
  unfold disc at hd
  have hx : 0≤x^2+y^2-x*y := by nlinarith [sq_nonneg (x-y)]
  rcases he with h|h
  · constructor <;> linarith [sq_nonneg s.A,sq_nonneg s.C,sq_nonneg (2*s.A-s.C)]
  constructor <;> linarith [sq_nonneg s.A,sq_nonneg s.C,sq_nonneg (2*s.C-s.A)]

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

open Finset
variable {s t : State}
def label (s : State) : Bool × ℤ × ℤ :=
  if |s.A|≤|s.C| then (true,s.A,s.B) else (false,s.C,s.B)

lemma label_inj (h : ¬IsSquare D) (hs : disc s=D) (ht : disc t=D)
    (he : label s=label t) : s=t := by
  have h₁ : s.A≠0 := by
    intro hz
    exact h ⟨s.B,by rw [← hs,disc,hz];ring⟩
  have h₂ : s.C≠0 := by
    intro hz
    exact h ⟨s.B,by rw [← hs,disc,hz];ring⟩
  obtain ⟨a,b,c⟩ := s
  obtain ⟨r,u,v⟩ := t
  simp only [label,disc,State.mk.injEq] at h₁ h₂ hs ht he ⊢
  split_ifs at he <;> simp only [Prod.mk.injEq,true_and,reduceCtorEq,false_and] at he
  · obtain ⟨rfl,rfl⟩ := he
    exact ⟨rfl,rfl,mul_left_cancel₀ h₁ (by linarith)⟩
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨mul_right_cancel₀ h₂ (by linarith),rfl,rfl⟩

noncomputable def interval (n : ℕ) := Icc (-(n.sqrt:ℤ)) (n.sqrt:ℤ)
noncomputable def labels (n : ℕ) := (univ : Finset Bool) ×ˢ interval n ×ˢ interval n

lemma interval_mem (h : a^2≤(n:ℤ)) : a∈interval n := by
  have ht : a.natAbs^2≤n := by exact_mod_cast (show (a.natAbs:ℤ)^2≤n by simpa)
  have hu := Nat.le_sqrt'.mpr ht
  rw [interval,mem_Icc,← abs_le]
  exact_mod_cast (show |a|≤(n.sqrt:ℤ) by rw [← Int.natCast_natAbs];omega)

lemma label_mem (h : s.B^2≤(n:ℤ) ∧ |s.A*s.C|≤(n:ℤ)) : label s∈labels n := by
  rw [abs_mul] at h
  unfold label
  split
  next hh =>
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨interval_mem
      (by rw [← sq_abs,sq];exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans h.2),
      interval_mem h.1⟩⟩
  next hh =>
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨interval_mem
      (by rw [← sq_abs,sq];exact (mul_le_mul_of_nonneg_right (le_of_not_ge hh) (abs_nonneg _)).trans h.2),
      interval_mem h.1⟩⟩

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

open Finset

lemma count (n : ℕ) : (labels n).card=2*(2*n.sqrt+1)^2 := by
  have h : (interval n).card=2*n.sqrt+1 := by
    rw [interval,Int.card_Icc]
    omega
  rw [labels,card_product,card_product,h,sq]
  simp

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}
def mixed (s : State) := s.A<0 ∧ 0<s.C
def success (n : ℕ) (x y : ℤ) (s : State) := ∃ l, score n x y (run s l)
def neg (s : State) : State := ⟨-s.A,-s.B,-s.C⟩

lemma track (s : State) (l : List Bool) : run (neg s) l=neg (run s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have he : step (neg s) i=neg (step s i) := by
      cases i <;> simp [step,neg,nextVal] <;> and_intros <;> ring
    change run (step (neg s) i) l=neg (run (step s i) l)
    rw [he,ih]

lemma success.negate (h : success n x y s) : success n x y (neg s) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,by rw [track];simpa [score,neg] using hl⟩

def prior (s : State) (i : Bool) : State :=
  if i then ⟨s.A-2*s.B+s.C,s.B-s.C,s.C⟩ else ⟨s.A,s.B-s.A,s.C-2*s.B+s.A⟩

lemma restore (s : State) (i : Bool) : step (prior s i) i=s := by
  cases i <;> cases s <;> simp [step,prior,nextVal] <;> ring

lemma prior_disc (s : State) (i : Bool) : disc (prior s i)=disc s := by
  rw [← invariant (prior s i) i,restore]

lemma success.prior_ok (h : success n x y s) (i : Bool) :
    success n x y (prior s i) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨i::l,by change score n x y (run (step (prior s i) i) l);rw [restore];exact hl⟩

lemma nonzero (h : ¬IsSquare (disc s)) : s.A≠0 ∧ s.C≠0 := by
  constructor <;> intro he <;> exact h ⟨s.B,by rw [disc,he];ring⟩

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def HasStart (n : ℕ) (x y : ℤ) :=
  ∃ s : State, mixed s ∧ disc s=x*y ∧ success n x y s

lemma opposite_start {s : State} (hs : success n x y s) (hd : disc s=x*y)
    (he : s.A<0 ∧ 0<s.C ∨ 0<s.A ∧ s.C<0) : HasStart n x y := by
  rcases he with h|⟨h,h'⟩
  · exact ⟨s,h,hd,hs⟩
  refine ⟨neg s,⟨neg_neg_of_pos h,neg_pos.mpr h'⟩,?_,hs.negate⟩
  simpa [disc,neg] using hd

lemma descend (h : ¬IsSquare (x*y)) (h₀ : 0<x*y)
    (s : State) (hs : success n x y s) (hd : disc s=x*y)
    (ha : 0<s.A) (hc : 0<s.C) (hb : 0≤ s.B) : HasStart n x y := by
  have ht : s.A*s.C<s.B^2 := by unfold disc at hd;omega
  rcases le_total s.C s.A with h'|h'
  · have hg : s.C<s.B := by nlinarith
    have hp := hs.prior_ok true
    have he := (prior_disc s true).trans hd
    obtain ⟨hme,_⟩ := nonzero (show ¬IsSquare (disc (prior s true)) by rwa [he])
    rcases lt_or_gt_of_ne hme with h₁|h₁
    · exact opposite_start hp he (.inl ⟨h₁,hc⟩)
    exact descend h h₀ _ hp he h₁ hc (show 0≤ s.B-s.C by omega)
  have hg : s.A<s.B := by nlinarith
  have hp := hs.prior_ok false
  have he := (prior_disc s false).trans hd
  obtain ⟨_,hme⟩ := nonzero (show ¬IsSquare (disc (prior s false)) by rwa [he])
  rcases lt_or_gt_of_ne hme with h₁|h₁
  · exact opposite_start hp he (.inr ⟨ha,h₁⟩)
  exact descend h h₀ _ hp he ha h₁ (show 0≤ s.B-s.A by omega)
termination_by s.B.toNat
decreasing_by all_goals simp [prior];omega

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

theorem start_exists (hn : n%8=7) (hg : Good n) :
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ ¬IsSquare (x*y) ∧ HasStart n x y := by
  obtain ⟨x,y,z,w,_,_,he,t,ht⟩ := hg
  let v : Point := ⟨x,y,z,w,t⟩
  have hv : v.N=(n:ℤ) := he.symm
  have hq : v.Q=0 := by simp [v,Point.Q,ht,sq]
  have h : ¬IsSquare ((x:ℤ)*y) := Sector.not_square (by omega) hq
  have hx : 0<(x:ℤ) := by
    by_contra! ho
    have hh : x=0 := by omega
    exact h ⟨0,by simp [hh]⟩
  have hy : 0<(y:ℤ) := by
    by_contra! ho
    have hh : y=0 := by omega
    exact h ⟨0,by simp [hh]⟩
  refine ⟨x,y,hx,hy,h,?_⟩
  let s : State := ⟨z,|t|,2*w⟩
  have hd : disc s=(x:ℤ)*y := by
    unfold disc s
    dsimp
    rw [sq_abs,sq,← ht];ring
  have hs : success n x y s := by
    refine ⟨[],.inl ?_⟩
    change 4*((n:ℤ)-(x:ℤ)^2-(y:ℤ)^2)=4*(z:ℤ)^2+(2*w)^2
    rw [he];ring
  obtain ⟨ha,hc⟩ := nonzero (show ¬IsSquare (disc s) by rwa [hd])
  have ha' : 0<s.A := lt_of_le_of_ne (Nat.cast_nonneg _) ha.symm
  rcases lt_or_gt_of_ne hc with hh|hh
  · exact opposite_start hs hd (.inr ⟨ha',hh⟩)
  exact descend h (mul_pos hx hy) s hs hd ha' hh (abs_nonneg _)

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}

def back (s : State) := decide (s.A-2*s.B+s.C<0)

lemma previous (hs : mixed s) (hh : ¬IsSquare (disc s)) :
    mixed (prior s (back s)) := by
  have h : s.A-2*s.B+s.C≠0 := by
    intro he
    apply hh
    exact ⟨s.B-s.A,by rw [disc];linear_combination -s.A*he⟩
  unfold mixed at *
  simp [back,prior]
  split <;> simp <;> omega

lemma step_inj (s : State) {i j : Bool}
    (hi : mixed (step s i)) (hj : mixed (step s j)) : i=j := by
  cases i <;> cases j <;> first | rfl | simp [mixed,step] at hi hj; omega

lemma prev_inj (hs : mixed s) (ht : mixed t)
    (he : prior s (back s)=prior t (back t)) : s=t := by
  have hi : mixed (step (prior s (back s)) (back s)) := by rwa [restore]
  have hj : mixed (step (prior s (back s)) (back t)) := by rwa [he,restore]
  calc
    s = step (prior s (back s)) (back s) := (restore _ _).symm
    _ = step (prior s (back s)) (back t) := congrArg _ (step_inj _ hi hj)
    _ = t := by rw [he,restore]

def winners (n : ℕ) (x y : ℤ) :=
  {s : State // mixed s ∧ disc s=x*y ∧ success n x y s}

def prev (h : ¬IsSquare (x*y)) (s : winners n x y) : winners n x y :=
  ⟨prior s.val (back s.val),previous s.property.1 (by rwa [s.property.2.1]),
    (prior_disc _ _).trans s.property.2.1,s.property.2.2.prior_ok _⟩

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma winner_bound (s : winners n x y) : label s.val ∈ labels (x*y).toNat := by
  obtain ⟨⟨ha,hc⟩,hd,_⟩ := s.property
  apply label_mem
  have h₁ := mul_neg_of_neg_of_pos ha hc
  unfold disc at hd
  rw [abs_of_neg h₁]
  have := sq_nonneg s.val.B
  omega

lemma finite_winners (n : ℕ) (h : ¬IsSquare (x*y)) : Finite (winners n x y) := by
  let code : winners n x y → ↥(labels (x*y).toNat) :=
    fun s => ⟨_,winner_bound s⟩
  apply Finite.of_injective code
  intro s t he
  exact Subtype.ext (label_inj h s.property.2.1 t.property.2.1 (congrArg Subtype.val he))

lemma prev_surj (n : ℕ) (h : ¬IsSquare (x*y)) :
    Function.Surjective (prev (n:=n) h) := by
  let : Finite (winners n x y) := finite_winners n h
  apply Finite.surjective_of_injective
  intro s t he
  exact Subtype.ext (prev_inj s.property.1 t.property.1 (congrArg Subtype.val he))

lemma forward (h : ¬IsSquare (x*y)) (s : winners n x y) (i : Bool)
    (hi : mixed (step s.val i)) : success n x y (step s.val i) := by
  obtain ⟨t,ht⟩ := prev_surj n h s
  have he : prior t.val (back t.val)=s.val := congrArg Subtype.val ht
  have hh : step s.val (back t.val)=t.val := by rw [← he,restore]
  have hu : mixed (step s.val (back t.val)) := hh.symm ▸ t.property.1
  rw [step_inj _ hi hu,hh]
  exact t.property.2.2

end FourSquareRefinement.River

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def small (s : State) := 2*|s.B|≤ -s.A ∧ 2*|s.B|≤ s.C

lemma small_of_min (h : ¬IsSquare (x*y)) (s : winners n x y)
    (hl : ∀ u : winners n x y, |s.val.B|≤|u.val.B|) : small s.val := by
  have h₁ (i : Bool) (hi : mixed (prior s.val i)) :
      |s.val.B|≤|(prior s.val i).B| :=
    hl ⟨_,hi,(prior_disc _ _).trans s.property.2.1,s.property.2.2.prior_ok i⟩
  have h₂ (i : Bool) (hi : mixed (step s.val i)) :
      |s.val.B|≤|(step s.val i).B| :=
    hl ⟨_,hi,(invariant _ _).trans s.property.2.1,forward h s i hi⟩
  obtain ⟨ha,hc⟩ := s.property.1
  have hp := h₁ true
  have hq := h₁ false
  have hr := h₂ true
  have ht := h₂ false
  simp only [prior,step,nextVal,mixed,small,if_true,Bool.false_eq_true,if_false,abs_eq_max_neg]
    at hp hq hr ht ⊢
  omega

lemma small_exists (h : ¬IsSquare (x*y)) (hs : HasStart n x y) :
    ∃ s : State, mixed s ∧ disc s=x*y ∧ small s ∧ success n x y s := by
  classical
  obtain ⟨s,hs⟩ := hs
  let u : winners n x y := ⟨s,hs⟩
  have he : ∃ k : ℕ, ∃ v : winners n x y, v.val.B.natAbs=k := ⟨_,u,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec he
  refine ⟨v.val,v.property.1,v.property.2.1,small_of_min h v ?_,v.property.2.2⟩
  intro w
  have hk := Nat.find_min' he (m:=w.val.B.natAbs) ⟨w,rfl⟩
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hv]
  omega

end FourSquareRefinement.River

namespace FourSquareRefinement.River.Traverse
open Finset
variable {n : ℕ} {x y : ℤ} {s : State}

lemma before_bound (ho : ordered s) (hD : disc s=x*y) (l l' : List Bool)
    (he : score n x y (run s (l++l'))) :
    let u := run s l
    u.B^2≤(n:ℤ) ∧ |u.A*u.C|≤(n:ℤ) := by
  obtain ⟨h₁,h₂⟩ := final_bound ((invariant_run s _).trans hD) he
  have hd := (invariant_run s l).trans hD
  unfold disc at hd
  have hh : (run s l).B^2≤(n:ℤ) := by
    rcases run_order (s:=s) (.inl ho) l with h|h
    · have ht := mul_nonpos_of_nonpos_of_nonneg h.1 h.2
      linarith
    rw [show run s (l++l')=run (run s l) l' by
      simp [run,List.foldl_append]] at h₂
    exact (aligned_run h l').trans h₂
  refine ⟨hh,abs_le.mpr ?_⟩
  constructor <;> linarith only [hh,h₁,hd,show 0≤x*y by rw [← hD,disc];exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ho.1 ho.2).trans (sq_nonneg _)),sq_nonneg (run s l).B]

def partialRun (s : State) (l : List Bool) (i : ℕ) := run s (l.take i)

lemma prefix_bound {l : List Bool} (ho : ordered s) (hD : disc s=x*y)
    (he : score n x y (run s l)) (i : ℕ) :
    label (partialRun s l i) ∈ labels n := by
  apply label_mem
  exact before_bound ho hD (l.take i) (l.drop i) (by rw [List.take_append_drop];exact he)

lemma minimal_prefix {l : List Bool} (he : score n x y (run s l))
    (hm : ∀ l' : List Bool, score n x y (run s l') → l.length≤l'.length)
    {i j : ℕ} (hj : j≤l.length) (hp : partialRun s l i=partialRun s l j) : j≤ i := by
  have hs : score n x y (run s (l.take i++l.drop j)) := by
    rw [show run s (l.take i++l.drop j)=run (partialRun s l i) (l.drop j) by
      simp [run,partialRun,List.foldl_append],hp]
    rw [show run (partialRun s l j) (l.drop j)=run s l by
      simp [partialRun,run,← List.foldl_append]]
    exact he
  have := hm _ hs
  rw [List.length_append,List.length_take,List.length_drop] at this
  omega

theorem length_bound {l : List Bool} (ho : ordered s) (hD : disc s=x*y) (hd : ¬IsSquare (x*y))
    (he : score n x y (run s l))
    (hm : ∀ l' : List Bool, score n x y (run s l') → l.length≤l'.length) :
    l.length<2*(2*n.sqrt+1)^2 := by
  have ht : (range (l.length+1)).card≤(labels n).card := by
    apply card_le_card_of_injOn (fun i => label (partialRun s l i))
    · exact fun i _ => prefix_bound ho hD he i
    intro i hi j hj hij
    have hh : partialRun s l i=partialRun s l j :=
      label_inj hd ((invariant_run s _).trans hD) ((invariant_run s _).trans hD) hij
    exact le_antisymm (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hi)) hh.symm)
      (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hj)) hh)
  rw [card_range,count] at ht
  exact ht

theorem finite_iff (ho : ordered s) (hD : disc s=x*y) (hd : ¬IsSquare (x*y)) :
    success n x y s ↔ ∃ l : List Bool, l.length<2*(2*n.sqrt+1)^2 ∧
      score n x y (run s l) := by
  classical
  refine ⟨?_,fun ⟨l,_,hl⟩ => ⟨l,hl⟩⟩
  rintro ⟨l,hl⟩
  have H : ∃ k, ∃ l : List Bool, l.length=k ∧ score n x y (run s l) :=
    ⟨_,l,rfl,hl⟩
  obtain ⟨w,hw,h₁⟩ := Nat.find_spec H
  refine ⟨w,length_bound ho hD hd h₁ ?_,h₁⟩
  intro w' h'
  rw [hw]
  exact Nat.find_min' H ⟨w',rfl,h'⟩

end FourSquareRefinement.River.Traverse

namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def model (n : ℕ) :=
  ∃ (x y : ℤ) (s : State) (l : List Bool), 0<x ∧ 0<y ∧ x^2+y^2≤(n:ℤ) ∧
    mixed s ∧ small s ∧ 5*s.B^2≤x*y ∧ disc s=x*y ∧
    l.length<2*(2*n.sqrt+1)^2 ∧ score n x y (run s l)

lemma small_bound {s : State} (h : small s) : 5*s.B^2≤disc s := by
  have h₁ : 0≤2*|s.B| := by positivity
  have ht := mul_le_mul h.1 h.2 h₁ (h₁.trans h.1)
  unfold disc
  nlinarith only [ht,sq_abs s.B]

theorem model.good (h : model n) : Good n := by
  obtain ⟨x,y,s,l,hx,hy,_,_,_,_,hd,_,he⟩ := h
  exact he.good (mul_pos hx hy).le ((invariant_run s l).trans hd)

theorem model_iff (hn : n%8=7) : Good n ↔ model n := by
  refine ⟨?_,model.good⟩
  intro hg
  obtain ⟨x,y,hx,hy,hd,hs⟩ := start_exists hn hg
  obtain ⟨s,hm,hD,hb,hw⟩ := small_exists hd hs
  obtain ⟨l,hl,he⟩ := (Traverse.finite_iff ⟨hm.1.le,hm.2.le⟩ hD hd).mp hw
  refine ⟨x,y,s,l,hx,hy,?_,hm,hb,(small_bound hb).trans_eq hD,hD,hl,he⟩
  rcases he with h|h <;> linarith [sq_nonneg (run s l).A,sq_nonneg (run s l).C]

end FourSquareRefinement.River

namespace FourSquareRefinement.Sieve
open Finset Fractions
variable {p : ℕ} [Fact p.Prime]

open scoped Classical in
noncomputable def bad (p : ℕ) [Fact p.Prime] :=
  (univ : Finset (ZMod p)).filter (fun v => ¬IsSquare (1+v^2))

lemma manyBad (hp : p%4=3) : p ≤ 2*#(bad p) := by
  classical
  let E := (univ : Finset (ZMod p)).filter (fun v => IsSquare (1+v^2))
  have hg (v : ↥E) : ∃ u : ZMod p, 1+v.val^2=u^2 := by
    obtain ⟨u,hu⟩ := (mem_filter.mp v.property).2
    exact ⟨u,by simpa [sq] using hu⟩
  choose g he using hg
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let f : ↥E × Bool → ZMod p := fun t => sgn t.2 (g t.1)+t.1.val
  have hi : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    obtain ⟨hz,hv⟩ := pointUnique h₂ (show (sgn b (g x))^2=1+x.val^2 by
      rw [sgn_sq,he]) (show (sgn c (g y))^2=1+y.val^2 by rw [sgn_sq,he]) h
    have hg : g x ≠ 0 := by
      intro h0
      have ht := he x
      rw [h0] at ht
      have hm : IsSquare (-1:ZMod p) := ⟨x.val,by linear_combination -ht⟩
      rw [ZMod.exists_sq_eq_neg_one_iff] at hm
      omega
    have hxy : x=y := Subtype.ext hv
    subst y
    rw [signInj h₂ hg hz]
  have hc := Fintype.card_le_of_injective _ hi
  rw [ZMod.card,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hc
  have hs : #E+#(bad p)=p := by
    simpa [E,bad,ZMod.card] using card_filter_add_card_filter_not
      (s:=(univ : Finset (ZMod p))) (fun v => IsSquare (1+v^2))
  omega

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]
lemma factor {m : ℕ} (h : ¬IsSquare (m:ZMod p)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬IsSquare (q:ZMod p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : 1 < m := by
      by_contra! hl
      interval_cases m <;> apply h
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    have hp := Nat.minFac_prime hm.ne'
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    by_cases he : IsSquare (m.minFac:ZMod p)
    · have hl : k < m := by nlinarith [hp.two_le]
      have hn : ¬IsSquare (k:ZMod p) := by
        intro h'
        apply h
        have hmk := he.mul h'
        rw [hk,Nat.cast_mul]
        exact hmk
      obtain ⟨q,hq,hq',hns⟩ := ih k hl hn
      exact ⟨q,hq,dvd_trans hq' (by rw [hk]; exact dvd_mul_left _ _),hns⟩
    exact ⟨_,hp,Nat.minFac_dvd m,he⟩

def Eligible (p q : ℕ) : Prop :=
  q.Prime ∧ IsSquare (-1:ZMod q) ∧ ¬IsSquare (q:ZMod p)

lemma inert {q : ℕ} [Fact q.Prime] {x y : ℤ} (hq : ¬IsSquare (-1:ZMod q))
    (hd : (q:ℤ) ∣ x^2+y^2) : (q:ℤ) ∣ x ∧ (q:ℤ) ∣ y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy : (y:ZMod q)=0 := by
    by_contra h
    apply hq
    refine ⟨(x:ZMod q)/y,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 h)]
    linear_combination -hd
  rw [hy] at hd
  simp at hd
  exact ⟨hd,hy⟩

lemma normFactor (x y : ℤ) (h : ¬IsSquare ((x^2+y^2:ℤ):ZMod p)) :
    ∃ q : ℕ, Eligible p q ∧ (q:ℤ) ∣ x^2+y^2 := by
  have hp : 0<x^2+y^2 := by
    by_contra! hl
    have hz : x^2+y^2=0 := le_antisymm hl (by positivity)
    exact h ⟨0,by simp [hz]⟩
  obtain ⟨q,hq,hd,hs⟩ := factor (p:=p) (m:=(x^2+y^2).natAbs) (by
    rwa [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le])
  have hd' : (q:ℤ) ∣ x^2+y^2 := Int.natCast_dvd.mpr hd
  by_cases he : IsSquare (-1:ZMod q)
  · exact ⟨q,⟨hq,he,hs⟩,hd'⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert he hd'
  have hm : x^2+y^2=(q:ℤ)^2*(a^2+b^2) := by rw [ha,hb]; ring
  have hns : ¬IsSquare ((a^2+b^2:ℤ):ZMod p) := by
    intro ht
    apply h
    rw [hm,Int.cast_mul,Int.cast_pow]
    exact (IsSquare.sq _).mul ht
  have hl : a^2+b^2<x^2+y^2 := by
    have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq.two_le
    have ht : 0<a^2+b^2 := pos_of_mul_pos_right (hm ▸ hp) (sq_nonneg _)
    nlinarith [mul_pos (show 0 < (q:ℤ)^2-1 by nlinarith) ht]
  obtain ⟨r,hr,hr'⟩ := normFactor a b hns
  exact ⟨r,hr,by rw [hm]; exact dvd_mul_of_dvd_right hr' _⟩
termination_by (x^2+y^2).toNat
decreasing_by omega

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Sieve
open Finset
variable {p : ℕ} [Fact p.Prime]

def edge (p a b : ℕ) :=
  0 < a^2+b^2 ∧ IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p) ∧
    ¬IsSquare ((↑(a^2+4*b^2 : ℕ)) : ZMod p)

lemma edgeEven {a b : ℕ} (h : ¬ IsSquare ((↑(a^2+(2*b)^2 : ℕ)) : ZMod p))
    (ih : ∀ x y : ℕ, x^2+y^2 < a^2+(2*b)^2 → IsSquare ((↑(x^2+y^2 : ℕ)) : ZMod p)) :
    edge p a b := by
  obtain ⟨ha,hb⟩ := noAxis h
  have hb' : 0<b := by omega
  refine ⟨by positivity,ih _ _ (by nlinarith),?_⟩
  rwa [show a^2+4*b^2=a^2+(2*b)^2 by ring]

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Sieve

variable {p : ℕ} [Fact p.Prime]

lemma minEdge {x y : ℕ} (h₂ : IsSquare (2:ZMod p))
    (hn : ¬IsSquare ((↑(x^2+y^2 : ℕ)) : ZMod p))
    (ih : ∀ u v : ℕ, u^2+v^2 < x^2+y^2 → IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p)) :
    ∃ a b : ℕ, edge p a b ∧ a^2+4*b^2=x^2+y^2 := by
  by_cases hy : 2 ∣ y
  · obtain ⟨b,rfl⟩ := hy
    exact ⟨x,b,edgeEven hn ih,by ring⟩
  by_cases hx : 2 ∣ x
  · obtain ⟨a,rfl⟩ := hx
    rw [add_comm ((2*a)^2)] at hn ih
    exact ⟨y,a,edgeEven hn ih,by ring⟩
  obtain ⟨u,v,he⟩ := halfPair (a:=x) (b:=y) (by omega) (by omega)
  obtain ⟨hx',hy'⟩ := noAxis hn
  have hp : 0<x^2+y^2 := by positivity
  have hs := ih u v (by omega)
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at hn
  exact (hn (h₂.mul hs)).elim

lemma leastEdge {q : ℕ} (h₂ : IsSquare (2:ZMod p)) (hq : Eligible p q) :
    ∃ a b : ℕ, edge p a b ∧ a^2+4*b^2 ≤ q := by
  classical
  let P := fun z : ℕ => ¬IsSquare (z:ZMod p) ∧ ∃ x y : ℕ, z=x^2+y^2
  have hq' : P q := ⟨hq.2.2,Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hq.2.1⟩
  have hex : ∃ z, P z := ⟨q,hq'⟩
  obtain ⟨hn,x,y,hxy⟩ := Nat.find_spec hex
  rw [hxy] at hn
  have ih (u v : ℕ) (h : u^2+v^2<x^2+y^2) : IsSquare ((↑(u^2+v^2 : ℕ)) : ZMod p) := by
    by_contra hf
    exact Nat.find_min hex (hxy.symm ▸ h) ⟨hf,u,v,rfl⟩
  obtain ⟨a,b,ha,hb⟩ := minEdge h₂ hn ih
  exact ⟨a,b,ha,by rw [hb,← hxy]; exact Nat.find_min' hex hq'⟩

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]

lemma edgeBound (h₄ : p%4=3) {a b : ℕ} (hf : edge p a b) (hd : a^2+4*b^2 < p) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*(a^2+4*b^2) ∧ ZeroCross (p*m) := by
  obtain ⟨ha,hs,ht⟩ := hf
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
  · have h₁ : (A:ℤ) ≤ D := by omega
    have h₂ : m ≤ 2*(D:ℤ) := by nlinarith [Int.natCast_nonneg D]
    change m.toNat ≤ 2*D
    omega
  · rw [Nat.cast_mul,Int.toNat_of_nonneg hm.le]
    exact hms

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def total (g : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Icc 1 N, g i

lemma total_zero (g : ℕ → ℝ) : total g 0=0 := by simp [total]
lemma total_step (g : ℕ → ℝ) (N : ℕ) : total g (N+1)=total g N+g (N+1) :=
  sum_Icc_succ_top (by omega) g

lemma div_step (g : ℕ → ℝ) (hg : ∀ d i : ℕ, g (d*i)=g d*g i) (N d : ℕ) :
    Λ d*g d*total g ((N+1)/d) =
      Λ d*g d*total g (N/d)+(if d ∣ N+1 then Λ d*g (N+1) else 0) := by
  rw [Nat.succ_div]
  by_cases h : d ∣ N+1
  · rw [if_pos h,if_pos h,total_step,mul_add]
    have hh := Nat.mul_div_cancel' h
    rw [Nat.succ_div,if_pos h] at hh
    rw [mul_assoc (Λ d) (g d) (g _),← hg,hh]
  simp [h]

lemma sum_div (g : ℕ → ℝ) (hg : ∀ d i : ℕ, g (d*i)=g d*g i) (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d*g d*total g (N/d) = total (fun i => log i*g i) N := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    simp_rw [div_step g hg]
    rw [sum_add_distrib,sum_Icc_succ_top (by omega : 1≤N+1) (fun d => Λ d*g d*total g (N/d)),
      Nat.div_eq_of_lt (Nat.lt_succ_self N),total_zero,mul_zero,add_zero,ih]
    have he : (Icc 1 (N+1)).filter (fun i => i ∣ N+1) = (N+1).divisors := by
      ext i
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      have hh (h : i ∣ N+1) := Nat.le_of_dvd (Nat.succ_pos N) h
      have hi (h : i ∣ N+1) := Nat.pos_of_dvd_of_pos h (Nat.succ_pos N)
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      exact fun h => ⟨⟨hi h.1,hh h.1⟩,h.1⟩
    rw [← sum_filter,he,← sum_mul,ArithmeticFunction.vonMangoldt_sum,total_step]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma psi_bound (N : ℕ) : ∑ d ∈ Icc 1 N, Λ d ≤ 6*(N:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(N:ℝ)) (by positivity)
  have hv : log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma log_increment (N : ℕ) :
    (N:ℝ)*(log (N+1)-log N)≤1 := by
  by_cases h : N=0
  · simp [h]
  have hp : 0<(N:ℝ) := by positivity
  rw [← log_div (by positivity) hp.ne']
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0<((N:ℝ)+1)/N by positivity)) hp.le
  refine ht.trans ?_
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith

lemma log_sums (N : ℕ) :
    (N:ℝ)*log N-N ≤ total (fun i => log i) N ∧
    total (fun i => log i) N ≤ (N:ℝ)*log N := by
  constructor
  · induction N with
    | zero => simp [total_zero]
    | succ n ih =>
      rw [total_step]
      push_cast
      linarith [log_increment n]
  unfold total
  have hs : ∀ i ∈ Icc 1 N, log i ≤ log N := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact Real.log_le_log (by exact_mod_cast ha : 0<(i:ℝ)) (by exact_mod_cast hb)
  simpa only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using sum_le_sum hs

lemma log_count (N : ℕ) :
    (∑ d ∈ Icc 1 N, Λ d*((N/d:ℕ):ℝ))=total (fun i => log i) N := by
  have h := sum_div (fun _ => 1) (by simp) N
  simpa [total] using h

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma fl_lt (N : ℕ) (hd : 0<d) :
    (N:ℝ)<((N/d:ℕ)+1:ℝ)*d := by
  exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))

lemma round_bound (N : ℕ) (hd : 0<d) :
    Λ d*((N/d:ℕ):ℝ) ≤ (N:ℝ)*(Λ d/d) ∧
      (N:ℝ)*(Λ d/d) ≤ Λ d*((N/d:ℕ):ℝ)+Λ d := by
  have hp : 0<(d:ℝ) := by positivity
  have hl : ((N/d:ℕ):ℝ)*d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hq : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left hl hq]),
    (div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left (fl_lt N hd).le hq])⟩

noncomputable def mass (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d/d

theorem mass_estimate (hN : 0<N) : log N-1≤ mass N ∧ mass N≤log N+6 := by
  have hpos : 0<(N:ℝ) := by positivity
  have hu : ∀ d ∈ Icc 1 N, Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*(Λ d/d) :=
    fun d h => (round_bound N (mem_Icc.mp h).1).1
  have hv : ∀ d ∈ Icc 1 N, (N:ℝ)*(Λ d/d)≤Λ d*((N/d:ℕ):ℝ)+Λ d :=
    fun d h => (round_bound N (mem_Icc.mp h).1).2
  have ha := sum_le_sum hu
  have hb := sum_le_sum hv
  rw [log_count,← mul_sum] at ha
  rw [← mul_sum,sum_add_distrib,log_count] at hb
  unfold mass
  constructor <;> apply le_of_mul_le_mul_left _ hpos
  · linarith only [(log_sums N).1,ha]
  linarith only [(log_sums N).2,hb,psi_bound N]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def chi (n : ℕ) : ℝ := (ZMod.χ₄ n:ℤ)
noncomputable def phase (n : ℕ) : ℝ := chi (n+1)+chi (n+2)

lemma chi_abs (n : ℕ) : |chi n|≤1 := by
  have h : ∀ x : ZMod 4, |ZMod.χ₄ x|≤1 := by decide
  unfold chi
  exact_mod_cast h n

lemma chi_mul (i j : ℕ) : chi (i*j)=chi i*chi j := by
  unfold chi
  rw [Nat.cast_mul,map_mul,Int.cast_mul]

lemma phase_abs (n : ℕ) : |phase n|=1 := by
  have h : ∀ x : ZMod 4, |ZMod.χ₄ (x+1)+ZMod.χ₄ (x+2)|=1 := by decide
  unfold phase chi
  rw [← Int.cast_add,← Int.cast_abs,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,h]
  simp

lemma phase_step (n : ℕ) :
    (phase n=phase (n+1) ∧ chi (n+1)=0) ∨
    (phase n= -phase (n+1) ∧ chi (n+1)=phase n) := by
  have h : ∀ x : ZMod 4, let s := ZMod.χ₄ (x+1)+ZMod.χ₄ (x+2)
                          let t := ZMod.χ₄ (x+1+1)+ZMod.χ₄ (x+1+2)
                          (s=t ∧ ZMod.χ₄ (x+1)=0) ∨ (s= -t ∧ ZMod.χ₄ (x+1)=s) := by decide
  unfold phase chi
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact_mod_cast h n

lemma phase_sq (n : ℕ) : phase n^2=1 := by
  rw [← sq_abs,phase_abs,one_pow]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def alt (f : ℕ → ℝ) (n : ℕ) := total (fun i => chi i*f i) n

lemma alt_step (f : ℕ → ℝ) (n : ℕ) : alt f (n+1)=alt f n+chi (n+1)*f (n+1) :=
  total_step _ _

lemma alt_signed (f : ℕ → ℝ) (h : M≤N)
    (h0 : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    0≤phase M*(alt f N-alt f M) ∧ phase M*(alt f N-alt f M)≤f (M+1) := by
  induction h using Nat.decreasingInduction with
  | self => simpa using h0 (N+1) (by omega)
  | of_succ m h ih =>
    have hn := ih (fun n h => h0 n (by omega)) (fun n h => hd n (by omega))
    rw [alt_step] at hn
    have hm := hd (m+1) (by omega)
    rcases phase_step m with ⟨he,hz⟩|⟨he,hz⟩
    · rw [hz,zero_mul,add_zero,← he] at hn
      exact ⟨hn.1,hn.2.trans hm⟩
    rw [hz,show phase (m+1)= -phase m by linarith] at hn
    have hu := congrArg (fun t => t*f (m+1)) (phase_sq m)
    constructor <;> linarith only [hn.1,hn.2,hm,hu]

lemma alt_bound (f : ℕ → ℝ) (h : M≤N)
    (h0 : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    |alt f N-alt f M|≤f (M+1) := by
  have hh := alt_signed f h h0 hd
  simpa only [abs_mul,phase_abs,one_mul] using (abs_of_nonneg hh.1).trans_le hh.2

noncomputable def coeff (d : ℕ) := chi d/d
noncomputable def partialChi (N : ℕ) := total coeff N

lemma partial_alt (N : ℕ) : partialChi N=alt (fun d => 1/d) N := by
  simp [partialChi,alt,total,coeff,div_eq_mul_inv]

lemma tail (h : M≤N) : |partialChi N-partialChi M|≤1/((M:ℝ)+1) := by
  rw [partial_alt,partial_alt,show (M:ℝ)+1=↑(M+1) by push_cast; rfl]
  apply alt_bound (fun d => 1/d) h
  · intros; positivity
  intro n hn
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast Nat.le_succ n)

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma chi_one : chi 1=1 := by
  unfold chi
  rw [Nat.cast_one,map_one,Int.cast_one]

lemma chi_two : chi 2=0 := by
  unfold chi
  rw [show ZMod.χ₄ (↑(2:ℕ))=0 by decide,Int.cast_zero]

lemma lower (hN : 0<N) : 2/3 ≤ partialChi N := by
  have h1 : partialChi 1=1 := by simp [partialChi,total,coeff,chi_one]
  by_cases h : N=1
  · rw [h,h1]; norm_num
  have h2 : partialChi 2=1 := by
    change total coeff (1+1)=1
    rw [total_step,show total coeff 1=1 from h1]
    simp [coeff,chi_two]
  have hh := (abs_le.mp (tail (show 2≤N by omega))).1
  rw [h2] at hh
  norm_num at hh
  linarith

noncomputable def ld (d : ℕ) : ℝ := log d/d

lemma ld_decreasing (hn : 2<N) : ld (N+1)≤ld N := by
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hg := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤N by exact_mod_cast hn)
  unfold ld
  push_cast
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith [log_increment N,log_three_gt_d9]

lemma weighted (N : ℕ) : |total (fun i => log i*coeff i) N|≤1 := by
  have he : (fun i : ℕ => log i*coeff i)=(fun i => chi i*ld i) := by
    funext i
    unfold coeff ld; ring
  rw [he]
  change |alt ld N|≤1
  have hz : alt ld 0=0 := total_zero _
  have h1 : alt ld 1=0 := by
    rw [show (1:ℕ)=0+1 by rfl,alt_step,hz]; simp [ld]
  have h2 : alt ld 2=0 := by
    rw [show (2:ℕ)=1+1 by rfl,alt_step,h1,chi_two]; ring
  by_cases h : 2≤N
  · have hu := alt_bound ld h (by
      intro n hn
      exact div_nonneg (log_nonneg (by exact_mod_cast (show 1≤n by omega))) (by positivity))
      (fun _ => ld_decreasing)
    rw [h2,sub_zero] at hu
    refine hu.trans ?_
    norm_num [ld]
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith
  interval_cases N <;> simp [h1,hz]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma coeff_mul (i j : ℕ) : coeff (i*j)=coeff i*coeff j := by
  rw [coeff,chi_mul,Nat.cast_mul,coeff,coeff,mul_div_mul_comm]

lemma error_term (hN : 0<N) (hd : 0<d) :
    |Λ d*coeff d*(partialChi N-partialChi (N/d))|≤Λ d/N := by
  have hp : 0<(d:ℝ) := by positivity
  have hn : 0<(N:ℝ) := by positivity
  have h0 : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have ht := tail (Nat.div_le_self N d)
  rw [abs_mul,abs_mul,abs_of_nonneg h0,coeff,abs_div,abs_of_pos hp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (chi_abs d) hp.le) h0) ht (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_one_div,mul_one_div,div_div]
  exact div_le_div_of_nonneg_left h0 hn (by linarith [fl_lt N hd])

noncomputable def twist (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d*coeff d

lemma error_sum (hN : 0<N) :
    |twist N*partialChi N-total (fun i => log i*coeff i) N|≤6 := by
  unfold twist
  rw [← sum_div coeff coeff_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ d ∈ Icc 1 N, Λ d/N≤6 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by positivity : 0<(N:ℝ))).mpr (psi_bound N)
  apply le_trans _ he
  apply sum_le_sum
  intro d hd
  rw [← mul_sub]
  exact error_term hN (mem_Icc.mp hd).1

theorem twist_bound (hN : 0<N) : |twist N|≤11 := by
  have hm := abs_le.mp (weighted N)
  have he := abs_le.mp (error_sum hN)
  have hh : |twist N*partialChi N|≤7 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hl := lower hN
  rw [abs_mul,abs_of_nonneg (show 0≤partialChi N by linarith)] at hh
  nlinarith [abs_nonneg (twist N)]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def both (d : ℕ) := Λ d/d+Λ d*coeff d

lemma both_nonneg (d : ℕ) : 0≤both d := by
  have h : 0≤1+chi d := by linarith [(abs_le.mp (chi_abs d)).1]
  rw [both,coeff,show Λ d/d+Λ d*(chi d/d)=Λ d*(1+chi d)/d by ring]
  exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h) (by positivity)

lemma both_prime (hp : d.Prime) (hg : 2<d) (hs : IsSquare (-1:ZMod d)) :
    both d=2*log d/d := by
  have : Fact d.Prime := ⟨hp⟩
  have he : d%4=1 := by
    have ht := ZMod.exists_sq_eq_neg_one_iff.mp hs
    have ho := hp.eq_two_or_odd
    omega
  rw [both,coeff,chi,ZMod.χ₄_nat_one_mod_four he,ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast; ring

lemma both_sum (N : ℕ) : ∑ d ∈ Icc 1 N, both d=mass N+twist N := by
  simp only [both,sum_add_distrib,mass,twist]

theorem split_interval {s : Finset ℕ} (hM : 2≤M) (hm : M≤N)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ M<q ∧ q≤N) :
    ∑ q ∈ s, 2*log q/q ≤ log N-log M+29 := by
  have hm' : Icc 1 M ⊆ Icc 1 N := Icc_subset_Icc le_rfl hm
  have hsub : s ⊆ Icc 1 N \ Icc 1 M := by
    intro q hq
    obtain ⟨_,_,h1,h2⟩ := hs q hq
    simp only [mem_sdiff,mem_Icc]; omega
  have hv : ∑ q ∈ s, 2*log q/q=∑ q ∈ s, both q := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hp,he,hl,_⟩ := hs q hq
    exact (both_prime hp (by omega) he).symm
  rw [hv]
  have h1 : 0<M := by omega
  have h2 : 0<N := by omega
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => both_nonneg q)).trans
  have ht := sum_sdiff hm' (f:=both)
  rw [both_sum,both_sum] at ht
  linarith only [ht,(abs_le.mp (twist_bound h1)).1,(abs_le.mp (twist_bound h2)).2,
    (mass_estimate h1).1,(mass_estimate h2).2]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Sieve
open Finset Real
variable {p q Y X : ℕ} [Fact p.Prime]

lemma lower_prime (hp : p%8=7) (he : Eligible p q) : 5≤q := by
  obtain ⟨hq,hs,hn⟩ := he
  by_contra! h
  have ht := hq.two_le
  interval_cases q
  · exact hn (by simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp))
  · rw [ZMod.exists_sq_eq_neg_one_iff] at hs; omega
  exact (by decide : ¬Nat.Prime 4) hq

lemma sum_step {A B : ℝ} (hA : 0<A) (hB : 0<B) (h : A+2*log q/q≤log q)
    (hq : 0<q) (he : B=A+2*log q/q) :
    2/(q:ℝ) ≤ log B-log A := by
  have h₁ : A/B>0 := div_pos hA hB
  have hh := log_le_sub_one_of_pos h₁
  rw [log_div hA.ne' hB.ne'] at hh
  have h₂ : 2/(q:ℝ) ≤ 1-A/B := by
    rw [le_sub_comm,div_le_iff₀ hB]
    rw [he]
    have hx := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2/q)
    linear_combination hx
  linarith

lemma weights_pos {s : Finset ℕ} : 0≤∑ q ∈ s, 2*log q/q := by
  apply sum_nonneg
  intro i _
  by_cases h : i=0
  · simp [h]
  have : 0≤log (i:ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  positivity

lemma sum_accum {s : Finset ℕ} (hY : 2≤Y) (hA : 0<log Y-29)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ Y<q) :
    ∑ q ∈ s, 2/(q:ℝ) ≤ log (log Y-29+∑ q ∈ s, 2*log q/q)-log (log Y-29) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s h ih =>
    have hn : q ∉ s := by intro hq; exact (h q hq).false
    have ht := hs q (mem_insert_self _ _)
    have he := Weight.split_interval hY ht.2.2.le (s:=insert q s) (fun a ha =>
      ⟨(hs a ha).1,(hs a ha).2.1,(hs a ha).2.2,
       (mem_insert.mp ha).elim (fun e => e.le) (fun h' => (h a h').le)⟩)
    have ha := ih (fun a h' => hs a (mem_insert_of_mem h'))
    rw [sum_insert hn] at he
    rw [sum_insert hn,sum_insert hn]
    have h₁ := add_pos_of_pos_of_nonneg hA (weights_pos (s:=s))
    have h₂ := add_pos_of_pos_of_nonneg hA (weights_pos (s:=insert q s))
    rw [sum_insert hn] at h₂
    have hu := sum_step (q:=q) h₁ h₂ (by linarith) ht.1.pos (by ring)
    linarith

lemma reciprocals {s : Finset ℕ} (hY : 2≤Y) (hX : Y≤X) (hA : 0<log Y-29)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ Y<q ∧ q≤X) :
    ∑ q ∈ s, 2/(q:ℝ) ≤ log (log X/(log Y-29)) := by
  have he := Weight.split_interval hY hX hs
  have ht := sum_accum hY hA (s:=s) (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1,(hs q hq).2.2.1⟩)
  have hh := log_le_log (add_pos_of_pos_of_nonneg hA (weights_pos (s:=s)))
    (by linarith : log Y-29+∑ q ∈ s, 2*log q/q≤log X)
  have hX' : 0<log X := log_pos (by exact_mod_cast (show 1<X by omega))
  rw [log_div hX'.ne' hA.ne']
  linarith

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def len (x y : ℤ) := x^2+2*y^2
def form (x y : ℤ) := x^4+2*x^2*y^2+4*y^4
def dot (x y a b : ℤ) := x*a+2*y*b
lemma f_eq (x y : ℤ) : form x y=(len x y)^2-2*(x*y)^2 := by unfold form len; ring
lemma f_le (x y : ℤ) : form x y≤(len x y)^2 := by rw [f_eq]; nlinarith
lemma len_ge (x y : ℤ) : 0≤len x y := by unfold len; positivity
lemma f_pos (hl : 0<len x y) : 0<form x y := by
  have : (len x y)^2≤2*form x y := by unfold len form; nlinarith [sq_nonneg (x^2-2*y^2)]
  nlinarith
lemma halve (x y : ℤ) : form (2*x) y=4*form y x := by unfold form;ring
lemma gram (x y a b : ℤ) :
    len x y*len a b=2*(x*b-y*a)^2+dot x y a b^2 := by unfold len dot;ring
lemma basis (q : ℕ) (hq : 0<q) (r : ZMod q) (x y a b : ℤ) (hl : 0<len x y)
    (hd : (x*b-y*a)^2=(q:ℤ)^2)
    (hv : (x:ZMod q)=r*y) (hu : (a:ZMod q)=r*b) :
    ∃ X Y A B : ℤ, (X*B-Y*A)^2=(q:ℤ)^2 ∧ (X:ZMod q)=r*Y ∧ (A:ZMod q)=r*B ∧
      0<len X Y ∧ len X Y≤len A B ∧ 0≤dot X Y A B ∧ 2*dot X Y A B≤len X Y := by
  obtain ⟨k,hk,hk'⟩ := center _ (dot x y a b) hl
  let u := a-k*x
  let v := b-k*y
  have he : (x*v-y*u)^2=(q:ℤ)^2 := by unfold u v; rw [← hd]; ring
  have hr : (u:ZMod q)=r*v := by unfold u v; push_cast;rw [hu,hv];ring
  have ht : dot x y u v=dot x y a b-len x y*k := by unfold u v dot len;ring
  rcases lt_or_ge (len u v) (len x y) with h|h
  · by_cases hp : 0<len u v
    · exact basis q hq r u v x y hp (by rw [← he];ring) hr hv
    have hz : len u v=0 := le_antisymm (le_of_not_gt hp) (len_ge _ _)
    have hg := gram x y u v
    rw [he,hz,mul_zero] at hg
    have : 0<(q:ℤ) := by exact_mod_cast hq
    nlinarith [sq_nonneg (dot x y u v)]
  rcases le_total 0 (dot x y u v) with ht'|ht'
  · exact ⟨x,y,u,v,he,hv,hr,hl,h,ht',by omega⟩
  refine ⟨x,y,-u,-v,by rw [← he];ring,hv,by push_cast;rw [hr];ring,hl,
    by simpa [len] using h,?_,?_⟩ <;> unfold dot at * <;> linarith
termination_by (len x y).toNat
decreasing_by
  change (len u v).toNat < (len x y).toNat
  omega

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

structure Data (Q L B J : ℤ) : Prop where
  pos : 0<Q
  low : 0<L
  order : L≤B
  sign : 0≤J
  angle : 2*J≤L
  norm : L*B=2*Q^2+J^2

lemma Data.upper (s : Data Q L B J) : 3*L^2≤8*Q^2 := by
  nlinarith [s.norm,s.sign,s.angle,mul_le_mul_of_nonneg_left s.order s.low.le]

end FourSquareRefinement.QuarticEdge
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

def covers (v : ZMod p) (D : ℕ) := ∀ r : ZMod p, ∃ x y : ℤ,
    |x|≤D ∧ |y|≤D ∧ (x:ZMod p)-v*y=r

lemma rounded {P i j : ℤ} (hp : 0<P) (hx : x^2≤(D:ℤ)^2) (ha : a^2≤(D:ℤ)^2)
    (hi : -P≤2*i ∧ 2*i≤P) (hj : -P≤2*j ∧ 2*j≤P) (he : P*u=i*x+j*a) :
    |u|≤D := by
  have hb : 2*|i|≤P := by rw [← abs_of_pos (show (0:ℤ)<2 by decide),← abs_mul]; exact abs_le.mpr hi
  have hc : 2*|j|≤P := by rw [← abs_of_pos (show (0:ℤ)<2 by decide),← abs_mul]; exact abs_le.mpr hj
  have hu : |x|≤D := by nlinarith [sq_abs x,abs_nonneg x,Int.natCast_nonneg D]
  have hv : |a|≤D := by nlinarith [sq_abs a,abs_nonneg a,Int.natCast_nonneg D]
  have h := abs_add_le (i*x) (j*a)
  rw [← he,abs_mul,abs_of_pos hp,abs_mul,abs_mul] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul hb hu (abs_nonneg _) hp.le,mul_le_mul hc hv (abs_nonneg _) hp.le]

lemma move (hp : 0<p) (hd : x*b-y*a=(p:ℤ)) (hx : (x:ZMod p)=v*y) (ha : (a:ZMod p)=v*b)
    (hl : len x y≤(D:ℤ)^2) (hb : len a b≤(D:ℤ)^2) : covers v D := by
  intro r
  have : NeZero p := ⟨hp.ne'⟩
  have h : 0<(p:ℤ) := by omega
  obtain ⟨i,hi,hi'⟩ := center _ (b*r.val) h
  obtain ⟨j,hj,hj'⟩ := center _ (-y*r.val) h
  unfold len at hl hb
  refine ⟨r.val-i*x-j*a,-i*y-j*b,?_,?_,?_⟩
  · apply rounded (D:=D) (x:=x) (a:=a) h (by nlinarith) (by nlinarith) ⟨hi,hi'⟩ ⟨hj,hj'⟩
    linear_combination -(r.val:ℤ)*hd
  · apply rounded (D:=D) (x:=y) (a:=b) h (by nlinarith) (by nlinarith) ⟨hi,hi'⟩ ⟨hj,hj'⟩
    ring
  push_cast
  rw [hx,ha,ZMod.natCast_zmod_val];ring

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

lemma cover_of (hp : 0<p) (hv : ∀ x y : ℤ, 0<len x y → (x:ZMod p)=v*y →
    3*(p:ℤ)^2≤len x y*R) : covers v (R.sqrt+1) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hh : 0<(p:ℤ) := by omega
  obtain ⟨x,y,a,b,hd,hx,ha,hl,ho,hj,hu⟩ :=
    basis p hp v p 0 v.val 1 (by unfold len;positivity) (by ring) (by simp) (by simp)
  have s : Data p (len x y) (len a b) (dot x y a b) :=
    ⟨hh,hl,ho,hj,hu,by rw [gram,hd]⟩
  have hr : len a b≤R := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [s.upper,s.norm,hj,hu,hv x y hl hx,
      mul_nonneg (sub_nonneg.mpr hu) (show 0≤len x y+2*dot x y a b by omega),sq_nonneg (p:ℤ)]
  have hr := hr.trans (show (R:ℤ)≤((↑(R.sqrt+1)):ℤ)^2 by exact_mod_cast (Nat.lt_succ_sqrt' R).le)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hd|hd
  · exact move hp hd hx ha (ho.trans hr) hr
  exact move hp (x:=-x) (y:=-y) (a:=a) (b:=b)
    (by linear_combination -hd) (by push_cast;rw [hx,mul_neg])
    ha (by simpa [len] using ho.trans hr) hr

lemma roots_cover (hp : 0<p) (hv : v^2= -1) : covers v ((3*p).sqrt+1) := by
  apply cover_of hp
  intro x y h he
  have hd : (p:ℤ) ∣ x^2+y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he,mul_pow,hv];ring
  unfold len at *
  have hh : 0<x^2+y^2 := by nlinarith
  have ht := Int.le_of_dvd hh hd
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg p),
    mul_nonneg (Int.natCast_nonneg p) (sq_nonneg y)]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

noncomputable def box (a b : ℤ) := Ioc a b ×ˢ Ioc a b
noncomputable def value (v : ZMod p) (z : ℤ × ℤ) := (z.1:ZMod p)-v*z.2
noncomputable def fiber (v r : ZMod p) (a b : ℤ) := (box a b).filter fun z => value v z=r
noncomputable def count (v : ZMod p) (K : ℕ) := #(fiber v 0 0 K)

lemma box_card (a b : ℤ) : #(box a b)=(b-a).toNat^2 := by
  rw [box,card_product,Int.card_Ioc,sq]

lemma translate (h : covers v D) {c d : ℤ} (h₁ : c+D≤a) (h₂ : b+D≤d) (r s : ZMod p) :
    #(fiber v r a b) ≤ #(fiber v s c d) := by
  obtain ⟨x,y,hx,hy,he⟩ := h (s-r)
  rw [abs_le] at hx hy
  apply card_le_card_of_injOn (fun z => (z.1+x,z.2+y))
  · rintro ⟨i,j⟩ hz
    change (i,j) ∈ fiber v r a b at hz
    change (i+x,j+y) ∈ fiber v s c d
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    have he' : (i:ZMod p)-v*j=r := (mem_filter.mp hz).2
    have hi := mem_Ioc.mp hi
    have hj := mem_Ioc.mp hj
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr (by dsimp at *;omega),mem_Ioc.mpr (by dsimp at *;omega)⟩,?_⟩
    simp only [value,Int.cast_add]
    linear_combination he+he'
  rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
  simpa using h

lemma total [NeZero p] (v : ZMod p) (a b : ℤ) :
    ∑ r : ZMod p, #(fiber v r a b)= (b-a).toNat^2 := by
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp [box_card]

lemma upper [NeZero p] (h : covers v D) (K : ℕ) :
    p*count v K ≤ (K+2*D)^2 := by
  have hh := sum_le_sum (s:=univ) (fun r _ =>
    translate (a:=0) (b:=K) (c:=-(D:ℤ)) (d:=K+D) h (by omega) le_rfl 0 r)
  rw [total,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  unfold count
  rwa [show ((K:ℤ)+D- -D).toNat=K+2*D by omega] at hh

lemma lower [NeZero p] (h : covers v D) (K : ℕ) :
    (K-2*D)^2 ≤ p*count v K := by
  have hh := sum_le_sum (s:=univ) (fun r _ =>
    translate (a:=D) (b:=(K:ℤ)-D) (c:=0) (d:=K) h (by omega) (by omega) r 0)
  rw [total,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  unfold count
  rwa [show ((K:ℤ)-D-D).toNat=K-2*D by omega] at hh

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

def rad (p : ℕ) := (p/1000000).sqrt
def side (p : ℕ) := 2^30*(p.sqrt+1)
def pad (p : ℕ) := (3000000*p).sqrt+1
noncomputable def small (p : ℕ) [Fact p.Prime] :=
  (box (-(rad p:ℤ)-1) (rad p)).image (fun z => (z.1:ZMod p)/z.2)

variable [Fact p.Prime]

lemma small_card (hp : 1000000≤p) : 1000000* #(small p)≤9*p := by
  have h : #(small p) ≤ #(box (-(rad p:ℤ)-1) (rad p)) := card_image_le
  rw [box_card,show ((rad p:ℤ)-(-↑(rad p)-1)).toNat=2*rad p+1 by omega] at h
  have h₁ : 1≤rad p := Nat.le_sqrt'.mpr (by omega)
  have h₂ : rad p^2≤p/1000000 := Nat.le_sqrt'.mp le_rfl
  nlinarith [Nat.pow_le_pow_left (show 2*rad p+1≤3*rad p by omega) 2,
    show 1000000*(p/1000000)≤p by omega]

lemma small_from_bound (hv : (x:ZMod p)=v*y) (hl : 0<len x y) (h : len x y≤(↑(p/1000000):ℤ)) :
    v ∈ small p := by
  have bound (z : ℤ) (hz : z^2≤(↑(p/1000000):ℤ)) : |z|≤(rad p:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_sqrt'.mpr (show z.natAbs^2≤p/1000000 by
      exact_mod_cast (show (z.natAbs:ℤ)^2≤(↑(p/1000000):ℤ) by simpa))
  have hx := bound x (by unfold len at h; nlinarith)
  have hy := bound y (by unfold len at h; nlinarith)
  have hlt : (rad p:ℤ)<p := by
    have hh : rad p^2≤p/1000000 := Nat.le_sqrt'.mp le_rfl
    have hp := (Fact.out : p.Prime).pos
    have : rad p≤(rad p)^2 := Nat.le_self_pow (by decide) _
    omega
  have nz (a : ℤ) (ha : |a|≤rad p) (h : (a:ZMod p)=0) : a=0 := by
    by_contra hn
    have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hd := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh
    rw [← Int.natCast_natAbs] at ha
    simp at hd
    omega
  have hh : (y:ZMod p)≠0 := by
    intro he
    have ha := nz y hy he
    have hb := nz x hx (by rw [hv,he,mul_zero])
    simp [len,ha,hb] at hl
  rw [abs_le] at hx hy
  refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_Ioc.mpr ?_,mem_Ioc.mpr ?_⟩,?_⟩
  · dsimp;omega
  · dsimp;omega
  dsimp; rw [hv,mul_div_cancel_right₀ _ hh]

lemma large_cover (h : v ∉ small p) : covers v (pad p) := by
  apply cover_of (Fact.out : p.Prime).pos
  intro x y hl hv
  have ht : (p:ℤ)<1000000*len x y := by
    by_contra! he
    have hu : len x y ≤ (↑(p/1000000):ℤ) := by omega
    have hw : (p/1000000:ℕ)<p := by have := (Fact.out : p.Prime).pos;omega
    exact h (small_from_bound hv hl hu)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ht.le (Int.natCast_nonneg p)]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

variable [Fact p.Prime]
noncomputable def dirs (p : ℕ) [Fact p.Prime] := Sieve.bad p \ small p
noncomputable def targets (p K : ℕ) [Fact p.Prime] := (box 0 K).filter fun z => (z.1:ZMod p)/z.2 ∈ dirs p
lemma dirs_card (hp : p%4=3) (hl : side p<p) : 1000000* #(dirs p)≥499991*p := by
  have hu : 1000000≤p := by unfold side at hl; omega
  have ht := small_card hu
  have hh := Sieve.manyBad hp
  unfold dirs
  have hs := card_sdiff_add_card_inter (Sieve.bad p) (small p)
  have ht' : #(Sieve.bad p ∩ small p) ≤ #(small p) := card_le_card inter_subset_right
  omega

lemma within (hK : K<p) (hz : (x,y) ∈ box 0 K) : (y:ZMod p)≠0 := by
  have hy : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hz).2
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have := Int.le_of_dvd hy.1 hd
  omega

lemma ntargets (hK : K<p) : #(targets p K)=∑ v ∈ dirs p, count v K := by
  rw [targets,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro v _
  unfold count fiber
  congr 1
  apply filter_congr
  rintro ⟨x,y⟩ hz
  simp only [value,div_eq_iff (within hK hz),sub_eq_zero]

lemma pad_size (p : ℕ) : 100000*(2*pad p)≤ side p := by
  have h : (3000000*p).sqrt^2 ≤ 3000000*p := Nat.le_sqrt'.mp le_rfl
  have h' : p<(p.sqrt+1)^2 := Nat.lt_succ_sqrt' p
  have h₁ : (3000000*p).sqrt<2048*(p.sqrt+1) := by nlinarith
  unfold pad side; omega

lemma target_lower (hp : p%4=3) (hl : side p<p) :
    4999*(side p)^2 ≤ 10000* #(targets p (side p)) := by
  have h := sum_le_sum (s:=dirs p) (fun v hv =>
    lower (large_cover (mem_sdiff.mp hv).2) (side p))
  rw [sum_const,smul_eq_mul,← mul_sum,← ntargets hl] at h
  have hh := pad_size p
  have hu := dirs_card hp hl
  have h₁ : 99999*side p≤100000*(side p-2*pad p) := by omega
  have ht := Nat.mul_le_mul hu (Nat.pow_le_pow_left h₁ 2)
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  nlinarith only [ht,h,Nat.zero_le (p* #(targets p (side p)))]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

noncomputable def captures (q K : ℕ) :=
  (box 0 K).filter fun z => (z.1:ZMod q)^2+(z.2:ZMod q)^2=0

lemma captures_card (hq : q.Prime) (hs : IsSquare (-1:ZMod q)) (K : ℕ) :
    q * #(captures q K) ≤ 2*(K+2*((3*q).sqrt+1))^2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv⟩ := hs
  have h : captures q K ⊆ fiber v 0 0 K ∪ fiber (-v) 0 0 K := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,he⟩ := mem_filter.mp hz
    change (x:ZMod q)^2+(y:ZMod q)^2=0 at he
    have hh : ((x:ZMod q)-v*y)*((x:ZMod q)- -v*y)=0 := by
      linear_combination he + (y:ZMod q)^2*hv
    rw [mem_union]
    rcases mul_eq_zero.mp hh with hh|hh
    · exact .inl (mem_filter.mpr ⟨hx,hh⟩)
    exact .inr (mem_filter.mpr ⟨hx,hh⟩)
  have hh := Nat.mul_le_mul_left q ((card_le_card h).trans (card_union_le _ _))
  have ha := upper (roots_cover (v:=v) hq.pos (by rw [sq,← hv])) K
  have hb := upper (roots_cover (v:=-v) hq.pos (by rw [neg_sq,sq,← hv])) K
  rw [mul_add] at hh
  unfold count at ha hb
  omega

open scoped Classical in
noncomputable def eligible (p K : ℕ) := (Icc 1 (2*K^2)).filter (Sieve.Eligible p)
lemma eligible_spec : q ∈ eligible p K ↔ Sieve.Eligible p q ∧ q≤2*K^2 := by
  classical
  rw [eligible,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.pos,h.2⟩,h.1⟩⟩

lemma cover [Fact p.Prime] (hK : K<p) :
    targets p K ⊆ (eligible p K).biUnion (fun q => captures q K) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hh,h⟩ := mem_filter.mp hz
  have hv : ¬IsSquare (1+((x:ZMod p)/y)^2) := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hy := within hK hh
  have ht : ¬IsSquare ((x^2+y^2:ℤ):ZMod p) := by
    rintro ⟨s,hs⟩
    apply hv
    refine ⟨s/y,?_⟩
    push_cast at hs
    rw [← sq,div_pow,div_pow]
    field_simp
    linear_combination hs
  obtain ⟨q,hq,hd⟩ := Sieve.normFactor x y ht
  have ha : 0<x ∧ x≤K := mem_Ioc.mp (mem_product.mp hh).1
  have hb : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hh).2
  have hl : q≤2*K^2 := by
    have he := Int.le_of_dvd (show 0<x^2+y^2 by nlinarith [ha.1]) hd
    exact_mod_cast (show (q:ℤ)≤2*(K:ℤ)^2 by nlinarith [ha.1,ha.2,hb.1,hb.2])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact mem_biUnion.mpr ⟨q,eligible_spec.mpr ⟨hq,hl⟩,mem_filter.mpr ⟨hh,hd⟩⟩

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable {s : Finset ℕ}
lemma theta (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N) :
    ∑ q ∈ s, log q ≤ 3*(N:ℝ)/2 := by
  have hs : s ⊆ (Icc 0 N).filter Nat.Prime := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(h q hq).2⟩,(h q hq).1⟩
  have he := Chebyshev.theta_le_log4_mul_x (x:=(N:ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast] at he
  have hl : log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
  apply (sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) N)]
  intro q hq _
  exact log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.pos)

def fringe (q : ℕ) := (3*q).sqrt+1
noncomputable def cost (q : ℕ) := (fringe q:ℝ)*log q/q

lemma fringe_lim (hq : Nat.Prime q) : fringe q^2≤9*q := by
  unfold fringe
  have h : (3*q).sqrt^2≤3*q := Nat.le_sqrt'.mp le_rfl
  nlinarith [hq.two_le,sq_nonneg ((3*q).sqrt:ℤ)]

lemma cost_lim (hq : Nat.Prime q) (h : (N/2)^2<q) : (N:ℝ)*cost q≤9*log q := by
  have hh : N^2≤9*q := by
    have he : N≤2*(N/2)+1 := by omega
    by_cases hv : N/2=0
    · have : N≤1 := by omega
      nlinarith [hq.two_le]
    nlinarith [Nat.pow_le_pow_left (show N≤3*(N/2) by omega) 2]
  have hu : N*fringe q≤9*q := by nlinarith [Nat.mul_le_mul hh (fringe_lim hq)]
  have he : (N:ℝ)*fringe q≤9*q := by exact_mod_cast hu
  have hl : 0≤log q := log_nonneg (by exact_mod_cast hq.pos)
  have hp := hq.pos
  rw [cost,← mul_div_assoc,div_le_iff₀ (by positivity : 0<(q:ℝ))]
  linarith [mul_le_mul_of_nonneg_right he hl]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable {s : Finset ℕ}
lemma cost_top (hn : 0<N) (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N^2 ∧ (N/2)^2<q) :
    ∑ q ∈ s, cost q≤27*(N:ℝ)/2 := by
  have ht := theta (s:=s) (N:=N^2) (fun q hq => ⟨(h q hq).1,(h q hq).2.1⟩)
  have hh := sum_le_sum (s:=s) (fun q hq => cost_lim (h q hq).1 (h q hq).2.2)
  rw [← mul_sum,← mul_sum] at hh
  push_cast at ht
  apply le_of_mul_le_mul_left _ (show 0<(N:ℝ) by positivity)
  linarith

lemma cost_sum (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N^2) :
    ∑ q ∈ s, cost q≤27*(N:ℝ) := by
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with hn|hn
    · subst N
      have he : s=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        have := (h q hq).1.pos
        have := (h q hq).2
        omega
      simp [he]
    have h₁ := ih (N/2) (by omega) (s:=s.filter (fun q => q≤(N/2)^2))
      (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
    have h₂ := cost_top hn (s:=s.filter (fun q => ¬q≤(N/2)^2))
      (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(h q (mem_filter.mp hq).1).2,
        lt_of_not_ge (mem_filter.mp hq).2⟩)
    have he := sum_filter_add_sum_filter_not s (fun q => q≤(N/2)^2) cost
    have hl : 2*((N/2:ℕ):ℝ)≤N := by exact_mod_cast (show 2*(N/2)≤N by omega)
    linarith only [he,h₁,h₂,hl]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
lemma cost_point {A : ℝ} (hA : 0<A) (hq : q ∈ eligible p K) (h : A≤log q) :
    A* #(captures q K) ≤ A*(K:ℝ)^2*(2/q)+8*K*cost q+72*log q := by
  have he := (eligible_spec.mp hq).1
  have hp := he.1.pos
  have hu : (q:ℝ)* #(captures q K) ≤ 2*((K:ℝ)+2*fringe q)^2 := by
    exact_mod_cast captures_card he.1 he.2.1 K
  have ht : (fringe q:ℝ)^2≤9*q := by exact_mod_cast fringe_lim he.1
  apply le_of_mul_le_mul_left _ (show 0<(q:ℝ) by positivity)
  have hv := mul_le_mul_of_nonneg_left h (show 0≤(K:ℝ)*fringe q by positivity)
  have hw := mul_le_mul_of_nonneg_left h (show 0≤(q:ℝ) by positivity)
  rw [cost]
  have hr : (q:ℝ)*(A*(K:ℝ)^2*(2/q)+8*K*((fringe q:ℝ)*log q/q)+72*log q)=
      2*A*K^2+8*(K:ℝ)*fringe q*log q+72*(q:ℝ)*log q := by field_simp
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hu hA.le,hv,hw,mul_le_mul_of_nonneg_left ht hA.le]

lemma cost_total [Fact p.Prime] {A : ℝ} (hA : 0<A) (hK : K<p)
    (h : ∀ q ∈ eligible p K, A≤log q) :
    A* #(targets p K) ≤ A*(K:ℝ)^2*(∑ q ∈ eligible p K, 2/(q:ℝ))+648*K^2 := by
  have hh : #(targets p K) ≤ ∑ q ∈ eligible p K, #(captures q K) :=
    (card_le_card (cover hK)).trans card_biUnion_le
  have hu : (#(targets p K):ℝ) ≤ ∑ q ∈ eligible p K, (#(captures q K):ℝ) := by exact_mod_cast hh
  have hv := mul_le_mul_of_nonneg_left hu hA.le
  rw [mul_sum] at hv
  have ht := hv.trans (sum_le_sum (fun q hq => cost_point hA hq (h q hq)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  have h₁ := theta (N:=2*K^2) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).2⟩)
  have h₂ := cost_sum (N:=2*K) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,by nlinarith [(eligible_spec.mp hq).2]⟩)
  push_cast at h₁ h₂
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) K)]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
lemma log_ratio : log ((1000:ℝ)/607) ≤ 4999/10000 := by
  have hh : ((16487:ℝ)/10000)^2≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht := Real.log_le_log (by norm_num) hh
  rw [Real.log_pow,Real.log_exp] at ht
  norm_num at ht
  have he : log ((1000:ℝ)/607)=log (16487/10000)+log (10000000/(607*16487)) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000000/(607*16487))]

lemma slope {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    A*log (B/A)≤(4999/10000-1)*A+607*B/1000 := by
  have he : log (B/A)=log ((1000:ℝ)/607)+log (607*B/(1000*A)) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1;field_simp
  rw [he]
  have h := log_le_sub_one_of_pos (by positivity : 0<607*B/(1000*A))
  have hh := mul_le_mul_of_nonneg_left (add_le_add log_ratio h) hA.le
  apply hh.trans
  apply le_of_eq
  field_simp
  ring

lemma side_pos (p : ℕ) : 0< side p := by unfold side; positivity

lemma side_limit (hp : 0<p) : 2*(side p)^2≤2^63*p := by
  have ht : (p.sqrt+1)^2 ≤ 4*p := by
    have hh : 1≤p.sqrt := Nat.le_sqrt'.mpr (by omega)
    nlinarith [Nat.pow_le_pow_left (show p.sqrt+1≤2*p.sqrt by omega) 2,
      show p.sqrt^2≤p from Nat.le_sqrt'.mp le_rfl]
  unfold side
  rw [mul_pow]
  linarith

lemma side_log (hp : 0<p) : log ((↑(2*(side p)^2:ℕ)):ℝ) ≤ log p+44 := by
  have he : ((2*(side p)^2:ℕ):ℝ)≤2^63*p := by exact_mod_cast side_limit hp
  have hs := side_pos p
  have hh := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  push_cast
  linarith [Real.log_two_lt_d9]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable [Fact p.Prime] {Y : ℕ}

lemma box_gap (hK : K<p) (hY : 2≤Y) (hX : Y≤2*K^2)
    (h₀ : 4999*K^2 ≤ 10000* #(targets p K))
    (h : ∀ q ∈ eligible p K, Y<q) :
    log Y ≤ 607/1000*log ((2*K^2:ℕ):ℝ)+677 := by
  have hB := log_pos (show (1:ℝ)<((2*K^2:ℕ):ℝ) by exact_mod_cast (show 1<2*K^2 by omega))
  by_cases hA : 0<log Y-29
  case neg => linarith
  have hh := Sieve.reciprocals (s:=eligible p K) hY hX hA (fun q hq =>
    ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).1.2.1,h q hq,(eligible_spec.mp hq).2⟩)
  have h₁ : ∀ q ∈ eligible p K, log Y-29 ≤ log q := by
    intro q hq
    have ht := log_le_log (show 0<(Y:ℝ) by exact_mod_cast (show 0<Y by omega))
      (show (Y:ℝ)≤q by exact_mod_cast (h q hq).le)
    linarith
  have ht := cost_total hA hK h₁
  have h₂ : (4999:ℝ)*K^2 ≤ 10000* #(targets p K) := by exact_mod_cast h₀
  have hk : 0<K := by by_contra! hn; have he : K=0 := (by omega);simp [he] at hX;omega
  have hk' : 0<(K:ℝ)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left h₂ hA.le
  have hv := mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hk'.le)
  have he : (4999/10000)*(log Y-29) ≤
      (log Y-29)*log (log ((2*K^2:ℕ):ℝ)/(log Y-29))+648 := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [ht,hu,hv]
  linarith only [he,slope hA hB]

lemma exists_eligible (hp : p%4=3) (hl : side p<p) : (eligible p (side p)).Nonempty := by
  by_contra! h
  have hu := cover hl
  have hz : targets p (side p)=∅ := by simpa [h] using hu
  have ht := target_lower hp hl
  rw [hz,card_empty] at ht
  nlinarith [side_pos p]

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable [Fact p.Prime]

theorem small_prime (hp : p%8=7) (hl : side p<p) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤607/1000*log p+706 := by
  have h₄ : p%4=3 := by omega
  have hs := exists_eligible h₄ hl
  let q := (eligible p (side p)).min' hs
  have hq : q ∈ eligible p (side p) := min'_mem _ _
  obtain ⟨he,ht⟩ := eligible_spec.mp hq
  have hu := Sieve.lower_prime hp he
  have hh : ∀ k ∈ eligible p (side p), q-1<k := fun k hk =>
    lt_of_lt_of_le (by omega : q-1<q) (min'_le _ _ hk)
  have h₁ := box_gap hl (by omega : 2≤q-1) (by omega) (target_lower h₄ hl) hh
  have h₂ : log (2*(q:ℝ)) ≤ log ((q-1:ℕ):ℝ)+2 := by
    have hq' : 0<q := by omega
    have h₃ : 2*(q:ℝ) ≤ 3*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      linarith [show (5:ℝ)≤q by exact_mod_cast hu]
    have hv := log_le_log (by positivity) h₃
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by exact_mod_cast (show q-1≠0 by omega))] at hv
    linarith [Real.log_three_lt_d9]
  exact ⟨q,he,by linarith only [h₁,h₂,side_log (Fact.out : p.Prime).pos]⟩

theorem saving (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤607/1000*log p+706 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  by_cases hl : side p<p
  · obtain ⟨q,he,ht⟩ := small_prime hp hl
    have h : ∃ m : ℕ, 0< m ∧ m≤2*q ∧ Good (p*m) := by
      rcases lt_or_ge q p with hq|hq
      · have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
        obtain ⟨a,b,hf,hb⟩ := Sieve.leastEdge h₂ he
        obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
        exact ⟨m,hm,by omega,ofZeroCross hz⟩
      exact ⟨p,h₀,by omega,ofTwoSquares (u:=p) (v:=0) (by ring)⟩
    obtain ⟨m,hm,hb,hg⟩ := h
    exact ⟨m,hm,(log_le_log (by positivity) (by exact_mod_cast hb)).trans ht,hg⟩
  have ht : p≤2^63 := by
    have h : p^2≤2^63*p := (Nat.pow_le_pow_left (le_of_not_gt hl) 2).trans (by
      linarith [side_limit h₀,sq_nonneg (side p)])
    rw [sq] at h
    exact Nat.le_of_mul_le_mul_right h h₀
  have he := log_le_log (by positivity : 0<(p:ℝ))
    (by exact_mod_cast ht : (p:ℝ)≤2^63)
  rw [log_pow] at he
  norm_num at he
  exact ⟨p,h₀,by linarith [Real.log_two_lt_d9],ofTwoSquares (u:=p) (v:=0) (by ring)⟩

end FourSquareRefinement.Boxes

namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

lemma twice (hP : P≠0) (hx : P.IsRoot x) (hd : (derivative P).IsRoot x) :
    1<rootMultiplicity x P := by
  apply (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).mpr
  intro i hi
  interval_cases i
  · exact hx
  exact hd

lemma drop [CharP F p] (hP : P≠0) (hf : f.eval x≠0) (hx : P.IsRoot x)
    (hr : rootMultiplicity x P<p) :
    f*derivative P≠0 ∧
    rootMultiplicity x (f*derivative P)=rootMultiplicity x P-1 := by
  have hp := (rootMultiplicity_pos hP).mpr hx
  have hz : (rootMultiplicity x P : F) ∈ nonZeroDivisors F := by
    rw [mem_nonZeroDivisors_iff_ne_zero,Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt hp hr
  have ht := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hx hz
  have h₁ : derivative P≠0 := by
    intro he
    have hh := twice hP hx (by rw [he];simp)
    rw [he,rootMultiplicity_zero] at ht
    omega
  have h₂ : f≠0 := by intro he; simp [he] at hf
  have hu := mul_ne_zero h₂ h₁
  refine ⟨hu,?_⟩
  have hh : rootMultiplicity x f=0 := Nat.eq_zero_of_not_pos (mt (rootMultiplicity_pos h₂).mp hf)
  rw [rootMultiplicity_mul hu,hh,zero_add,ht]

noncomputable def iter (f : F[X]) (l : ℕ) (P : F[X]) := (fun A => f*derivative A)^[l] P

lemma multiplicity [CharP F p] (hD : D≤p) (hP : P≠0) (hf : f.eval x≠0)
    (hv : ∀ l<D, (iter f l P).eval x=0) : D≤rootMultiplicity x P := by
  induction D generalizing P with
  | zero => omega
  | succ D ih =>
    have hx : P.IsRoot x := hv 0 (by omega)
    by_contra! h
    obtain ⟨hne,he⟩ := drop (p:=p) hP hf hx (by omega)
    have ht := ih (by omega) hne (fun l hl => by
      simpa only [iter,Function.iterate_succ_apply] using hv (l+1) (by omega))
    have := (rootMultiplicity_pos hP).mpr hx
    omega

lemma count (S : Finset F) (hD : 0<D) (hP : P≠0)
    (h : ∀ x∈S, D≤rootMultiplicity x P) : S.card*D≤P.natDegree := by
  classical
  have hs : S⊆P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hP,← rootMultiplicity_pos hP]
    exact lt_of_lt_of_le hD (h x hx)
  calc S.card*D
    _ = ∑ _x∈S, D := by simp
    _ ≤ ∑ x∈S, P.roots.count x := sum_le_sum (fun x hx => by rw [count_roots]; exact h x hx)
    _ ≤ ∑ x∈P.roots.toFinset, P.roots.count x := sum_le_sum_of_subset hs
    _ ≤ P.natDegree := by rw [Multiset.toFinset_sum_count_eq];exact card_roots' _

end FourSquareRefinement.Stepanov

namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

abbrev Ix (r s : ℕ) := Fin r × Fin s × Fin 2

def wt (Q h : ℕ) (a : Ix r s) := Q*a.1.val+a.2.1.val+a.2.2.val*h

lemma wt_inj (hQ : 2*h≤Q) (hs : s≤h) :
    Function.Injective (wt (r:=r) (s:=s) Q h) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  have hu (a : Fin 2) : a.val*h=0 ∨ a.val*h=h := by
    fin_cases a <;> simp
  simp only [wt] at he
  have hi : i=i' := by
    have : Q*i.val<Q*i'.val+Q ∧ Q*i'.val<Q*i.val+Q := by
      have := hu k;have := hu k';omega
    rw [← Nat.mul_succ,← Nat.mul_succ] at this
    exact Fin.ext (by
      have h₁ := Nat.lt_of_mul_lt_mul_left this.1
      have h₂ := Nat.lt_of_mul_lt_mul_left this.2
      omega)
  subst i'
  fin_cases k <;> fin_cases k' <;> simp at he ⊢ <;> omega

noncomputable def term (Q h : ℕ) (f : F[X]) (a : Ix r s) :=
  X^(Q*a.1.val)*f^(a.2.2.val*h)*X^a.2.1.val

lemma split_term (a : Ix r s) (g : F[X]) :
    term Q h (X*g) a=X^(wt Q h a)*g^(a.2.2.val*h) := by
  unfold term wt
  rw [mul_pow,pow_add,pow_add]
  ring

lemma order_eq (a : Ix r s) {g : F[X]} (hg : g.eval 0≠0) :
    (term Q h (X*g) a).coeff (wt Q h a)≠0 := by
  rw [split_term,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_pow]
  exact pow_ne_zero _ hg

lemma order_lt (a : Ix r s) (g : F[X]) {n : ℕ} (hn : n<wt Q h a) :
    (term Q h (X*g) a).coeff n=0 := by
  rw [split_term,coeff_X_pow_mul',if_neg (not_le.mpr hn)]

end FourSquareRefinement.Stepanov

namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def blend (c : Ix r s → F) (T : Ix r s → F[X]) :=
  ∑ a, C (c a)*T a

lemma blend_ne (hQ : 2*h≤Q) (hs : s≤h) {g : F[X]} (hg : g.eval 0≠0)
    {c : Ix r s → F} (hc : c≠0) :
    blend c (term Q h (X*g))≠0 := by
  classical
  let S := univ.filter (fun a => c a≠0)
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := S.exists_min_image (wt Q h) hn
  intro he
  have hz := congrArg (fun P : F[X] => P.coeff (wt Q h a)) he
  simp only [blend,finsetSum_coeff,coeff_C_mul,coeff_zero] at hz
  rw [sum_eq_single a] at hz
  · exact (mul_ne_zero (mem_filter.mp ha).2 (order_eq a hg)) hz
  · intro b hb hne
    by_cases he : c b=0
    · rw [he,zero_mul]
    have ht := hl b (mem_filter.mpr ⟨hb,he⟩)
    have hh := lt_of_le_of_ne ht (fun h => hne (wt_inj hQ hs h.symm))
    rw [order_lt _ _ hh,mul_zero]
  simp

lemma blend_le {c : Ix r s → F} {T : Ix r s → F[X]} {N : ℕ}
    (ht : ∀ a, (T a).natDegree≤N) : (blend c T).natDegree≤N := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_mul_le.trans;rw [natDegree_C,zero_add];exact ht a

end FourSquareRefinement.Stepanov

namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def turn (f : F[X]) (k : ℕ) (A : F[X]) :=
  f*derivative A+C (k:F)*derivative f*A

lemma prod_rule (f : F[X]) (k : ℕ) :
    f*derivative (f^k)=f^k*C (k:F)*derivative f := by
  cases k
  · simp
  rw [derivative_pow_succ,pow_succ,Nat.cast_succ]
  ring

lemma turn_deriv (hQ : (Q:F)=0) (i k : ℕ) (A : F[X]) :
    f*derivative (X^(Q*i)*f^k*A)=X^(Q*i)*f^k*turn f k A := by
  have he : derivative ((X:F[X])^(Q*i))=0 := by simp [derivative_pow,hQ]
  rw [derivative_mul,derivative_mul,he,turn]
  linear_combination X^(Q*i)*A*prod_rule f k

lemma iter_step (f A : F[X]) (l : ℕ) :
    iter f (l+1) A=f*derivative (iter f l A) := Function.iterate_succ_apply' _ _ _

lemma iter_term (hQ : (Q:F)=0) (a : Ix r s) (l : ℕ) :
    iter f l (term Q h f a)=X^(Q*a.1.val)*f^(a.2.2.val*h)*
      (turn f (a.2.2.val*h))^[l] (X^a.2.1.val) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [iter_step,ih,turn_deriv hQ,Function.iterate_succ_apply']

lemma iter_blend (c : Ix r s → F) (T : Ix r s → F[X]) (l : ℕ) :
    iter f l (blend c T)=blend c (fun a => iter f l (T a)) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter_step,ih,blend,derivative_sum,mul_sum,blend]
    apply sum_congr rfl
    intro a _
    rw [iter_step,derivative_mul,derivative_C]
    ring

end FourSquareRefinement.Stepanov

namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def row (f : F[X]) (h : ℕ) (e : F) (l : ℕ) (a : Ix r s) :=
  X^a.1.val*C (e^a.2.2.val)*(turn f (a.2.2.val*h))^[l] (X^a.2.1.val)

lemma row_eval (hQ : (Q:F)=0) (hx : x^Q=x) (he : f.eval x^h=e) (l : ℕ)
    (c : Ix r s → F) :
    (iter f l (blend c (term Q h f))).eval x=(blend c (row f h e l)).eval x := by
  rw [iter_blend,blend,blend,eval_finsetSum,eval_finsetSum]
  apply sum_congr rfl
  intro a _
  simp only [iter_term hQ,row,eval_mul,eval_X,eval_C,eval_pow,pow_mul,hx]
  rw [← he,← pow_mul,mul_comm _ h,pow_mul]

lemma choose_coeff [Fintype F] {N : ℕ} (hd : D*N<r*s*2)
    (T : ℕ → Ix r s → F[X]) (ht : ∀ l<D, ∀ a, (T l a).natDegree<N) :
    ∃ c : Ix r s → F, c≠0 ∧ ∀ l<D, blend c (T l)=0 := by
  classical
  let v := fun (c : Ix r s → F) (a : Fin D × Fin N) =>
    (blend c (T a.1)).coeff a.2
  have hc : Fintype.card (Fin D × Fin N → F)<Fintype.card (Ix r s → F) := by
    simp only [Fintype.card_fun,Ix,Fintype.card_prod,Fintype.card_fin]
    rw [← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hd
  obtain ⟨a,b,hne,hab⟩ := Fintype.exists_ne_map_eq_of_card_lt v hc
  refine ⟨a-b,sub_ne_zero.mpr hne,?_⟩
  intro l hl
  ext n
  rw [coeff_zero]
  by_cases hn : n<N
  · have he := congrFun hab (⟨l,hl⟩,⟨n,hn⟩)
    change (blend a (T l)).coeff n=(blend b (T l)).coeff n at he
    simp only [blend,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib,coeff_sub] at he ⊢
    exact sub_eq_zero.mpr he
  have hN : 0<N := by
    have hr : 0<r := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hd))
    have hs : 0<s := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hd))
    exact lt_of_le_of_lt (Nat.zero_le _) (ht l hl (⟨0,hr⟩,⟨0,hs⟩,0))
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (blend_le (N:=N-1) (fun i => by have := ht l hl i;omega)) (by omega)

end FourSquareRefinement.Stepanov

namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

noncomputable def χ (x : F) : ℝ := quadraticChar F x

lemma chi_mul (x y : F) : χ (x*y)=χ x*χ y := by unfold χ;rw [map_mul,Int.cast_mul]

lemma chi_zero : χ (0:F)=0 := by simp [χ]
lemma cases' (x : F) : χ x=0 ∨ χ x=1 ∨ χ x= -1 := by
  by_cases hx : x=0
  · exact .inl (hx ▸ chi_zero)
  rcases quadraticChar_dichotomy hx with h|h <;> simp [χ,h]

lemma abs_le (x : F) : |χ x|≤1 := by
  rcases cases' x with h|h|h <;> rw [h] <;> norm_num

lemma chi_eq_zero : χ x=0 ↔ x=0 := by unfold χ;rw [Int.cast_eq_zero,quadraticChar_eq_zero_iff]

lemma sum_estimate (f : F[X]) (hn : f≠0) :
    (∑ x : F, χ (f.eval x))+Fintype.card F ≤
      2*((univ.filter (fun x => χ (f.eval x)=1)).card:ℝ)+f.natDegree := by
  let S := univ.filter (fun x => χ (f.eval x)=1)
  let T := univ.filter (fun x => f.eval x=0)
  have ht : T.card≤f.natDegree := by
    apply (card_le_card (t:=f.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans (card_roots' _)
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hn]
    exact (mem_filter.mp hx).2
  have hu : (∑ x : F, (χ (f.eval x)+1)) ≤
      ∑ x : F, ((if χ (f.eval x)=1 then (2:ℝ) else 0)+(if f.eval x=0 then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    by_cases hx : f.eval x=0
    · simp [hx,chi_zero]
    rcases cases' (f.eval x) with h|h|h
    · exact (hx (chi_eq_zero.mp h)).elim
    · simp [hx,h];norm_num
    norm_num [hx,h]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,
    ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hu
  change _ ≤ 2*(S.card:ℝ)+_
  change _ ≤ (S.card:ℝ)*2+T.card at hu
  linarith [show (T.card:ℝ)≤f.natDegree by exact_mod_cast ht]

end FourSquareRefinement.Moment

namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

variable [CharP F p]

lemma chi_power (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (hx : χ x=1) : x≠0 ∧ x^((p^2-1)/2)=1 := by
  have h₂ : ringChar F≠2 := by rw [ringChar.eq F p];omega
  have h : quadraticChar F x=1 := by unfold χ at hx;exact_mod_cast hx
  have he := quadraticChar_eq_pow_of_char_ne_two' h₂ x
  have hs : p^2%2=1 := by rw [sq,Nat.mul_mod,ho]
  rw [hc,h,Int.cast_one,show p^2/2=(p^2-1)/2 by omega] at he
  exact ⟨fun hz => by rw [hz,chi_zero] at hx;norm_num at hx, he.symm⟩

end FourSquareRefinement.Moment

namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

noncomputable def win (V : Finset F) (x : F) := ∑ a∈V, χ (x+a)

end FourSquareRefinement.Moment

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

abbrev Pair := ℤ × ℤ

def zn (z : Pair) := z.1^2+z.2^2

def prod (z w : Pair) : Pair := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)

def pt (i : F) (z : Pair) := (z.1:F)+z.2*i

lemma zn_prod (z w : Pair) : zn (prod z w)=zn z*zn w := by
  simp only [zn,prod]
  ring

lemma pt_prod (hi : i^2= -1) (z w : Pair) :
    pt i (prod z w)=pt i z*pt i w := by
  unfold pt prod
  dsimp
  push_cast
  linear_combination -(z.2:F)*w.2*hi

lemma pt_add (i : F) (z w : Pair) :
    pt i (z+w)=pt i z+pt i w := by simp [pt];ring

lemma pt_norm (hi : i^2= -1) (z : Pair) :
    pt i z*((z.1:F)-z.2*i)=(zn z:F) := by
  unfold pt zn
  push_cast
  linear_combination -(z.2:F)^2*hi

variable [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
lemma i_pow (hp : p%4=3) (hi : i^2= -1) : i^p= -i := by
  have he : i^4=1 := by rw [show 4=2*2 by decide,pow_mul,hi];ring
  calc
    _ = i^(4*(p/4)+3) := by congr 1;omega
    _ = _ := by rw [pow_add,pow_mul,he,one_pow,one_mul,show 3=2+1 by decide,
                    pow_succ,hi,neg_one_mul]

lemma conjugate (hp : p%4=3) (hi : i^2= -1) (z : Pair) :
    pt i z^p=(z.1:F)-z.2*i := by
  rw [← frobenius_def,pt,map_add,map_mul,map_intCast,map_intCast,frobenius_def,
    i_pow hp hi]
  ring

lemma small_eq (hp : p%4=3) (hi : i^2= -1) (he : pt i z=pt i w)
    (hx : |z.1-w.1|<p) (hy : |z.2-w.2|<p) : z=w := by
  have hz := congrArg (fun a : F => a^p) he
  rw [conjugate hp hi,conjugate hp hi] at hz
  unfold pt at he
  have h₂ : (2:F)≠0 := by
    rw [← Nat.cast_ofNat (R:=F) (n:=2),Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by change 2<p;omega)
  have h₀ : i≠0 := by intro h; simp [h] at hi
  have h₁ : ((z.1-w.1:ℤ):F)=0 := by
    apply mul_left_cancel₀ h₂
    push_cast
    linear_combination he+hz
  have h₃ : ((z.2-w.2:ℤ):F)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₂ h₀)
    push_cast
    linear_combination he-hz
  rw [CharP.intCast_eq_zero_iff F p] at h₁ h₃
  rw [abs_lt] at hx hy
  exact Prod.ext (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by omega)))
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₃ (by omega)))

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

def bounded (K : ℕ) (z : Pair) := |z.1|≤K ∧ |z.2|≤K

lemma box_bound (hz : z∈Boxes.box 0 K) : bounded K z := by
  simp only [Boxes.box,mem_product,mem_Ioc] at hz
  unfold bounded
  rw [_root_.abs_le,_root_.abs_le]
  omega

lemma bound_norm (hz : bounded K z) : zn z ≤ 2*(K:ℤ)^2 := by
  unfold zn
  have hx := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hz.2 2
  rw [sq_abs] at hx hy
  linarith

lemma prod_bound (hz : bounded K z) (hu : bounded U u) :
    bounded (2*K*U) (prod z u) := by
  have hh {a b : ℤ} (ha : |a|≤K) (hb : |b|≤U) : |a*b|≤(K:ℤ)*U := by
    rw [abs_mul];gcongr
  simp only [prod,bounded,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · exact (abs_sub _ _).trans (by linarith [hh hz.1 hu.1,hh hz.2 hu.2])
  exact (abs_add_le _ _).trans (by linarith [hh hz.1 hu.2,hh hz.2 hu.1])

variable [Fact p.Prime] [CharP F p]

lemma bounded_inj (hp : p%4=3) (hi : i^2= -1) (hk : 2*K<p) (hz : bounded K z)
    (hw : bounded K w) (he : pt i z=pt i w) : z=w := by
  apply small_eq hp hi he
  · exact (abs_sub _ _).trans_lt (by have := hz.1;have := hw.1;omega)
  exact (abs_sub _ _).trans_lt (by have := hz.2;have := hw.2;omega)

lemma box_nonzero (hp : p%4=3) (hi : i^2= -1) (hk : 2*K<p)
    (hz : z∈Boxes.box 0 K) : pt i z≠0 := by
  intro he
  have hh := bounded_inj hp hi hk (box_bound hz) (w:=(0,0)) (by simp [bounded])
    (by simpa [pt] using he)
  simp [hh,Boxes.box] at hz

lemma pow_norm (hp : p%4=3) (hi : i^2= -1) (z : Pair) :
    pt i z^(p+1)=(zn z:F) := by
  rw [pow_succ',conjugate hp hi,pt_norm hi]
  
variable [Fintype F] [DecidableEq F]
lemma square_of_norm (hc : Fintype.card F=p^2) (hp : p%4=3) (hi : i^2= -1)
    (hz : pt i z≠0) (he : IsSquare (zn z:ZMod p)) : χ (pt i z)=1 := by
  have h₁ : (zn z:F)≠0 := by rw [← pow_norm hp hi];exact pow_ne_zero _ hz
  have hn : (zn z:ZMod p)≠0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h₁ ((CharP.intCast_eq_zero_iff F p _).mpr h)
  have ht := (FiniteField.isSquare_iff (by rw [ringChar.eq (ZMod p) p];omega) hn).mp he
  rw [ZMod.card] at ht
  have ht' := congrArg (ZMod.castHom (dvd_refl p) F) ht
  rw [map_pow,map_intCast,map_one,← pow_norm hp hi,← pow_mul] at ht'
  have h₂ : ringChar F≠2 := by rw [ringChar.eq F p];omega
  have hh : p^2/2=(p+1)*(p/2) := by
    have : p=2*(p/2)+1 := by omega
    have h : p^2=2*((p+1)*(p/2))+1 := by linear_combination (p+1)*this
    omega
  unfold χ
  rw [quadraticChar_eq_pow_of_char_ne_two h₂ hz,hc,hh,if_pos ht',Int.cast_one]

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

structure Supply (U : ℕ) where
  primes : Finset ℕ
  elt : ℕ → Pair
  prime : ∀ q∈primes, Nat.Prime q
  norm : ∀ q∈primes, zn (elt q)=q
  bound : ∀ q∈primes, bounded U (elt q)

variable (A : Supply U)

noncomputable def keep (S : Finset Pair) :=
  (S ×ˢ A.primes).filter fun zq => ¬ (zq.2:ℤ) ∣ zn zq.1

def ratio (i : F) (zq : Pair × ℕ) := pt i zq.1/pt i (A.elt zq.2)

variable [Fact p.Prime] [CharP F p]

lemma elt_ne (hp : p%4=3) (hi : i^2= -1) (hu : 2*U<p) (hq : q∈A.primes) :
    pt i (A.elt q)≠0 := by
  intro he
  have hh := bounded_inj hp hi hu (A.bound q hq) (w:=(0,0)) (by simp [bounded])
    (by simpa [pt] using he)
  have h := A.norm q hq
  rw [hh] at h
  simp [zn] at h
  have := (A.prime q hq).pos
  omega

lemma ratio_inj (hp : p%4=3) (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p)
    (hku : 2*(2*K*U)<p) {S : Finset Pair} (hs : S⊆Boxes.box 0 K) :
    Set.InjOn (ratio A i) (keep A S) := by
  rintro ⟨z,q⟩ hz ⟨w,r⟩ hw he
  simp only [mem_coe,keep,mem_filter,mem_product] at hz hw
  have hq := hz.1.2
  have hr := hw.1.2
  have h₁ := box_bound (hs hz.1.1)
  have h₂ := box_bound (hs hw.1.1)
  change pt i z/pt i (A.elt q)=pt i w/pt i (A.elt r) at he
  have hf := (div_eq_div_iff (elt_ne A hp hi hu hq) (elt_ne A hp hi hu hr)).mp he
  rw [← pt_prod hi,← pt_prod hi] at hf
  have hn := congrArg zn (bounded_inj hp hi hku (prod_bound h₁ (A.bound r hr))
    (prod_bound h₂ (A.bound q hq)) hf)
  rw [zn_prod,zn_prod,A.norm q hq,A.norm r hr] at hn
  have hd : (q:ℤ) ∣ zn z*r := by rw [hn];exact dvd_mul_left _ _
  have hh := (Nat.prime_iff_prime_int.mp (A.prime q hq)).dvd_mul.mp hd
  have hqr := (Nat.prime_dvd_prime_iff_eq (A.prime q hq) (A.prime r hr)).mp
    (Int.natCast_dvd_natCast.mp (hh.resolve_left hz.2))
  subst r
  have he' := (div_left_inj' (elt_ne A hp hi hu hq)).mp he
  exact Prod.ext (bounded_inj hp hi hk h₁ h₂ he') rfl

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

variable (A : Supply U) {S : Finset Pair}

lemma box_zn (hz : z∈Boxes.box 0 K) : 0<zn z ∧ (zn z).natAbs≤2*K^2 := by
  have h₁ := bound_norm (box_bound hz)
  have h₂ : 0<z.1 := (mem_Ioc.mp (mem_product.mp hz).1).1
  have h₃ : 0<zn z := by unfold zn;positivity
  refine ⟨h₃,?_⟩
  have hh : zn z≤((2*K^2:ℕ):ℤ) := by push_cast;exact h₁
  omega

lemma few_drops (hm : 1<M) (hk : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hz : z∈Boxes.box 0 K) : (A.primes.filter fun q : ℕ => (q:ℤ) ∣ zn z).card≤4 := by
  let P := A.primes.filter fun q : ℕ => (q:ℤ) ∣ zn z
  have hn := box_zn hz
  have hs : P⊆(zn z).natAbs.primeFactors := by
    intro q hq
    obtain ⟨hu,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨A.prime q hu,by simpa using Int.natAbs_dvd_natAbs.mpr hd,
      by omega⟩
  have hd := (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd (zn z).natAbs)
  have hv : M^P.card≤(zn z).natAbs := by
    apply le_trans _ (Nat.le_of_dvd (by omega) hd)
    rw [← prod_const]
    exact prod_le_prod' (fun q hq => (ha q (mem_filter.mp hq).1).le)
  change P.card≤4
  exact le_of_not_gt (fun h => (hk.not_ge ((Nat.pow_le_pow_right (by omega) h.le).trans
    (hv.trans hn.2))))

lemma keep_sub (S : Finset Pair) : keep A S⊆S ×ˢ A.primes := filter_subset _ _

lemma loss (hm : 1<M) (hk : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hs : S⊆Boxes.box 0 K) : ((S ×ˢ A.primes) \ keep A S).card≤S.card*4 := by
  let B := fun z => (A.primes.filter (fun q : ℕ => (q:ℤ) ∣ zn z)).image (fun q => (z,q))
  have he : (S ×ˢ A.primes) \ keep A S ⊆ S.biUnion B := by
    rintro ⟨z,q⟩ hh
    obtain ⟨hz,hq⟩ := mem_product.mp (mem_sdiff.mp hh).1
    refine mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,rfl⟩⟩
    by_contra h
    exact (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hq⟩,h⟩)
  apply ((card_le_card he).trans card_biUnion_le).trans
  have heq : S.card*4=∑ _z∈S, (4:ℕ) := by simp
  rw [heq]
  exact sum_le_sum (fun z hz => card_image_le.trans (few_drops A hm hk ha (hs hz)))

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

noncomputable def fieldBox (i : F) (V : ℕ) := (Boxes.box 0 V).image (pt i)
noncomputable def block (i : F) (V : ℕ) (e : Pair × ℕ) :=
  ∑ v∈Boxes.box 0 V, χ (pt i (e.1+prod (A.elt e.2) v))

lemma box_card (V : ℕ) : (Boxes.box 0 V).card=V^2 := by
  simp [Boxes.box,Int.card_Ioc,sq]

omit [Fintype F] [DecidableEq F] in
lemma shift_inj (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) :
    Set.InjOn (pt i) (Boxes.box 0 V) :=
  fun _ hz _ hw => bounded_inj hp hi hv (box_bound hz) (box_bound hw)

omit [Fintype F] in
lemma field_card (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) :
    (fieldBox i V).card=V^2 := by
  rw [fieldBox,card_image_of_injOn (shift_inj hp hi hv),box_card]

lemma block_bound (i : F) (e : Pair × ℕ) : block A i V e≤(V:ℝ)^2 := by
  unfold block
  calc
    _ ≤ ∑ _v∈Boxes.box 0 V, (1:ℝ) :=
      sum_le_sum (fun _ _ => (le_abs_self _).trans (Moment.abs_le _))
    _ = _ := by simp [box_card]

lemma from_block (hp : p%4=3) (hi : i^2= -1) (hv : 2*V<p) (hu : 2*U<p)
    {e : Pair × ℕ} (he : e∈S ×ˢ A.primes) :
    block A i V e ≤ |win (fieldBox i V) (ratio A i e)| := by
  have hn := elt_ne A hp hi hu (mem_product.mp he).2
  have hh : block A i V e=χ (pt i (A.elt e.2))*win (fieldBox i V) (ratio A i e) := by
    rw [block,win,fieldBox,sum_image (shift_inj hp hi hv),mul_sum]
    apply sum_congr rfl
    intro v _
    rw [pt_add,pt_prod hi,← chi_mul,mul_add,ratio,mul_div_cancel₀ _ hn]
  rw [hh]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (Moment.abs_le _))

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

open scoped Classical in
noncomputable def outliers (p K : ℕ) [Fact p.Prime] :=
  (Boxes.box 0 K).filter fun z => ¬IsSquare (zn z:ZMod p)

lemma sum_at (hc : Fintype.card F=p^2) (hp : p%4=3)
    (hi : i^2= -1) (hk : 2*K<p) (d : Pair) (hs : ∀ z∈S, z+d∈Boxes.box 0 K) :
    (S.card:ℝ)-2*(outliers p K).card ≤ ∑ z∈S, χ (pt i (z+d)) := by
  classical
  let T := S.filter fun z => ¬IsSquare (zn (z+d):ZMod p)
  have ht : T.card≤(outliers p K).card := by
    apply card_le_card_of_injOn (fun z => z+d)
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hs z hz,h⟩
    exact (add_left_injective d).injOn
  have hh : (∑ z∈S, (1-(if ¬IsSquare (zn (z+d):ZMod p) then (2:ℝ) else 0))) ≤
      ∑ z∈S, χ (pt i (z+d)) := by
    apply sum_le_sum
    intro z hz
    split
    · linarith [(_root_.abs_le.mp (Moment.abs_le (pt i (z+d)))).1]
    next h =>
      rw [square_of_norm hc hp hi (box_nonzero hp hi hk (hs z hz)) (not_not.mp h)]
      simp
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  change (S.card:ℝ)*1-T.card*2≤_ at hh
  linarith only [hh, show (T.card:ℝ)≤(outliers p K).card by exact_mod_cast ht]

lemma triple_bound (S : Finset Pair) (P : Finset ℕ) (T : Finset Pair)
    (f : Pair → ℕ → Pair → ℝ) (c : ℝ)
    (hf : ∀ q∈P, ∀ v∈T, c≤∑ z∈S, f z q v) :
    c*P.card*T.card ≤ ∑ e∈S ×ˢ P, ∑ v∈T, f e.1 e.2 v := by
  rw [sum_product,sum_comm]
  have he : ∑ _q∈P, ∑ _v∈T, c = c*P.card*T.card := by
    simp only [sum_const,nsmul_eq_mul];ring
  rw [← he]
  apply sum_le_sum
  intro q hq
  rw [sum_comm (s:=S)]
  exact sum_le_sum (hf q hq)

lemma sum_lower (hc : Fintype.card F=p^2) (hp : p%4=3)
    (hi : i^2= -1) (hk : 2*K<p)
    (hs : ∀ z∈S, ∀ d, bounded (2*U*V) d → z+d∈Boxes.box 0 K) :
    (S.card-2*((outliers p K).card:ℝ))*A.primes.card*V^2 ≤
      ∑ e∈S ×ˢ A.primes, block A i V e := by
  rw [← Nat.cast_pow,← box_card]
  exact triple_bound S A.primes (Boxes.box 0 V) (fun z q v => χ (pt i (z+prod (A.elt q) v)))
    ((S.card:ℝ)-2*(outliers p K).card) (fun q hq v hv =>
      sum_at hc hp hi hk (prod (A.elt q) v) (fun z hz =>
        hs z hz _ (prod_bound (A.bound q hq) (box_bound hv))))

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

lemma gap_real {P S B K : ℝ} (hp : 0<P) (hk : 0≤K)
    (hs : 9999*K≤10000*S)
    (hh : 100000*((S-2*B)*P) ≤ S*P+K*P+100000*S*4) (hl : 400000≤P) :
    4999*K≤10000*B := by
  have ht : S≤S*P/400000 := by
    have he : 0≤S := by linarith
    nlinarith
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_le_mul_of_nonneg_right hs hp.le]

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

noncomputable def pool (M N : ℕ) := (Ioc M N).filter (fun q : ℕ => q.Prime ∧ q%4≠3)

lemma pool_spec : q∈pool M N ↔ M<q ∧ q≤N ∧ q.Prime ∧ q%4≠3 := by
  simp only [pool,mem_filter,mem_Ioc,and_assoc]

lemma lump (hM : 0<M) (hm : M≤N) :
    log N-log M-29≤∑ d∈Ioc M N, both d := by
  have hv : Ioc M N=Icc 1 N \ Icc 1 M := by
    ext d;simp only [mem_sdiff,mem_Ioc,mem_Icc];omega
  have hs := sum_sdiff (Icc_subset_Icc (le_refl 1) hm) (f:=both)
  rw [both_sum,both_sum] at hs
  rw [hv]
  have hN := hM.trans_le hm
  linarith only [hs,(abs_le.mp (twist_bound hM)).2,(abs_le.mp (twist_bound hN)).1,
    (mass_estimate hM).2,(mass_estimate hN).1]

lemma zero_three (he : q%4=3) : both q=0 := by
  rw [both,coeff,chi,ZMod.χ₄_nat_three_mod_four he]
  push_cast
  ring

lemma lump_one (hm : M≤q) : M*both q≤2*Λ q := by
  by_cases hq : q=0
  · simp [hq,show M=0 by omega]
  have h := mul_le_mul_of_nonneg_right (show (M:ℝ)≤q by exact_mod_cast hm) (both_nonneg q)
  apply h.trans
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (chi_abs q)).2
    (ArithmeticFunction.vonMangoldt_nonneg (n:=q))
  rw [both,coeff]
  have hh : (q:ℝ)≠0 := by positivity
  field_simp
  linarith

lemma prime_sum (hM : 0<M) (_hm : M≤N) :
    M*(∑ d∈Ioc M N with Nat.Prime d, both d)≤(pool M N).card*(2*log N) := by
  have hv : ∑ d∈Ioc M N with Nat.Prime d, both d=∑ d∈pool M N, both d := by
    symm
    apply sum_subset
    · exact fun d hd => mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(pool_spec.mp hd).1,(pool_spec.mp hd).2.1⟩,(pool_spec.mp hd).2.2.1⟩
    intro d hd hn
    obtain ⟨hh,hp⟩ := mem_filter.mp hd
    exact zero_three (Classical.byContradiction (fun he => hn (mem_filter.mpr ⟨hh,hp,he⟩)))
  rw [hv,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hl,hu,_⟩ := pool_spec.mp hd
  apply (lump_one hl.le).trans
  have h := hM.trans hl
  exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by positivity) (by exact_mod_cast hu))) (by norm_num)

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

lemma other_sum (hN : 0<N) :
    M*(∑ d∈Ioc M N with ¬ Nat.Prime d, both d) ≤ 4*√N*log N := by
  rw [mul_sum]
  have he : (Ioc M N).filter (fun q => ¬ Nat.Prime q)⊆
      (Ioc 0 N).filter (fun q => ¬ Nat.Prime q) :=
    filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le M) le_rfl)
  have ht := Chebyshev.psi_sub_theta_le (x:=(N:ℝ)) (by exact_mod_cast hN)
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at ht
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q => Λ q) he
    (fun q _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ht
  apply (sum_le_sum (fun d hd => lump_one (mem_Ioc.mp (mem_filter.mp hd).1).1.le)).trans
  rw [← mul_sum]
  linarith only [hh]

lemma pool_lower (hM : 0<M) (hm : M≤N) :
    M*(log N-log M-29) ≤ (pool M N).card*(2*log N)+4*√N*log N := by
  have hu := lump hM hm
  rw [← sum_filter_add_sum_filter_not (Ioc M N) Nat.Prime] at hu
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) M)
  rw [mul_add] at hv
  exact hv.trans (add_le_add (prime_sum hM hm) (other_sum (hM.trans_le hm)))

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

noncomputable def inner (K U V : ℕ) :=
  Boxes.box (2*U*V) ((K:ℤ)-2*U*V)

lemma inner_mem {K U V : ℕ} {z : Pair} (hz : z∈inner K U V) (d : Pair) (hd : bounded (2*U*V) d) :
    z+d∈Boxes.box 0 K := by
  simp only [inner,Boxes.box,mem_product,mem_Ioc,Prod.fst_add,Prod.snd_add] at hz ⊢
  simp only [bounded,abs_le,Nat.cast_mul,Nat.cast_ofNat] at hd
  omega

lemma inner_sub (K U V : ℕ) : inner K U V⊆Boxes.box 0 K := by
  intro z hz
  simpa using inner_mem hz 0 (by simp [bounded];positivity)

lemma inner_size {K U V : ℕ} (hk : 80000*(U*V)≤K) :
    9999*K^2≤10000*(inner K U V).card := by
  have he : (inner K U V).card=(K-4*(U*V))^2 := by
    rw [inner,Boxes.box,card_product,Int.card_Ioc,← sq]
    congr 1
    rw [show (K:ℤ)-2*U*V-2*U*V=K-4*(U*V) by ring]
    rw [← Nat.cast_mul (α:=ℤ) U V]
    omega
  rw [he]
  have hh : 19999*K≤20000*(K-4*(U*V)) := by omega
  nlinarith [Nat.pow_le_pow_left hh 2]

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

open Real

lemma field_exists (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    ∃ i : GaloisField p 2, i^2= -1 := by
  classical
  let F := GaloisField p 2
  let : Fintype F := Fintype.ofFinite _
  have hc : Fintype.card F=p^2 := by rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by decide)
  have h : IsSquare (-1:F) := FiniteField.isSquare_neg_one_iff.mpr (by rw [hc,sq,Nat.mul_mod,hp];decide)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by rw [sq];exact hi.symm⟩

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Boxes Real
variable {p q K Y : ℕ}
lemma cover (p K : ℕ) [Fact p.Prime] :
    outliers p K ⊆ (eligible p K).biUnion (fun q => captures q K) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hh,h⟩ := mem_filter.mp hz
  have ht : ¬IsSquare ((x^2+y^2:ℤ):ZMod p) := h
  obtain ⟨q,hq,hd⟩ := Sieve.normFactor x y ht
  have ha : 0<x ∧ x≤K := mem_Ioc.mp (mem_product.mp hh).1
  have hb : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hh).2
  have hl : q≤2*K^2 := by
    have he := Int.le_of_dvd (show 0<x^2+y^2 by nlinarith [ha.1]) hd
    exact_mod_cast (show (q:ℤ)≤2*(K:ℤ)^2 by nlinarith [ha.1,ha.2,hb.1,hb.2])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact mem_biUnion.mpr ⟨q,eligible_spec.mpr ⟨hq,hl⟩,mem_filter.mpr ⟨hh,hd⟩⟩

lemma cost_all [Fact p.Prime] {A : ℝ} (hA : 0<A) (_hK : K<p)
    (h : ∀ q ∈ eligible p K, A≤log q) :
    A* #(outliers p K) ≤ A*(K:ℝ)^2*(∑ q ∈ eligible p K, 2/(q:ℝ))+648*K^2 := by
  have hh : #(outliers p K) ≤ ∑ q ∈ eligible p K, #(captures q K) :=
    (card_le_card (cover p K)).trans card_biUnion_le
  have hu : (#(outliers p K):ℝ) ≤ ∑ q ∈ eligible p K, (#(captures q K):ℝ) := by exact_mod_cast hh
  have hv := mul_le_mul_of_nonneg_left hu hA.le
  rw [mul_sum] at hv
  have ht := hv.trans (sum_le_sum (fun q hq => cost_point hA hq (h q hq)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  have h₁ := theta (N:=2*K^2) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).2⟩)
  have h₂ := cost_sum (N:=2*K) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,by nlinarith [(eligible_spec.mp hq).2]⟩)
  push_cast at h₁ h₂
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) K)]

variable [Fact p.Prime]
lemma final_gap (hK : K<p) (hY : 2≤Y) (hX : Y≤2*K^2)
    (h₀ : 4999*K^2 ≤ 10000* #(outliers p K))
    (h : ∀ q ∈ eligible p K, Y<q) :
    log Y ≤ 607/1000*log ((2*K^2:ℕ):ℝ)+677 := by
  have hB := log_pos (show (1:ℝ)<((2*K^2:ℕ):ℝ) by exact_mod_cast (show 1<2*K^2 by omega))
  by_cases hA : 0<log Y-29
  case neg => linarith
  have hh := Sieve.reciprocals (s:=eligible p K) hY hX hA (fun q hq =>
    ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).1.2.1,h q hq,(eligible_spec.mp hq).2⟩)
  have h₁ : ∀ q ∈ eligible p K, log Y-29 ≤ log q := by
    intro q hq
    have ht := log_le_log (show 0<(Y:ℝ) by exact_mod_cast (show 0<Y by omega))
      (show (Y:ℝ)≤q by exact_mod_cast (h q hq).le)
    linarith
  have ht := cost_all hA hK h₁
  have h₂ : (4999:ℝ)*K^2 ≤ 10000* #(outliers p K) := by exact_mod_cast h₀
  have hk : 0<K := by by_contra! hn; have he : K=0 := (by omega);simp [he] at hX;omega
  have hk' : 0<(K:ℝ)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left h₂ hA.le
  have hv := mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hk'.le)
  have he : (4999/10000)*(log Y-29) ≤
      (log Y-29)*log (log ((2*K^2:ℕ):ℝ)/(log Y-29))+648 := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [ht,hu,hv]
  linarith only [he,slope hA hB]

end FourSquareRefinement.Window

namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

open Real
variable [Fact p.Prime]

theorem new_prime (hp : p%8=7) (hk : K<p) (hk' : 0<K)
    (ht : 4999*K^2≤10000*(outliers p K).card) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤607/1000*log ((2*K^2:ℕ):ℝ)+679 := by
  have hs : (eligible p K).Nonempty := by
    by_contra! h
    have hh := cover p K
    have he : outliers p K=∅ := by simpa [h] using hh
    rw [he,card_empty] at ht
    have : 0<K^2 := by positivity
    omega
  let q := (eligible p K).min' hs
  have hq : q ∈ eligible p K := min'_mem _ _
  obtain ⟨he,hu⟩ := eligible_spec.mp hq
  have hl := Sieve.lower_prime hp he
  have hh : ∀ k ∈ eligible p K, q-1<k := fun k h =>
    lt_of_lt_of_le (by omega : q-1<q) (min'_le _ _ h)
  have h₁ := final_gap hk (by omega : 2≤q-1) (by omega) ht hh
  have h₂ : log (2*(q:ℝ)) ≤ log ((q-1:ℕ):ℝ)+2 := by
    have hq' : 0<q := by omega
    have h₃ : 2*(q:ℝ) ≤ 3*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      linarith [show (5:ℝ)≤q by exact_mod_cast hl]
    have hv := log_le_log (by positivity) h₃
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by exact_mod_cast (show q-1≠0 by omega))] at hv
    linarith [Real.log_three_lt_d9]
  exact ⟨q,he,by linarith only [h₁,h₂]⟩

end FourSquareRefinement.Window

namespace FourSquareRefinement.High
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

open Stepanov
lemma term_le (hf : f.natDegree≤64) (a : Ix r s) :
    (term Q h f a).natDegree≤Q*r+s+64*h := by
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hu := calc
    (X^(Q*a.1.val)*f^(a.2.2.val*h)).natDegree
       ≤ (X^(Q*a.1.val) : F[X]).natDegree+(f^(a.2.2.val*h)).natDegree := natDegree_mul_le
    _ ≤ Q*r+1*h*64 := by rw [natDegree_X_pow,natDegree_pow]; gcongr <;> omega
  omega

lemma turn_le (hf : f.natDegree≤64) (k : ℕ) (A : F[X]) :
    (turn f k A).natDegree ≤ A.natDegree+64 := by
  unfold turn
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have := natDegree_derivative_le A
    omega
  apply natDegree_mul_le.trans
  have he := natDegree_mul_le (p:=C (k:F)) (q:=derivative f)
  rw [natDegree_C] at he
  have := natDegree_derivative_le f
  omega

lemma turn_many (hf : f.natDegree≤64) (k l j : ℕ) :
    ((turn f k)^[l] (X^j)).natDegree≤j+64*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (turn_le hf k _).trans (by omega)

lemma row_le (hf : f.natDegree≤64) {l : ℕ} (hl : l<D) (a : Ix r s) :
    (row f h e l a).natDegree < s+r+64*D := by
  apply lt_of_le_of_lt natDegree_mul_le
  have he := natDegree_mul_le (p:=(X:F[X])^a.1.val) (q:=C (e^a.2.2.val))
  rw [natDegree_X_pow,natDegree_C] at he
  have := turn_many hf (a.2.2.val*h) l a.2.1.val
  omega

variable [Fintype F] [CharP F p]

lemma point_count (hc : Fintype.card F=Q) (hz : (Q:F)=0)
    (hQ : 2*h≤Q) (hs : s≤h) (hd : D*(s+r+64*D)<r*s*2)
    (hD : 0<D) (hp : D≤p) {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤64)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^h=e) :
    S.card*D≤Q*r+s+64*h := by
  obtain ⟨c,hcn,hb⟩ := choose_coeff hd (row (X*g) h e) (fun _ hl => row_le hf hl)
  have hn := blend_ne hQ hs hg hcn
  refine (count S hD hn ?_).trans (blend_le (term_le hf))
  intro y hy
  obtain ⟨h₁,h₂⟩ := hx y hy
  apply multiplicity hp hn h₁
  intro l hl
  rw [row_eval hz (by rw [← hc];exact FiniteField.pow_card _) h₂,hb l hl,eval_zero]

lemma params (hr : 1≤r) (hp : 40*r≤p) :
    (2*r-1)*(300*r^2+r+64*(2*r-1))<r*(300*r^2)*2 ∧
    300*r^2≤(p^2-1)/2 := by
  constructor
  · calc
      _ ≤ (2*r-1)*(300*r^2+r+64*(2*r)) := by gcongr;omega
      _ < _ := by rw [Nat.sub_mul];have : 0<r^2 := by positivity
                  have : 0<r^3 := by positivity
                  rw [tsub_lt_iff_right (Nat.mul_le_mul_right _ (show 1≤2*r by omega))]
                  nlinarith
  have : (40*r)^2≤p^2 := by gcongr
  have : 0<r^2 := by positivity
  linarith [show p^2≤2*((p^2-1)/2)+2 by omega]

lemma numeric {m : ℕ} (hp : 80≤p) (hr : r=p/40)
    (hm : m*(2*r-1)≤p^2*r+300*r^2+64*((p^2-1)/2)) :
    2*m≤p^2+9000*p := by
  have hr' : 40*r≤p ∧ p≤80*r ∧ 2≤r := by omega
  have hsq : 1600*r^2≤p^2 := by nlinarith [Nat.pow_le_pow_left hr'.1 2]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r-1)
  rw [mul_assoc, Nat.mul_sub (p^2+9000*p),mul_one]
  apply Nat.le_sub_of_add_le
  nlinarith [show 2*((p^2-1)/2)≤p^2 by omega,
    Nat.mul_le_mul_left p hr'.2.1]

theorem upper (hc : Fintype.card F=p^2) (hp : 80≤p)
    {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤64)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^((p^2-1)/2)=e) :
    2*S.card≤p^2+9000*p := by
  let r := p/40
  obtain ⟨hd,hs⟩ := params (p:=p) (r:=r) (by unfold r;omega) (by unfold r;omega)
  apply numeric hp (r:=r) rfl
  apply point_count hc _ _ hs hd (by unfold r;omega) (by unfold r;omega) hg hf S hx
  · rw [Nat.cast_pow,CharP.cast_eq_zero F p];norm_num
  omega

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable [CharP F p]

lemma complete (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    {g : F[X]} (hg : g.eval 0≠0) (hd : (X*g).natDegree≤64) :
    (∑ x : F, χ ((X*g).eval x))≤10000*(p:ℝ) := by
  let S := univ.filter (fun x : F => χ ((X*g).eval x)=1)
  have hs : 2*S.card≤p^2+9000*p := upper hc hp hg hd S (e:=1)
    (fun _ hx => chi_power hc (by omega) ho (mem_filter.mp hx).2)
  have hv := sum_estimate (X*g) (mul_ne_zero X_ne_zero (by intro he; simp [he] at hg))
  rw [hc,Nat.cast_pow] at hv
  change _≤2*(S.card:ℝ)+_ at hv
  linarith only [hv,show (2:ℝ)*S.card≤(p:ℝ)^2+9000*p by exact_mod_cast hs,
    show ((X*g).natDegree:ℝ)≤64 by exact_mod_cast hd,show (80:ℝ)≤p by exact_mod_cast hp]

lemma chi_prod {ι : Type*} (A : Finset ι) (g : ι → F) :
    χ (∏ j∈A, g j)= ∏ j∈A, χ (g j) := by
  unfold χ
  rw [map_prod,Int.cast_prod]

lemma singleton_bound (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (a : Fin 64 → F) (j : Fin 64) (hj : ∀ k, a k=a j → k=j) :
    (∑ x : F, ∏ k, χ (x+a k))≤10000*(p:ℝ) := by
  let T := univ.erase j
  let g := ∏ k∈T, (X+C (a k-a j))
  have ht : T.card=63 := by simp [T]
  have hg : g.eval 0≠0 := by
    rw [show g=∏ k∈T, (X+C (a k-a j)) by rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro k hk
    simpa using sub_ne_zero.mpr (fun he => (mem_erase.mp hk).1 (hj k he))
  have hd : (X*g).natDegree≤64 := by
    have he : g.natDegree≤63 := (natDegree_prod_le _ _).trans (by simp only [natDegree_X_add_C,sum_const,ht];norm_num)
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  have hu := complete hc hp ho hg hd
  rw [← Equiv.sum_comp (Equiv.addRight (a j))] at hu
  convert hu using 1
  apply sum_congr rfl
  intro x _
  rw [← chi_prod,← mul_prod_erase _ _ (mem_univ j)]
  simp only [g,eval_mul,eval_prod,eval_X,eval_add,eval_C,Equiv.coe_addRight]
  congr 2
  apply prod_congr rfl
  intros;ring

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable def diagonals (β : Type) [Fintype β] [DecidableEq β] (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :=
  (univ : Finset ((β → Fin n) × (Fin n → α))).image (fun t => t.2 ∘ t.1)

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {n : ℕ}
omit [Nonempty β] in
lemma diag_card : (diagonals β n α).card≤n^(Fintype.card β)*(Fintype.card α)^n := by
  unfold diagonals
  exact card_image_le.trans (by simp)

lemma small_range (a : β → α) (ha : (univ.image a).card≤n) :
    a ∈ diagonals β n α := by
  let S := univ.image a
  let f : β → S := fun i => ⟨a i,mem_image_of_mem a (mem_univ i)⟩
  have h : Fintype.card S≤Fintype.card (Fin n) := by rw [Fintype.card_fin,Fintype.card_coe];exact ha
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le h
  have : Nonempty S := ⟨f (Classical.arbitrary β)⟩
  refine mem_image.mpr ⟨(u ∘ f,fun j => (Function.invFun u j).val),mem_univ _,?_⟩
  funext j
  change (Function.invFun u (u (f j))).val = a j
  rw [Function.leftInverse_invFun u.injective]

lemma heavy (hb : Fintype.card β=2*n) {a : β → α} (h : a∉diagonals β n α) :
    ∃ j, ∀ k, a k=a j → k=j := by
  by_contra! hn
  have hu : ∀ x∈univ.image a, 2≤(univ.filter (fun j => a j=x)).card := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,he,hk⟩ := hn j
    have hsub : ({j,k}:Finset (β))⊆univ.filter (fun t => a t=a j) := by
      intro t ht;rcases mem_insert.mp ht with rfl|ht
      · simp
      rw [mem_singleton.mp ht];simp [he]
    simpa [Ne.symm hk] using card_le_card hsub
  have hh := sum_le_sum hu
  rw [sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at hh
  have ht := card_filter_le (univ : Finset (β)) (fun j => a j∈univ.image a)
  rw [card_univ,hb] at ht
  have hll := hh.trans ht
  rw [Nat.cast_id] at hll
  exact h (small_range a (by omega))

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

lemma expend {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) {A B : ℝ} (ha : 0≤A) (hf : ∀ i, f i≤B) (hs : ∀ i∉S, f i≤A) :
    (∑ i, f i) ≤ Fintype.card ι*A+S.card*B := by
  have hu : (∑ i, f i) ≤ ∑ i, (A+(if i∈S then B else 0)) := by
    apply sum_le_sum
    intro i _
    split
    · exact (hf i).trans (le_add_of_nonneg_left ha)
    next h => simpa using hs i h
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_filter,
    filter_mem_eq_inter,univ_inter] using hu

lemma expand_power (V : Finset F) (n : ℕ) :
    (∑ x : F, win V x^n) = ∑ a : Fin n → V, ∑ x : F, ∏ j, χ (x+(a j:F)) := by
  rw [sum_comm (s:=(univ : Finset (Fin n → V)))]
  apply sum_congr rfl
  intro x _
  have he := Fintype.prod_sum (κ:=fun _ : Fin n => ↥V) (fun _ v => χ (x+(v:F)))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  have hv : (∑ v : V, χ (x+(v:F)))=win V x := by
    exact V.sum_attach (fun v => χ (x+v))
  rw [hv] at he
  exact he

lemma crude {n : ℕ} (hc : Fintype.card F=p^2) (a : Fin n → F) :
    (∑ x : F, ∏ j, χ (x+a j))≤(p:ℝ)^2 := by
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simp [hc]
  intro x _
  rw [← chi_prod]
  exact (le_abs_self _).trans (Moment.abs_le _)

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable [CharP F p]

lemma raw (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) :
    (∑ x : F, win V x^64) ≤ (V.card:ℝ)^64*(10000*p)+
      (32:ℝ)^64*V.card^32*p^2 := by
  let S := diagonals (Fin 64) 32 (↥V)
  let f := fun a : Fin 64 → V => ∑ x : F, ∏ j, χ (x+(a j:F))
  have hs : ∀ a∉S, f a≤10000*p := by
    intro a ha
    obtain ⟨j,hj⟩ := heavy (by rw [Fintype.card_fin] : Fintype.card (Fin 64)=2*32) ha
    exact singleton_bound hc hp ho (fun k => (a k:F)) j (fun k hk => hj k (Subtype.ext hk))
  have ht := expend S f (by positivity : (0:ℝ)≤10000*p)
    (fun a => crude hc (fun j => (a j:F))) hs
  rw [expand_power]
  apply ht.trans
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]
  apply add_le_add le_rfl
  have hh : S.card ≤ 32^64*V.card^32 := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      (diag_card (α:=↥V) (β:=Fin 64) (n:=32))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)

theorem moment (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^32) :
    (∑ x : F, win V x^64)≤(10000+32^64)*(p:ℝ)*V.card^64 := by
  apply (raw hc hp ho V).trans
  have ht := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^32 by exact_mod_cast hv)
    (show 0≤(32:ℝ)^64*V.card^32*p by positivity)
  linarith only [ht]

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

lemma power_trick {t B k : ℝ} (ht : 0≤t) (hB : 0≤B) (hk : 0≤k) :
    k*B^63*t≤B^64+k^64*t^64 := by
  rcases le_total (k*t) B with h|h
  · nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤B^63 by positivity),
      show 0≤k^64*t^64 by positivity]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h 63) (mul_nonneg hk ht)
  nlinarith only [hh,show 0≤B^64 by positivity]

variable [CharP F p]

lemma mean {ι : Type*} (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^32) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+(10000+32^64)*k^64*p)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    norm_num at hv
    omega
  have ht : ∑ i∈S, win V (R i)^64 ≤ (10000+32^64)*(p:ℝ)*V.card^64 := by
    apply le_trans _ (moment hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^64) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => power_trick (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^64=x^64 := by rw [show 64=2*32 by decide,pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^63 by positivity)
  linear_combination hu+k^64*ht

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Finset Moment Boxes Window
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}
variable [Fintype F] [DecidableEq F] [Fact p.Prime] [CharP F p]
variable (A : Supply U) {S : Finset Pair}

theorem sum_blocks (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 80≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^64)
    (hm : 1<M) (hkm : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hs : S⊆Boxes.box 0 K) (k : ℝ) (hk' : 0≤k) :
    k*(∑ e∈S ×ˢ A.primes, Window.block A i V e) ≤
      (S.card*(A.primes.card:ℝ)+(10000+32^64)*k^64*p+k*S.card*4)*V^2 := by
  have hv₂ : p≤(fieldBox i V).card^32 := by
    rw [field_card hp hi hv,← pow_mul]
    exact hv'
  have h₁ := mean hc hp' (by omega) _ hv₂ _ _ (ratio_inj A hp hi hu hk hku hs) k hk'
  rw [field_card hp hi hv,Nat.cast_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (sum_le_sum (s:=keep A S) (fun e he =>
    from_block A hp hi hv hu (keep_sub A S he))) hk'
  have h₃ : (∑ e∈(S ×ˢ A.primes) \ keep A S, Window.block A i V e) ≤
      S.card*4*(V:ℝ)^2 := by
    apply (sum_le_card_nsmul _ _ _ (fun e _ => block_bound A i e)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss A hm hkm ha hs) (sq_nonneg _)
  have h₄ : ((keep A S).card:ℝ)≤S.card*(A.primes.card:ℝ) := by
    have hh := card_le_card (keep_sub A S)
    rw [card_product] at hh
    exact_mod_cast hh
  rw [← sum_sdiff (keep_sub A S) (f:=Window.block A i V)]
  linear_combination h₁+h₂+k*h₃+(V:ℝ)^2*h₄

theorem many (hc : Fintype.card F=p^2) (hp : p%4=3) (hp' : 80≤p)
    (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p) (hku : 2*(2*K*U)<p)
    (hv : 2*V<p) (hv' : p≤V^64) (hv₀ : 0<V)
    (hm : 1<M) (hkm : 2*K^2<M^4) (A : Supply U) (ha : ∀ q∈A.primes, M<q)
    (hl : 400000≤A.primes.card) (hP : (10000+32^64)*100000^64*p≤K^2*A.primes.card)
    {S : Finset Pair} (hS : S⊆Boxes.box 0 K) (hSz : 9999*K^2≤10000*S.card)
    (hs : ∀ z∈S, ∀ d, bounded (2*U*V) d → z+d∈Boxes.box 0 K) :
    4999*K^2≤10000*(outliers p K).card := by
  have h₁ := sum_blocks A hc hp hp' hi hu hk hku hv hv' hm hkm ha hS 100000 (by norm_num)
  have h₂ := sum_lower A hc hp hi hk hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ)≤100000 by norm_num)
  rw [← mul_assoc] at h₃
  have h₄ := le_of_mul_le_mul_right (h₃.trans h₁) (by positivity)
  have h₅ : ((10000+32^64):ℝ)*100000^64*p≤(K:ℝ)^2*A.primes.card := by exact_mod_cast hP
  have h₆ := gap_real (P:=A.primes.card) (S:=S.card) (K:=(K:ℝ)^2)
    (B:=(outliers p K).card) (by exact_mod_cast (show 0<A.primes.card by omega))
    (sq_nonneg _) (by exact_mod_cast hSz) (by linarith only [h₄,h₅]) (by exact_mod_cast hl)
  exact_mod_cast h₆

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma pool_count (hl : 1000≤L) (hl' : 30≤log L) :
    L^123≤(pool (L^124) (L^126)).card := by
  have hp : 0<L := by omega
  have hu := pool_lower (M:=L^124) (N:=L^126) (by positivity) (Nat.pow_le_pow_right hp (by decide))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,show (L:ℝ)^126=((L:ℝ)^63)^2 by ring,
    Real.sqrt_sq (by positivity)] at hu
  norm_num at hu
  have ha : (1000:ℝ)≤L := by exact_mod_cast hl
  have hb : (L:ℝ)^63≤(L:ℝ)^123 := pow_le_pow_right₀ (by linarith) (by decide)
  have hd := mul_le_mul_of_nonneg_right hb (show 0≤log L by linarith)
  have he := mul_le_mul_of_nonneg_left (show 1*log L≤126*log L-124*log L-29 by linarith)
    (show 0≤(L:ℝ)^124 by positivity)
  have hf := mul_le_mul_of_nonneg_right ha (show 0≤(L:ℝ)^123*log L by exact mul_nonneg (by positivity) (by linarith))
  suffices (L:ℝ)^123≤(pool (L^124) (L^126)).card by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<log L by linarith)
  linarith only [hu,he,hd,hf,show 0≤(L:ℝ)^123*log L by exact mul_nonneg (by positivity) (by linarith)]

lemma make_supply (hl : 1000≤L) (hl' : 30≤log L) :
    ∃ A : Supply (L^63), L^123≤A.primes.card ∧ ∀ q∈A.primes, L^124<q := by
  classical
  let P := pool (L^124) (L^126)
  have hh (q : ℕ) : ∃ z : Pair, q∈P → zn z=q ∧ bounded (L^63) z := by
    by_cases hq : q∈P
    · obtain ⟨_,hu,hp,hs⟩ := pool_spec.mp hq
      have : Fact q.Prime := ⟨hp⟩
      obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq hs
      have hf : a^2+b^2≤(L^63)^2 := by rw [he,← pow_mul];exact hu
      have ha : a≤L^63 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      have hb : b≤L^63 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      refine ⟨(a,b),fun _ => ⟨?_,?_⟩⟩
      · simp only [zn];exact_mod_cast he
      simp [bounded];exact_mod_cast And.intro ha hb
    exact ⟨(0,0),fun h => (hq h).elim⟩
  choose u hu using hh
  exact ⟨⟨P,u,fun _ h => (pool_spec.mp h).2.2.1,fun q h => (hu q h).1,
    fun q h => (hu q h).2⟩,pool_count hl hl',fun _ h => (pool_spec.mp h).1⟩

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma initial {p : ℕ} (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ p≤L^256 ∧ L^256≤2^256*p := by
  have hh : ∃ k : ℕ, p≤k^256 := ⟨p,Nat.le_self_pow (by decide) _⟩
  let L := Nat.find hh
  have h : p≤L^256 := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega] at h;norm_num at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · rw [h₁,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : (L-1)^256<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have ht := Nat.pow_le_pow_left (show L≤2*(L-1) by omega) 256
  rw [mul_pow] at ht
  exact ht.trans (Nat.mul_le_mul_left _ h₂.le)

lemma parameter (hp : 0<p) :
    ∃ L : ℕ, 0<L ∧ 100^256*p≤L^256 ∧ L^256≤200^256*p := by
  obtain ⟨k,hk,h₁,h₂⟩ := initial hp
  refine ⟨100*k,by positivity,?_,?_⟩
  · rw [mul_pow]; exact Nat.mul_le_mul_left _ h₁
  rw [mul_pow,show (200:ℕ)=100*2 by decide,mul_pow 100 2, mul_assoc]
  exact Nat.mul_le_mul_left _ h₂

lemma giant (hl : 0<L) (he : 30≤log L) : 10^7≤L := by
  have ht : log (10:ℝ)≤3 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)≤2^4)
    rw [log_pow] at hh
    norm_num at hh
    linarith [log_two_lt_d9]
  by_contra! h
  have hh := log_le_log (show 0<(L:ℝ) by positivity) (show (L:ℝ)≤10^7 by exact_mod_cast h.le)
  rw [log_pow] at hh
  norm_num at hh
  linarith

lemma param_log (hp : 0<p) (hl : 0<L) (h : L^256≤200^256*p) :
    256*log L≤log p+1500 := by
  have hh := log_le_log (show 0<(L:ℝ)^256 by positivity)
    (show (L:ℝ)^256≤200^256*p by exact_mod_cast h)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  have hu := log_le_log (by norm_num : (0:ℝ)<200) (by norm_num : (200:ℝ)≤2^8)
  rw [log_pow] at hu
  norm_num at hh hu
  linarith [log_two_lt_d9]

lemma power_room (hl : 10^7≤L) (h : L^256≤200^256*p) :
    L^144≤p := by
  have hh : 200^256≤L^112 :=
    (by decide : 200^256≤(10^7:ℕ)^112).trans (Nat.pow_le_pow_left hl _)
  apply Nat.le_of_mul_le_mul_left _ (show 0<200^256 by positivity)
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [← pow_add];exact h)

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma margin (hl : 10^7≤L) {d : ℕ} (hd : d≤131) : 4*L^d<L^144 := by
  have hL : 0<L := by omega
  exact (Nat.mul_lt_mul_of_pos_right (show 4<L by omega) (by positivity : 0<L^d)).trans_le
    (by rw [← pow_succ'];exact Nat.pow_le_pow_right hL (by omega))

lemma product_pow {i j k n L : ℕ} (hl : 0<L) (h : i≤j*k+n) :
    L^i≤(L^j)^k*L^n := by
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hl h

lemma upper_pow {i j k L : ℕ} (hl : 0<L) (h : i≤j*k) :
    L^i≤(L^j)^k := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hl h

lemma pay (hl : 10^7≤L) (hp : 100^256*p≤L^256) (hn : L^123≤N) :
    (10000+32^64)*100000^64*p≤(L^68)^2*N := by
  have ht : (10000+32^64)*100000^64≤(100:ℕ)^256 := by decide
  have hL : 0<L := by omega
  calc
    _ ≤ 100^256*p := Nat.mul_le_mul_right _ ht
    _ ≤ L^256 := hp
    _ ≤ (L^68)^2*L^123 := product_pow hL (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ hn

variable [Fact p.Prime]
theorem full_count (hp : p%4=3) (h₁ : 100^256*p≤L^256) (h₂ : L^256≤200^256*p)
    (hl : 0<L) (he : 30≤log L) :
    4999*(L^68)^2≤10000*(outliers p (L^68)).card := by
  classical
  have ht := giant hl he
  have hh := power_room ht h₂
  have h₃ (d : ℕ) (hd : d≤131) := (margin ht hd).trans_le hh
  have h₄ : 2*(2*L^68*L^63)<p := by
    rw [mul_assoc 2 (L^68),← pow_add]
    have := h₃ 131 le_rfl
    change 2*(2*L^131)<p
    omega
  have h₅ : 80000*(L^63*L^4)≤L^68 := by
    rw [← pow_add,show 68=67+1 by decide,pow_succ' L 67]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₆ : 2*(L^68)^2<(L^124)^4 := by
    rw [← pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right (show 2<L by omega) (by positivity : 0<L^136)).trans_le
      (by rw [← pow_succ']; exact upper_pow hl (by decide))
  obtain ⟨A,ha,hq⟩ := make_supply (L:=L) (by omega) he
  obtain ⟨i,hi⟩ := field_exists p hp
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p 2)=p^2 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by decide)
  have h₇ := Nat.le_self_pow (by decide : 123≠0) L
  have h₈ := h₃ 1 (by decide)
  rw [pow_one] at h₈
  exact many hc hp (by omega) hi (by have := h₃ 63 (by decide);omega)
    (by have := h₃ 68 (by decide);omega) h₄ (by have := h₃ 4 (by decide);omega)
    (by rw [← pow_mul];exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h₁) (by positivity) (by have := Nat.le_self_pow (by decide : 124≠0) L;omega)
    h₆ A hq (by omega) (pay ht h₁ ha) (inner_sub _ _ _) (inner_size h₅) (fun _ hz => inner_mem hz)

end FourSquareRefinement.High

namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
section
variable [Fact p.Prime]
theorem gain (hp : p%8=7) (hl : 0<L) (he : 30≤log L)
    (h₁ : 100^256*p≤L^256) (h₂ : L^256≤200^256*p) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤10319/32000*log p+1164 := by
  have hu := full_count (by omega : p%4=3) h₁ h₂ hl he
  have hk : L^68<p := by
    have hh := giant hl he
    have := (margin hh (by decide : 68≤131)).trans_le (power_room hh h₂)
    omega
  obtain ⟨q,hq,ht⟩ := new_prime hp hk (by positivity) hu
  refine ⟨q,hq,?_⟩
  push_cast at ht
  rw [log_mul (by norm_num) (by positivity : ((L:ℝ)^68)^2≠0),log_pow,log_pow] at ht
  norm_num at ht
  linarith only [ht,param_log (Fact.out : p.Prime).pos hl h₂,log_two_lt_d9]

end

theorem saving [Fact p.Prime] (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤10319/32000*log p+2900 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  obtain ⟨L,hl,h₁,h₂⟩ := parameter h₀
  by_cases he : 30≤log L
  · obtain ⟨q,hq,ht⟩ := gain hp hl he h₁ h₂
    have h : ∃ m : ℕ, 0< m ∧ m≤2*q ∧ Good (p*m) := by
      rcases lt_or_ge q p with hq'|hq'
      · have h₂' := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
        obtain ⟨a,b,hf,_⟩ := Sieve.leastEdge h₂' hq
        obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
        exact ⟨m,hm,by omega,ofZeroCross hz⟩
      exact ⟨p,h₀,by omega,ofTwoSquares (u:=p) (v:=0) (by ring)⟩
    obtain ⟨m,hm,hb,hg⟩ := h
    exact ⟨m,hm,(log_le_log (by positivity) (show (m:ℝ)≤2*q by exact_mod_cast hb)).trans (by linarith only [ht]),hg⟩
  have hu := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^256 by exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h₁))
  rw [log_pow] at hu
  norm_num at hu
  obtain ⟨m,hm,ht,hg⟩ := Boxes.saving hp
  exact ⟨m,hm,by linarith only [hu,ht,he],hg⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) :
    log m≤10319/32000*log p+2900 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega)
  have hm := h.least.positive
  exact (log_le_log (by positivity) (by exact_mod_cast h.least.least k hk hg)).trans ht

end FourSquareRefinement.High

