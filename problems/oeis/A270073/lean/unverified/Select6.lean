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

end Point

end FourSquareRefinement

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

lemma gram (f g : Spin) :
    f.H*g.H-(f.dot g)^2 = 2*(f.X g)^2+2*(f.Y g)^2+4*(f.Z g)^2+(f.W g)^2+
      2*(f.T g)^2+2*(f.omegaPair g-f.T g)^2 := by
  simp only [H,dot,X,Y,Z,W,T,omegaPair]
  ring

lemma gramBound {f g : Spin} {p : Point} (h : f.Produces g p) :
    f.H*g.H-(f.dot g)^2 ≤ 8*p.N := by
  have hc := cone h
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  rw [gram,hx,hy,hz,hw,ht,ho]
  unfold Point.Q at hc
  unfold Point.N
  nlinarith [sq_nonneg (p.x-p.y),sq_nonneg (p.z-p.w),sq_nonneg p.x,sq_nonneg p.y]

lemma Hpos {f g : Spin} {p : Point} (h : f.Produces g p) (hn : 0 < p.N) : 0 < f.H := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  have he := gram f g
  rw [ho,hx,hy,hz,hw,ht] at he
  have hp : 0 < f.H*g.H := by
    unfold Point.N at hn
    nlinarith [sq_nonneg p.t,sq_nonneg (f.dot g),sq_nonneg p.z,sq_nonneg p.w]
  exact pos_of_mul_pos_left hp (by unfold H; positivity)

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

lemma heightFormula (f g : Spin) (k : ℤ) :
    f.H*(f.addMul g k (-1)).H =
      (f.dot g-f.H*k)^2+f.H*g.H-(f.dot g)^2 := by
  simp only [H,dot,addMul]
  ring

lemma reduced {p : Point} (hq : p.Q=0) (hn : 0 < p.N) :
    ∃ f g : Spin, f.Produces g p ∧ 0 < f.H ∧ 3*f.H^2 ≤ 32*p.N ∧
      ∀ x y : Spin, x.Produces y p → f.H ≤ x.H := by
  classical
  have ex : ∃ m : ℕ, ∃ f g : Spin, f.Produces g p ∧ f.H=m := by
    obtain ⟨f,g,h⟩ := decompose p hq
    exact ⟨f.H.toNat,f,g,h,(Int.toNat_of_nonneg (Hpos h hn).le).symm⟩
  obtain ⟨f,g,h,hf⟩ := Nat.find_spec ex
  have hp := Hpos h hn
  obtain ⟨k,hk,hk'⟩ := center f.H (f.dot g) hp
  let v := f.addMul g k (-1)
  have hv : v.Produces f p := changeBasis h k
  have hh : v.H = (v.H.toNat:ℤ) := (Int.toNat_of_nonneg (Hpos hv hn).le).symm
  have hm : f.H ≤ v.H := by
    rw [hf,hh]
    exact_mod_cast Nat.find_min' ex (show ∃ x y : Spin, x.Produces y p ∧
      x.H=(v.H.toNat:ℤ) from ⟨v,f,hv,hh⟩)
  have hg := heightFormula f g k
  change f.H*v.H = _ at hg
  refine ⟨f,g,h,hp,?_,?_⟩
  · nlinarith [gramBound h,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
  intro x y hxy
  have h₁ : x.H = (x.H.toNat:ℤ) := (Int.toNat_of_nonneg (Hpos hxy hn).le).symm
  rw [hf,h₁]
  exact_mod_cast Nat.find_min' ex (show ∃ a b : Spin, a.Produces b p ∧
    a.H=(x.H.toNat:ℤ) from ⟨x,y,hxy,h₁⟩)

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

def K (f : Spin) : ℤ :=
  4*f.a^4+f.b^4+4*f.c^4+f.d^4+4*(f.a*f.b-f.c*f.d)^2+(f.a*f.b+f.c*f.d)^2

lemma Kbound (f : Spin) : 8*f.K ≤ 9*f.H^2 := by
  have he : 9*f.H^2-8*f.K =
      (2*f.a^2-f.b^2)^2+(2*f.c^2-f.d^2)^2+2*(2*f.a^2+f.b^2)*(2*f.c^2+f.d^2)+
      (8*f.a*f.c+3*f.b*f.d)^2+7*f.b^2*f.d^2+32*f.a^2*f.d^2+32*f.b^2*f.c^2 := by
    simp only [K,H]; ring
  apply sub_nonneg.mp
  rw [he]
  positivity

lemma Kpos {f : Spin} (h : 0 < f.H) : 0 < f.K := by
  by_cases ha : f.a=0
  · by_cases hb : f.b=0
    · by_cases hc : f.c=0
      · have hd : f.d ≠ 0 := by
          intro hd
          simp [H,ha,hb,hc,hd] at h
        unfold K; positivity
      unfold K; positivity
    unfold K; positivity
  unfold K; positivity

lemma Kmod (f : Spin) (hd : 3 ∣ f.K) :
    3 ∣ f.a ∧ 3 ∣ f.b ∧ 3 ∣ f.c ∧ 3 ∣ f.d := by
  have he : ∀ a b c d : ZMod 3,
      4*a^4+b^4+4*c^4+d^4+4*(a*b-c*d)^2+(a*b+c*d)^2=0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd f.K 3).mpr hd
  unfold K at hh
  push_cast at hh
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using he _ _ _ _ hh

lemma dual (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=1 := by
  obtain ⟨A,a,b,x,y,ha,hb,he⟩ := splitPair f.a f.b
  obtain ⟨C,c,d,z,w,hc,hd,hg⟩ := splitPair f.c f.d
  obtain ⟨m,P,Q,R,S,hP,hQ,hi⟩ := splitPair A C
  refine ⟨⟨-S*a,-S*b,R*c,R*d⟩,⟨Q*y,-Q*x,-P*w,P*z⟩,?_,?_,?_⟩
  · simp only [omegaPair,ha,hb,hc,hd]; ring
  · simp only [omegaPair,ha,hb,hc,hd,hP,hQ]
    linear_combination m*P*Q*(hg-he)
  · simp only [omegaPair]
    linear_combination S*Q*he+R*P*hg+hi

lemma dualEven (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=2 ∧
      2 ∣ f.W h ∧ 2 ∣ f.W j := by
  obtain ⟨h,j,hh,hj,hp⟩ := dual f
  have hal : 2 ∣ f.W h ∨ 2 ∣ f.W j ∨ 2 ∣ f.W h-f.W j := by omega
  simp only [omegaPair,W] at hh hj hp hal
  rcases hal with he|he|he
  · refine ⟨h,j.addMul h 2 0,hh,?_,?_,he,?_⟩
    · simp only [omegaPair,addMul]; linear_combination 2*hj
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · exact ⟨f.W j,by simp only [W,addMul]; ring⟩
  · refine ⟨h.addMul j 2 0,j,?_,hj,?_,?_,he⟩
    · simp only [omegaPair,addMul]; linear_combination 2*hh
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · exact ⟨f.W h,by simp only [W,addMul]; ring⟩
  · refine ⟨h.addMul j 1 (-1),j.addMul h 2 0,?_,?_,?_,?_,?_⟩
    · simp only [omegaPair,addMul]; linear_combination hh-hj
    · simp only [omegaPair,addMul]; linear_combination 2*hj
    · simp only [omegaPair,addMul]; linear_combination 2*hp
    · convert he using 1
      simp only [W,addMul]; ring
    · exact ⟨f.W j,by simp only [W,addMul]; ring⟩

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

lemma minorXY {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.Y j-f.X j*f.Y h = (f.a*f.b-f.c*f.d)*(h.omegaPair j) := by
  simp only [omegaPair,X,Y] at *
  linear_combination (-f.a*h.b+f.d*h.c)*hj - (-f.a*j.b+f.d*j.c)*hh

lemma minorXZ {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.Z j-f.X j*f.Z h = f.c^2*(h.omegaPair j) := by
  simp only [omegaPair,X,Z] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.c*h.c-f.c*h.d+f.d*h.c)*hj - (-f.a*j.b+f.b*j.a-f.c*j.c-f.c*j.d+f.d*j.c)*hh

lemma minorXW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.X h*f.W j-f.X j*f.W h = f.b^2*(h.omegaPair j) := by
  simp only [omegaPair,X,W] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.b*h.b-f.c*h.d+f.d*h.c)*hj - (-f.a*j.b+f.b*j.a-f.b*j.b-f.c*j.d+f.d*j.c)*hh

lemma minorYZ {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Y h*f.Z j-f.Y j*f.Z h = f.a^2*(h.omegaPair j) := by
  simp only [omegaPair,Y,Z] at *
  linear_combination (-f.a*h.a-f.a*h.b+f.b*h.a-f.c*h.d+f.d*h.c)*hj - (-f.a*j.a-f.a*j.b+f.b*j.a-f.c*j.d+f.d*j.c)*hh

lemma minorYW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Y h*f.W j-f.Y j*f.W h = f.d^2*(h.omegaPair j) := by
  simp only [omegaPair,Y,W] at *
  linear_combination (-f.a*h.b+f.b*h.a-f.c*h.d+f.d*h.c-f.d*h.d)*hj - (-f.a*j.b+f.b*j.a-f.c*j.d+f.d*j.c-f.d*j.d)*hh

lemma minorZW {f h j : Spin} (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) :
    f.Z h*f.W j-f.Z j*f.W h = -(f.a*f.b+f.c*f.d)*(h.omegaPair j) := by
  simp only [omegaPair,Z,W] at *
  linear_combination (f.b*h.a+f.d*h.c)*hj - (f.b*j.a+f.d*j.c)*hh

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

lemma ofEven {f g : Spin} (ho : f.omegaPair g=0) (he : 2 ∣ f.W g) :
    ∃ p : Point, f.Produces g p := by
  obtain ⟨w,hw⟩ := he
  exact ⟨⟨f.X g,f.Y g,f.Z g,w,f.T g⟩,ho,rfl,rfl,rfl,hw,rfl⟩

lemma wedgeGram (p q : Point) :
    4*(p.N*q.N-(p.dot q)^2) =
      4*(p.x*q.y-q.x*p.y)^2+4*(p.x*q.z-q.x*p.z)^2+
      (p.x*(2*q.w)-q.x*(2*p.w))^2+4*(p.y*q.z-q.y*p.z)^2+
      (p.y*(2*q.w)-q.y*(2*p.w))^2+(p.z*(2*q.w)-q.z*(2*p.w))^2 := by
  simp only [Point.N,Point.dot]; ring

lemma producingDet {f h j : Spin} {p q : Point} (hp : f.Produces h p)
    (hq : f.Produces j q) :
    4*(p.N*q.N-(p.dot q)^2) = f.K*(h.omegaPair j)^2 := by
  obtain ⟨he,hx,hy,hz,hw,_⟩ := hp
  obtain ⟨je,jx,jy,jz,jw,_⟩ := hq
  rw [wedgeGram,← hx,← jx,← hy,← jy,← hz,← jz,← hw,← jw,
    minorXY he je,minorXZ he je,minorXW he je,minorYZ he je,minorYW he je,minorZW he je]
  unfold K
  ring

def Contains (f : Spin) (p : Point) := ∃ g : Spin, f.Produces g p

lemma initialBasis (f : Spin) :
    ∃ p q : Point, f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=f.K := by
  obtain ⟨h,j,hh,hj,hp,h₁,h₂⟩ := dualEven f
  obtain ⟨p,he⟩ := ofEven hh h₁
  obtain ⟨q,je⟩ := ofEven hj h₂
  have hd := producingDet he je
  rw [hp] at hd
  exact ⟨p,q,⟨h,he⟩,⟨j,je⟩,by linarith⟩

lemma combine {f : Spin} {p q : Point} (hp : f.Contains p) (hq : f.Contains q)
    (a b : ℤ) : f.Contains (p.comb q a b) := by
  obtain ⟨h,ho,hx,hy,hz,hw,ht⟩ := hp
  obtain ⟨j,jo,jx,jy,jz,jw,jt⟩ := hq
  refine ⟨h.addMul j a b,?_⟩
  simp only [Produces,omegaPair,X,Y,Z,W,T,Point.comb,addMul] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination a*ho+b*jo
  · linear_combination a*hx+b*jx
  · linear_combination a*hy+b*jy
  · linear_combination a*hz+b*jz
  · linear_combination a*hw+b*jw
  · linear_combination a*ht+b*jt

lemma copolar {f : Spin} {p q : Point} (hp : f.Contains p) (hq : f.Contains q) :
    p.polar q=0 := by
  have hc := cone (combine hp hq 1 1).choose_spec
  have he := cone hp.choose_spec
  have hd := cone hq.choose_spec
  simp only [Point.comb,Point.Q,Point.polar] at *
  linear_combination hc-he-hd

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

lemma dualAdjusted (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=1 ∧ 2 ∣ f.W j := by
  obtain ⟨h,j,hh,hj,hp⟩ := dual f
  by_cases he : 2 ∣ f.W j
  · exact ⟨h,j,hh,hj,hp,he⟩
  by_cases hd : 2 ∣ f.W h
  · refine ⟨j.addMul h (-1) 0,h,?_,hh,?_,hd⟩
    · simp only [omegaPair,addMul] at *; linear_combination -hj
    · simp only [omegaPair,addMul] at *; linear_combination hp
  refine ⟨h,j.addMul h 1 (-1),hh,?_,?_,?_⟩
  · simp only [omegaPair,addMul] at *; linear_combination hj-hh
  · simp only [omegaPair,addMul] at *; linear_combination hp
  rw [show f.W (j.addMul h 1 (-1)) = f.W j-f.W h by simp only [W,addMul]; ring]
  omega

lemma spanX {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.X g = (g.omegaPair j)*f.X h + (h.omegaPair g)*f.X j := by
  simp only [omegaPair,X] at *
  linear_combination - (f.b*g.c-f.c*g.b)*he - (h.b*j.c-h.c*j.b)*hg + (g.b*j.c-g.c*j.b)*hh - (g.b*h.c-g.c*h.b)*hj

lemma spanY {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.Y g = (g.omegaPair j)*f.Y h + (h.omegaPair g)*f.Y j := by
  simp only [omegaPair,Y] at *
  linear_combination - (f.a*g.d-f.d*g.a)*he - (h.a*j.d-h.d*j.a)*hg + (g.a*j.d-g.d*j.a)*hh - (g.a*h.d-g.d*h.a)*hj

lemma spanZ {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.Z g = (g.omegaPair j)*f.Z h + (h.omegaPair g)*f.Z j := by
  simp only [omegaPair,Z] at *
  linear_combination - (f.c*g.a-f.a*g.c)*he - (h.c*j.a-h.a*j.c)*hg + (g.c*j.a-g.a*j.c)*hh - (g.c*h.a-g.a*h.c)*hj

lemma spanW {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.W g = (g.omegaPair j)*f.W h + (h.omegaPair g)*f.W j := by
  simp only [omegaPair,W] at *
  linear_combination - (f.b*g.d-f.d*g.b)*he - (h.b*j.d-h.d*j.b)*hg + (g.b*j.d-g.d*j.b)*hh - (g.b*h.d-g.d*h.b)*hj

lemma spanT {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.T g = (g.omegaPair j)*f.T h + (h.omegaPair g)*f.T j := by
  simp only [omegaPair,T] at *
  linear_combination - (f.c*g.d-f.d*g.c)*he - (h.c*j.d-h.d*j.c)*hg + (g.c*j.d-g.d*j.c)*hh - (g.c*h.d-g.d*h.c)*hj + (h.a*j.b-h.b*j.a+h.c*j.d-h.d*j.c)*hg - (g.a*j.b-g.b*j.a+g.c*j.d-g.d*j.c)*hh + (g.a*h.b-g.b*h.a+g.c*h.d-g.d*h.c)*hj

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

def adapt (f h : Spin) := if 2 ∣ f.W h then h else h.addMul h 2 0

lemma fixedColumns {f g h j : Spin} {v : Point} (hv : f.Produces g v)
    (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) (he : h.omegaPair j=1)
    (hw : 2 ∣ f.W j) :
    ∃ u : Spin, ∃ a : ℤ, u=adapt f h ∧ f.omegaPair u=0 ∧ 2 ∣ f.W u ∧
      (u.omegaPair j=1 ∨ u.omegaPair j=2) ∧
      ∀ p q : Point, f.Produces u p → f.Produces j q → p.comb q a (h.omegaPair g) = v := by
  obtain ⟨hg,hx,hy,hz,hd,ht⟩ := hv
  have es : ∃ u : Spin, ∃ a : ℤ, u=adapt f h ∧ f.omegaPair u=0 ∧ 2 ∣ f.W u ∧
      (u.omegaPair j=1 ∨ u.omegaPair j=2) ∧
      a*(f.X u)=(g.omegaPair j)*(f.X h) ∧ a*(f.Y u)=(g.omegaPair j)*(f.Y h) ∧
      a*(f.Z u)=(g.omegaPair j)*(f.Z h) ∧ a*(f.W u)=(g.omegaPair j)*(f.W h) ∧
      a*(f.T u)=(g.omegaPair j)*(f.T h) := by
    by_cases hh' : 2 ∣ f.W h
    · exact ⟨h,g.omegaPair j,by simp [adapt,hh'],hh,hh',.inl he,rfl,rfl,rfl,rfl,rfl⟩
    have hm := spanW hg hh hj he
    have hd' : 2 ∣ g.omegaPair j := by
      have hp : 2 ∣ g.omegaPair j*(f.W h) := by
        rw [eq_sub_iff_add_eq.mpr hm.symm,hd]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hw _)
      exact ((Int.prime_two.dvd_or_dvd hp).resolve_right hh')
    obtain ⟨a,ha⟩ := hd'
    refine ⟨h.addMul h 2 0,a,by simp [adapt,hh'],?_,⟨f.W h,?_⟩,.inr ?_,?_,?_,?_,?_,?_⟩
    · simp only [omegaPair,addMul] at *; linear_combination 2*hh
    · simp only [W,addMul]; ring
    · simp only [omegaPair,addMul] at *; linear_combination 2*he
    all_goals rw [ha]; simp only [X,Y,Z,W,T,addMul]; ring
  obtain ⟨u,a,had,hu,hd',hj',ex,ey,ez,ew,et⟩ := es
  refine ⟨u,a,had,hu,hd',hj',?_⟩
  intro p q hp hq
  obtain ⟨_,px,py,pz,pw,pt⟩ := hp
  obtain ⟨_,qx,qy,qz,qw,qt⟩ := hq
  have mx := spanX hg hh hj he
  have my := spanY hg hh hj he
  have mz := spanZ hg hh hj he
  have mw := spanW hg hh hj he
  have mt := spanT hg hh hj he
  rw [px] at ex
  rw [py] at ey
  rw [pz] at ez
  rw [pw] at ew
  rw [pt] at et
  rw [qx,hx] at mx
  rw [qy,hy] at my
  rw [qz,hz] at mz
  rw [qw,hd] at mw
  rw [qt,ht] at mt
  have e₁ : a*p.x+h.omegaPair g*q.x = v.x := by linear_combination ex-mx
  have e₂ : a*p.y+h.omegaPair g*q.y = v.y := by linear_combination ey-my
  have e₃ : a*p.z+h.omegaPair g*q.z = v.z := by linear_combination ez-mz
  have e₄ : a*p.w+h.omegaPair g*q.w = v.w := by linarith only [ew,mw]
  have e₅ : a*p.t+h.omegaPair g*q.t = v.t := by linear_combination et-mt
  unfold Point.comb
  rw [e₁,e₂,e₃,e₄,e₅]

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

def Basis (f : Spin) (v : Point) (D : ℤ) (p q : Point) :=
  f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=D ∧
  ∃ a b : ℤ, p.comb q a b=v

lemma basisPos {f : Spin} {v p q : Point} {D : ℤ}
    (hp : Basis f v D p q) (hd : 0 < D) : 0 < p.N := by
  have h₁ := hp.2.2.1
  have h₂ : 0 < p.N*q.N := by nlinarith [sq_nonneg (p.dot q)]
  exact pos_of_mul_pos_left h₂ (by unfold Point.N; positivity)

lemma switched {f : Spin} {v p q : Point} {D : ℤ}
    (hp : Basis f v D p q) (k : ℤ) : Basis f v D (q.comb p 1 (-k)) p := by
  obtain ⟨hp,hq,hd,a,b,he⟩ := hp
  refine ⟨combine hq hp _ _,hp,?_,b,a+b*k,?_⟩
  · rw [Point.norm_comb]
    rw [show (q.comb p 1 (-k)).dot p = q.dot p - k*p.N by
          simp only [Point.comb,Point.dot,Point.N]; ring,
        show q.dot p = p.dot q by unfold Point.dot; ring]
    linear_combination hd
  · rw [← he]
    simp only [Point.comb]
    congr 1 <;> ring

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

lemma pointOfGood {n : ℕ} (h : Good n) :
    ∃ p : Point, p.Q=0 ∧ 0 ≤ p.x*p.y ∧ p.N=n := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := h
  rw [← sq] at ht
  exact ⟨⟨x,y,z,w,t⟩,sub_eq_zero.mpr ht,show (0:ℤ) ≤ x*(y:ℤ) by positivity,hn.symm⟩

lemma ofPoint {n : ℕ} {p : Point} (hq : p.Q=0) (hs : 0 ≤ p.x*p.y) (hn : p.N=n) :
    Good n := ofInt p.x p.y p.z p.w p.t hs hn.symm (sub_eq_zero.mp hq)

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Cornacchia

def F (A B C a b : ℤ) := A*a^2+2*B*a*b+C*b^2

structure Class (n A B C d N h : ℤ) : Prop where
  hd : 0 < d
  hN : 0 < N
  prod : n=d*N
  divisor : d ∣ A
  lower : 0 ≤ h
  upper : h<N
  root : n ∣ F A B C h d

lemma gcdSplit (b n : ℤ) (hn : 0<n) :
    ∃ d N Y : ℤ, 0 < d ∧ 0 < N ∧ n=d*N ∧ b=d*Y ∧ IsCoprime Y N := by
  obtain ⟨N,hN⟩ := Int.gcd_dvd_right b n
  obtain ⟨Y,hY⟩ := Int.gcd_dvd_left b n
  have hd : 0 < (Int.gcd b n : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right b hn.ne'
  refine ⟨_,N,Y,hd,pos_of_mul_pos_right (hN ▸ hn) hd.le,hN,hY,?_⟩
  obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, (Int.gcd b n : ℤ)=b*x+n*y :=
    ⟨_,_,Int.gcd_eq_gcd_ab _ _⟩
  refine ⟨x,y,?_⟩
  apply mul_left_cancel₀ hd.ne'
  linear_combination -hxy - x*hY - y*hN

end FourSquareRefinement.Cornacchia

namespace FourSquareRefinement.Cornacchia

lemma residue {N Y : ℤ} (hN : 0 < N) (hc : IsCoprime Y N) (a : ℤ) :
    ∃ h : ℤ, 0 ≤ h ∧ h < N ∧ ∃ j : ℤ, a=h*Y+N*j := by
  obtain ⟨s,t,he⟩ := hc
  refine ⟨(a*s)%N,Int.emod_nonneg _ hN.ne',Int.emod_lt_of_pos _ hN,a*t+Y*((a*s)/N),?_⟩
  linear_combination -a*he-Y*Int.emod_add_mul_ediv (a*s) N

end FourSquareRefinement.Cornacchia

namespace FourSquareRefinement.Spin

def Full (f : Spin) (D : ℤ) (p q : Point) :=
  f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=D ∧
  ∀ v, f.Contains v → ∃ a b : ℤ, p.comb q a b=v

lemma fullExists (f : Spin) :
    ∃ p q : Point, ∃ D : ℤ, (4*D=f.K ∨ D=f.K) ∧ Full f D p q := by
  obtain ⟨h,j,hh,hj,he,hw⟩ := dualAdjusted f
  obtain ⟨q,hq⟩ := ofEven hj hw
  obtain ⟨u,_,rfl,hu,hw',he',_⟩ := fixedColumns hq hh hj he hw
  obtain ⟨p,hp⟩ := ofEven hu hw'
  refine ⟨p,q,_,?_,⟨_,hp⟩,⟨j,hq⟩,rfl,?_⟩
  · have hd := producingDet hp hq
    rcases he' with h|h
    · left; rw [h] at hd; simpa using hd
    · right; rw [h] at hd; linarith
  · rintro v ⟨g,hg⟩
    obtain ⟨u,a,rfl,_,_,_,hm⟩ := fixedColumns hg hh hj he hw
    exact ⟨_,_,hm p q hp hq⟩

variable {f : Spin} {D : ℤ} {p q : Point}

lemma Full.atPoint (h : Full f D p q) {v : Point} (hv : f.Contains v) :
    Basis f v D p q := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2 v hv⟩

lemma Full.switch (h : Full f D p q) (k : ℤ) : Full f D (q.comb p 1 (-k)) p := by
  have hs := switched (h.atPoint h.1) k
  exact ⟨hs.1,hs.2.1,hs.2.2.1,fun _ hv => (switched (h.atPoint hv) k).2.2.2⟩

lemma Full.exchange (h : Full f D p q) : Full f D q p := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · rw [mul_comm,show q.dot p=p.dot q by unfold Point.dot; ring]; exact h.2.2.1
  · intro v hv
    obtain ⟨a,b,he⟩ := h.2.2.2 v hv
    refine ⟨b,a,?_⟩
    rw [← he]; simp only [Point.comb]; congr 1 <;> ring

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

structure Fixed (f : Spin) (p q : Point) : Prop where
  full : Full f (p.N*q.N-(p.dot q)^2) p q
  det : 4*(p.N*q.N-(p.dot q)^2)=f.K ∨ p.N*q.N-(p.dot q)^2=f.K
  pos : 0 < p.N
  order : p.N ≤ q.N
  middle : 2*|p.dot q| ≤ p.N
  bound : 3*p.N^2 ≤ 4*(p.N*q.N-(p.dot q)^2)

lemma fixedGauss {f : Spin} {D : ℤ} (hK : 0<f.K)
    (he : 4*D=f.K ∨ D=f.K) (p q : Point) (h : Full f D p q) : ∃ x y, Fixed f x y := by
  have ha := basisPos (h.atPoint h.1) (by omega)
  obtain ⟨k,hk,hk'⟩ := center p.N (p.dot q) ha
  let r := q.comb p 1 (-k)
  have hs : Full f D r p := h.switch k
  rcases lt_or_ge r.N p.N with hlt|hle
  · exact fixedGauss hK he r p hs
  have hb : p.dot r = p.dot q - p.N*k := by
    simp only [r,Point.dot,Point.comb,Point.N]; ring
  rw [← hb] at hk hk'
  have hd := hs.exchange.2.2.1
  refine ⟨p,r,by rw [hd]; exact hs.exchange,by rw [hd]; exact he,ha,hle,?_,?_⟩
  · rcases le_total 0 (p.dot r) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
termination_by p.N.toNat
decreasing_by
  change r.N.toNat < p.N.toNat
  omega

lemma fixedExists {f : Spin} (hK : 0<f.K) : ∃ p q, Fixed f p q := by
  obtain ⟨p,q,D,he,h⟩ := fullExists f
  exact fixedGauss hK he p q h

end FourSquareRefinement.Spin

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

namespace FourSquareRefinement.Point

lemma symmDot (u v : Point) : u.dot v=v.dot u := by unfold dot; ring

lemma bilinear (u v : Point) (a b c d : ℤ) :
    (u.comb v a b).dot (u.comb v c d) =
    a*c*u.N+(a*d+b*c)*(u.dot v)+b*d*v.N := by
  simp only [dot,N,comb]; ring

end FourSquareRefinement.Point

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

def exchangePoint (p : Point) : Point := ⟨p.y,p.x,-p.w,-p.z,-p.t⟩

lemma exchangeNorm (p : Point) : (exchangePoint p).N=p.N := by
  simp only [exchangePoint,Point.N]; ring

lemma exchangeSign (p : Point) : (exchangePoint p).x*(exchangePoint p).y=p.x*p.y :=
  mul_comm _ _

lemma exchangeTwice (p : Point) : exchangePoint (exchangePoint p)=p := by
  cases p; simp [exchangePoint]

def paired (f : Spin) : Prop := 2 ∣ f.b ∧ 2 ∣ f.d

lemma lowerPair (hp : f.Produces g p) (he : paired f) :
    ∃ u v : Spin, u.Produces v (exchangePoint p) ∧ 2*u.H=f.H ∧ u.K*4=f.K := by
  obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := he
  refine ⟨⟨b,f.a,d,f.c⟩,⟨g.b,2*g.a,g.d,2*g.c⟩,?_,?_,?_⟩
  · simp only [Produces,omegaPair,X,Y,Z,W,T,exchangePoint,hb,hd] at hp ⊢
    obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hp
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · simp only [H,hb,hd]; ring
  simp only [K,hb,hd]; ring

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

def low (f : Spin) (p : Point) :=
  ∀ u v : Spin, u.Produces v p ∨ u.Produces v (exchangePoint p) → f.H≤u.H

lemma lowPair (hq : p.Q=0) (hn : 0<p.N) :
    ∃ q : Point, (q=p ∨ q=exchangePoint p) ∧ ∃ f g, f.Produces g q ∧ low f q := by
  have hq' : (exchangePoint p).Q=0 := by
    simp only [Point.Q,exchangePoint] at hq ⊢
    linarith
  obtain ⟨f,g,h,_,_,hm⟩ := reduced hq hn
  obtain ⟨u,v,h',_,_,hm'⟩ := reduced hq' (by rwa [exchangeNorm])
  rcases le_total f.H u.H with hl|hl
  · refine ⟨p,.inl rfl,f,g,h,?_⟩
    rintro x y (hx|hx)
    · exact hm x y hx
    exact hl.trans (hm' x y hx)
  refine ⟨exchangePoint p,.inr rfl,u,v,h',?_⟩
  rintro x y (hx|hx)
  · exact hm' x y hx
  rw [exchangeTwice] at hx
  exact hl.trans (hm x y hx)

lemma low.even {u v : Spin} (hl : low f p) (hu : u.Produces v p) (he : paired u) :
    2*f.H ≤ u.H := by
  obtain ⟨u',v',hh,hv,_⟩ := lowerPair hu he
  linarith [hl u' v' (.inr hh)]

lemma low.odd (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) : ¬ paired f := by
  intro he
  linarith [hl.even hp he,Hpos hp hn]

lemma low.three (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) : ¬3 ∣ f.K := by
  intro h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := Kmod f h
  let v := Spin.mk a b c d
  have he : v.Produces (g.addMul g 3 0) p := by
    simp only [Produces,v,omegaPair,X,Y,Z,W,T,addMul,ha,hb,hc,hd] at hp ⊢
    obtain ⟨ho,hx,hy,hz,hw,ht⟩ := hp
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hv : f.H=9*v.H := by simp only [H,v,ha,hb,hc,hd]; ring
  linarith [hl _ _ (.inl he),Hpos hp hn]

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

lemma parityShift (hp : f.Produces g p) (ho : ¬paired f) :
    ∃ r : ℤ, 2 ∣ r*f.b-g.b ∧ 2 ∣ r*f.d-g.d := by
  have he : ∀ b d e j : ZMod 2, ¬ (b=0 ∧ d=0) → b*j-d*e=0 →
      (e=0 ∧ j=0) ∨ (e=b ∧ j=d) := by decide
  have hwd : (2:ℤ) ∣ f.b*g.d-f.d*g.b := ⟨p.w,hp.2.2.2.2.1⟩
  have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hwd
  push_cast at hw
  have hh : ¬((f.b:ZMod 2)=0 ∧ (f.d:ZMod 2)=0) := by
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ho
  rcases he _ _ _ _ hh hw with ⟨hb,hd⟩|⟨hb,hd⟩
  · simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb hd
    refine ⟨0,?_,?_⟩ <;> simp only [zero_mul,zero_sub,dvd_neg] <;> assumption
  refine ⟨1,?_,?_⟩ <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <;>
    push_cast <;> simp only [one_mul,hb,hd,sub_self]

lemma nearEven (hp : f.Produces g p) (ho : ¬paired f) (hn : 0<f.H) :
    ∃ k : ℤ, paired (f.addMul g k (-1)) ∧ |f.dot g-f.H*k|≤f.H := by
  obtain ⟨r,⟨x,hb⟩,⟨y,hd⟩⟩ := parityShift hp ho
  obtain ⟨j,h1,h2⟩ := center (2*f.H) (f.dot g-r*f.H) (by omega)
  refine ⟨r+2*j,⟨⟨x+j*f.b,?_⟩,⟨y+j*f.d,?_⟩⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · simp only [addMul]; linarith
  · simp only [addMul]; linarith
  · linarith
  linarith

lemma low.height (hl : low f p) (hp : f.Produces g p) (hn : 0<p.N) :
    f.H^2 ≤ f.H*g.H-(f.dot g)^2 := by
  have hh := Hpos hp hn
  obtain ⟨k,he,hk⟩ := nearEven hp (hl.odd hp hn) hh
  have hv := hl.even (changeBasis hp k) he
  have hle := mul_le_mul_of_nonneg_left hv hh.le
  rw [heightFormula] at hle
  nlinarith [sq_abs (f.dot g-f.H*k),abs_nonneg (f.dot g-f.H*k)]

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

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

lemma notFour (ho : ¬paired f) : ¬4 ∣ f.K := by
  have hb := powers f.b
  have hd := powers f.d
  have ha := powers (f.a*f.b+f.c*f.d)
  unfold paired at ho
  unfold K
  omega

lemma prodBit (x y : ℤ) : x*y%2=0 ↔ x%2=0 ∨ y%2=0 := by
  have hp : Prime (2:ℤ) := by norm_num
  simp only [← Int.dvd_iff_emod_eq_zero,hp.dvd_mul]

lemma bothOdd (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3) (hk : f.K%2=1) :
    f.b%2=1 ∧ f.d%2=1 := by
  have hf : ∀ a b c d e i j k : ZMod 2,
      ¬(b=0 ∧ d=0) → 4*a^4+b^4+4*c^4+d^4+4*(a*b-c*d)^2+(a*b+c*d)^2=1 →
      b*k-d*i=0 → a*i-b*e+c*k-d*j=0 →
      ((b*j-c*i=0 ∨ a*k-d*e=0) ∧ c*e-a*j=0) ∨ (b≠0 ∧ d≠0) := by decide
  have hne : ¬ ((f.b:ZMod 2)=0 ∧ (f.d:ZMod 2)=0) := by
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ho
  have hK : (f.K:ZMod 2)=1 := by
    rw [← sub_eq_zero,← Int.cast_one (R:=ZMod 2),← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have hw : (f.W g:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨p.w,hp.2.2.2.2.1⟩
  have hm : (f.omegaPair g:ZMod 2)=0 := by rw [hp.1]; simp
  have hx : (p.x:ZMod 2)=((f.X g:ℤ):ZMod 2) := by rw [hp.2.1]
  have hy : (p.y:ZMod 2)=((f.Y g:ℤ):ZMod 2) := by rw [hp.2.2.1]
  have hz : (p.z:ZMod 2)=((f.Z g:ℤ):ZMod 2) := by rw [hp.2.2.2.1]
  simp only [K,omegaPair,X,Y,Z,W] at hK hw hm hx hy hz
  push_cast at hK hw hm hx hy hz
  have hu := hf _ _ _ _ _ _ _ _ hne hK hw hm
  rw [← hx,← hy,← hz] at hu
  simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  rcases hu with hu|hu
  · have sq4 (x : ℤ) : x^2%4=0 ∧ 2 ∣ x ∨ x^2%4=1 ∧ ¬2 ∣ x := by
      have := powers x
      omega
    unfold Point.N at hn
    have ha := sq4 p.x
    have hb := sq4 p.y
    have hc := sq4 p.z
    have hd := sq4 p.w
    omega
  omega

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

lemma oddResidue (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3)
    (hk : f.K%2=1) : f.K%8=3 := by
  obtain ⟨hb,hd⟩ := bothOdd hp ho hn hk
  have hb' : f.b^4%8=1 := by have := powers f.b; omega
  have hd' : f.d^4%8=1 := by have := powers f.d; omega
  unfold K at hk ⊢
  have h₁ := powers (f.a*f.b+f.c*f.d)
  have h₂ := powers (f.a*f.b-f.c*f.d)
  have h₃ := powers f.a
  have h₄ := powers f.c
  have he := prodBit f.a f.b
  have hi := prodBit f.c f.d
  have hh : (f.a*f.b+f.c*f.d)%2=1 := by omega
  have hj : (f.a*f.b-f.c*f.d)^2%8=1 := by omega
  have hu : (f.a*f.b+f.c*f.d)^2%8=1 := by omega
  omega

lemma residue (hp : f.Produces g p) (ho : ¬paired f) (hn : p.N%4=3) :
    f.K%8=2 ∨ f.K%8=3 ∨ f.K%8=6 := by
  by_cases h : f.K%2=1
  · exact .inr (.inl (oddResidue hp ho hn h))
  have h' := notFour ho
  omega

end FourSquareRefinement.Spin

namespace FourSquareRefinement.Spin

variable {p : Point} {f g : Spin} {n : ℕ}

structure Tight (n : ℕ) (f : Spin) : Prop where
  pos : 0 < f.H
  height : f.H^2 ≤ 8*(n:ℤ)
  bound : f.K ≤ 9*(n:ℤ)
  unit : ¬3 ∣ f.K
  odd : ¬paired f
  res : n%4=3 → f.K%8=2 ∨ f.K%8=3 ∨ f.K%8=6

lemma tightOfGood (hn : 0<n) (hg : Good n) :
    ∃ f : Spin, Tight n f ∧ ∃ p : Point, f.Contains p ∧ 0≤p.x*p.y ∧ p.N=n := by
  obtain ⟨p,hq,hs,hpn⟩ := pointOfGood hg
  obtain ⟨q,hqq,f,g,hp,hl⟩ := lowPair hq (by omega)
  have hh : q.N=n ∧ 0≤q.x*q.y := by
    rcases hqq with rfl|rfl
    · exact ⟨hpn,hs⟩
    rw [exchangeSign,exchangeNorm]; exact ⟨hpn,hs⟩
  have hq' := hh.1
  have hpos : 0<q.N := by omega
  have he := hl.odd hp hpos
  have hu := (hl.height hp hpos).trans (gramBound hp)
  rw [hq'] at hu
  exact ⟨f,⟨Hpos hp hpos,hu,by linarith [Kbound f],hl.three hp hpos,he,
    fun h => residue hp he (by omega)⟩,q,⟨g,hp⟩,hh.2,hh.1⟩

end FourSquareRefinement.Spin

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

lemma both_sum (N : ℕ) : ∑ d ∈ Icc 1 N, both d=mass N+twist N := by
  simp only [both,sum_add_distrib,mass,twist]

end FourSquareRefinement.Weight

namespace FourSquareRefinement.Circle

open Quaternion Rotor

variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma two_ne (hp : p.Prime) (h : p≠2) : (2:ZMod p)≠0 := by
  have ht : ¬p ∣ 2 := by
    intro hd
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) hd
    omega
  simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ht)

end FourSquareRefinement.Circle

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

lemma Data.upperB (s : Data Q L B J) (hl : Q≤L) : 4*B≤9*Q := by
  apply le_of_mul_le_mul_left _ s.low
  have hu : L≤2*Q := by nlinarith [s.upper,s.pos]
  nlinarith [s.norm,s.sign,s.angle,mul_nonneg (sub_nonneg.mpr hl)
    (show 0≤8*Q-L by linarith [s.pos])]

lemma Data.budget (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) :
    2*Q*(L-Q)+Q*(B-2*Q)≤J^2 := by
  nlinarith [s.norm,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

lemma Data.delta (s : Data Q L B J) : 0≤L+B-2*J ∧ J≤Q := by
  have he : L≤2*Q := by nlinarith [s.upper,s.pos]
  have := s.angle
  have := s.order
  have := s.low
  omega

lemma Data.gap (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) :
    Q*(L+B-2*J)≤3*Q^2-2*Q*J+J^2 := by
  linarith [s.budget hl hb,mul_nonneg s.pos.le (sub_nonneg.mpr hl)]

lemma Data.wide (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : Q≤5*J) :
    (L+B-2*J)^2 < 7*Q^2 := by
  obtain ⟨ha,hu⟩ := s.delta
  have h : 25*(L+B-2*J)≤66*Q := by
    apply le_of_mul_le_mul_left _ s.pos
    nlinarith only [s.gap hl hb,mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hu),hj,
      mul_nonneg s.pos.le (sub_nonneg.mpr hj)]
  nlinarith [s.pos]

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma Data.near (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : 5*J≤Q) :
    50*L≤51*Q ∧ 25*B≤51*Q ∧ 5*(L+B-2*J)≤15*Q-9*J := by
  have h₁ := s.budget hl hb
  have h₂ := mul_nonneg s.pos.le (sub_nonneg.mpr hl)
  have h₃ := mul_nonneg s.pos.le (sub_nonneg.mpr hb)
  have h₄ : 25*J^2≤Q^2 := by nlinarith [s.sign]
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ s.pos <;>
    linarith [mul_nonneg s.sign (sub_nonneg.mpr hj)]

lemma Data.parts (s : Data Q L B J) (hl : Q≤L) (hb : 2*Q≤B) (hj : 5*J≤Q)
    (hf : Q^2≤L^2-2*f^2) (hg : 4*Q^2≤B^2-2*g^2) :
    25*(4*f^2+g^2)≤51*J^2 := by
  obtain ⟨ha,hb',_⟩ := s.near hl hb hj
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')
  linarith only [s.budget hl hb,hf,hg,h₁,h₂,mul_nonneg s.pos.le (sub_nonneg.mpr hl),mul_nonneg s.pos.le (sub_nonneg.mpr hb)]

lemma cross_est (hq : 0<Q) (hj : 0≤J) (hs : 5*J≤Q)
    (hg : 25*(4*f^2+g^2)≤51*J^2) (hh : h^2=Q^2+4*f*g) :
    10*(h-f-g)^2≥10*Q^2-41*Q*J := by
  have h₁ : 25*(f+g)^2 ≤ 64*J^2 := by
    linarith [sq_nonneg (4*f-g),sq_nonneg J]
  have h₂ : 25*(f-g)^2 ≤ 64*J^2 := by
    linarith [sq_nonneg (4*f+g),sq_nonneg J]
  have ha : 5*(f+g)≤8*J ∧ -(8*J)≤5*(f+g) := by constructor <;> nlinarith
  have hb : 10*h≤11*Q ∧ -(11*Q)≤10*h := by
    constructor <;> nlinarith [sq_nonneg (f-g)]
  have hc := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2)
  have hd := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.1)
  linarith only [hc,hd,hh,h₂,sq_nonneg (f+g),mul_nonneg hj (sub_nonneg.mpr hs),sq_nonneg J]

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma Data.strict (s : Data Q L B J) (hl : Q<L) (hb : 2*Q≤B) : 0<J := by
  have h := s.budget hl.le hb
  have he : 0<Q*(L-Q) := mul_pos s.pos (sub_pos.mpr hl)
  have ht := s.sign
  have hu := mul_nonneg s.pos.le (sub_nonneg.mpr hb)
  by_contra! hh
  have : J=0 := by omega
  rw [this] at h
  linarith

lemma Data.close (s : Data Q L B J) (hl : Q<L) (hb : 2*Q≤B)
    (hf : Q^2≤L^2-2*f^2) (hg : 4*Q^2≤B^2-2*g^2) (hh : h^2=Q^2+4*f*g) :
    (L+B-2*J)^2-2*(h-f-g)^2 < 7*Q^2 := by
  rcases le_total Q (5*J) with hj|hj
  · linarith [s.wide hl.le hb hj,sq_nonneg (h-f-g)]
  have ha := s.parts hl.le hb hj hf hg
  have ht := cross_est s.pos s.sign hj ha hh
  have hu := (s.near hl.le hb hj).2.2
  have hm := mul_self_le_mul_self (show 0≤5*(L+B-2*J) by linarith [s.delta.1]) hu
  have hp := mul_pos s.pos (s.strict hl hb)
  linarith only [hm,ht,hp,mul_nonneg s.sign (sub_nonneg.mpr hj)]

lemma mod_eight (x y : ℤ) : (len x y:ZMod 8)≠7 := by
  unfold len
  push_cast
  exact (by decide : ∀ i j : ZMod 8, i^2+2*j^2≠7) _ _

lemma difference (s : Data Q (len x y) (len a b) (dot x y a b))
    (hQ : (Q:ZMod 8)=7) (hd : (x*b-y*a)^2=Q^2)
    (hf : Q^2≤form x y) (hg : 4*Q^2≤form a b) :
    form (x-a) (y-b)<7*Q^2 := by
  rw [f_eq] at hf hg
  have hl : Q<len x y := by
    refine lt_of_le_of_ne (by nlinarith [s.low,s.pos,sq_nonneg (x*y)]) ?_
    intro h
    exact mod_eight x y (by rw [← h,hQ])
  have hb : 2*Q≤len a b := by nlinarith [s.order,s.pos,sq_nonneg (a*b)]
  have hh : (x*b+y*a)^2=Q^2+4*(x*y)*(a*b) := by linear_combination hd
  apply lt_of_eq_of_lt _ (s.close hl hb hf hg hh)
  unfold form len dot; ring

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def near (Q x y : ℤ) := ∃ c d : ℤ, (c*x+d*y)^2=Q^2

structure Sample (q : ℕ) (x y : ℤ) : Prop where
  witness : near q x y
  pos : 0<form x y
  divides : (q:ℤ) ∣ form x y
  lim : form x y<7*(q:ℤ)^2
  alt : form x y<(q:ℤ)^2 ∨ (form x y:ZMod 8)=7

def available (q : ℕ) := ∃ x y : ℤ, Sample q x y

lemma near_pos (hQ : 0<Q) (hn : near Q x y) : 0<form x y := by
  obtain ⟨a,b,he⟩ := hn
  apply f_pos
  unfold len
  by_contra! h
  have hx : x=0 := by nlinarith
  have hy : y=0 := by nlinarith
  rw [hx,hy] at he
  nlinarith

lemma short (hq : 0<q) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (hs : form x y<(q:ℤ)^2) : available q :=
  ⟨x,y,hn,near_pos (by exact_mod_cast hq) hn,hd,by nlinarith,.inl hs⟩

lemma half (hq : q.Prime) (h₇ : q%8=7) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (he : 2 ∣ x) (hs : form x y<4*(q:ℤ)^2) : available q := by
  obtain ⟨a,rfl⟩ := he
  rw [halve] at hd hs
  have h : ¬(q:ℤ) ∣ 4 := by
    intro h'
    have := Int.le_of_dvd (by decide : (0:ℤ)<4) h'
    omega
  obtain ⟨c,d,hc⟩ := hn
  apply short hq.pos (x:=y) (y:=a)
  · exact ⟨d,2*c,by rw [← hc];ring⟩
  · exact ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hd).resolve_left h
  linarith

lemma odd_square (hx : ¬(2:ℤ) ∣ x) : (x:ZMod 8)^2=1 := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, x=2*a+1 := ⟨x/2,by omega⟩
  push_cast
  exact (by decide : ∀ a : ZMod 8, (2*a+1)^2=1) _

lemma both (hq : 0<q) (hn : near q x y) (hd : (q:ℤ) ∣ form x y)
    (hx : ¬(2:ℤ) ∣ x) (hy : ¬(2:ℤ) ∣ y) (hs : form x y<7*(q:ℤ)^2) : available q := by
  refine ⟨x,y,hn,near_pos (by exact_mod_cast hq) hn,hd,hs,.inr ?_⟩
  unfold form
  push_cast
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,odd_square hx,odd_square hy]
  decide

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma select (hq : q.Prime) (h₇ : q%8=7)
    (s : Data q (len x y) (len a b) (dot x y a b))
    (hd : (x*b-y*a)^2=(q:ℤ)^2)
    (h₁ : (q:ℤ) ∣ form x y) (h₂ : (q:ℤ) ∣ form a b)
    (h₃ : (q:ℤ) ∣ form (x-a) (y-b)) : available q := by
  have hn : near q x y := ⟨b,-a,by rw [← hd];ring⟩
  have hn' : near q a b := ⟨-y,x,by rw [← hd];ring⟩
  have hu := s.upper
  have hv := f_le x y
  have hz := sq_pos_of_pos s.pos
  rcases lt_or_ge (form x y) ((q:ℤ)^2) with hl|hl
  · exact short hq.pos hn h₁ hl
  by_cases hx : 2 ∣ x
  · exact half hq h₇ hn h₁ hx (by linarith)
  by_cases hy : 2 ∣ y
  case neg => exact both hq.pos hn h₁ hx hy (by linarith)
  have hb : ¬(2:ℤ) ∣ b := by
    intro hb
    have hh : 2 ∣ x*b-y*a := dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hy _)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he|he <;> omega
  have hB := s.upperB (by nlinarith [s.low])
  by_cases ha : 2 ∣ a
  case neg => exact both hq.pos hn' h₂ ha hb (by nlinarith [s.order,s.low,f_le a b,s.pos])
  rcases lt_or_ge (form a b) (4*(q:ℤ)^2) with hh|hh
  · exact half hq h₇ hn' h₂ ha hh
  have hQ : ((q:ℤ):ZMod 8)=7 := by
    rw [Int.cast_natCast,← ZMod.natCast_mod q 8,h₇]
    rfl
  exact both hq.pos ⟨b,-a,by rw [← hd];ring⟩ h₃ (by omega) (by omega)
    (difference s hQ hd hl hh)

lemma vanishes {r : ZMod q} (hr : r^4+2*r^2+4=0) (he : (x:ZMod q)=r*y) :
    (q:ℤ) ∣ form x y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,form]
  push_cast
  rw [he]
  linear_combination (y:ZMod q)^4*hr

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma solve (hq : q.Prime) (h₇ : q%8=7) (h₃ : IsSquare (-3:ZMod q)) :
    ∃ r : ZMod q, r^4+2*r^2+4=0 := by
  have : Fact q.Prime := ⟨hq⟩
  have ht := Circle.two_ne hq (by omega)
  obtain ⟨s,hs⟩ := h₃
  let u := (s-1)/2
  have hu : u^2+u+1=0 := by
    unfold u
    field_simp
    linear_combination -hs
  have h1 : u^3=1 := by linear_combination (u-1)*hu
  have h2 : IsSquare (2:ZMod q) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr h₇)
  have hh : IsSquare u := ⟨u^2,by linear_combination -u*h1⟩
  obtain ⟨r,hr⟩ := h2.mul hh
  refine ⟨r,?_⟩
  rw [← sq] at hr
  rw [show (4:ℕ)=2*2 by decide,pow_mul,← hr]
  linear_combination 4*hu

lemma produce (hq : q.Prime) (h₇ : q%8=7) (h₃ : IsSquare (-3:ZMod q)) :
    available q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r,hr⟩ := solve hq h₇ h₃
  have hh : 0<(q:ℤ) := by exact_mod_cast hq.pos
  obtain ⟨x,y,a,b,hd,hx,ha,hl,ho,hj,hu⟩ :=
    basis q hq.pos r q 0 r.val 1 (by unfold len;positivity) (by ring) (by simp) (by simp)
  apply select hq h₇ ⟨hh,hl,ho,hj,hu,by rw [gram,hd]⟩ hd (vanishes hr hx) (vanishes hr ha)
  apply vanishes hr
  push_cast
  rw [hx,ha,mul_sub]

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma common (hq : q.Prime) (h₇ : q%8=7) (s : Sample q x y)
    (hl : l.Prime) (hx : (l:ℤ) ∣ x) (hy : (l:ℤ) ∣ y) : False := by
  obtain ⟨a,b,he⟩ := s.witness
  have hd : (l:ℤ) ∣ a*x+b*y := dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  have hh : (l:ℤ) ∣ (q:ℤ) := (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    (by rw [← he];exact pow_dvd_pow_of_dvd hd 2)
  have : l=q := (Nat.prime_dvd_prime_iff_eq hl hq).mp (Int.natCast_dvd_natCast.mp hh)
  subst l
  obtain ⟨c,rfl⟩ := hx
  obtain ⟨d,rfl⟩ := hy
  have hz : (q:ℤ)^4 ∣ form ((q:ℤ)*c) ((q:ℤ)*d) :=
    ⟨form c d,by unfold form;ring⟩
  have h := (Int.le_of_dvd s.pos hz).trans_lt s.lim
  have ha : (7:ℤ)≤q := by omega
  have hb : 7≤(q:ℤ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (q:ℤ))]

lemma roots [Fact l.Prime] (ht : (2:ZMod l)≠0) {X Y : ZMod l} (hy : Y≠0)
    (he : X^4+2*X^2*Y^2+4*Y^4=0) : IsSquare (-3:ZMod l) ∧ IsSquare (2:ZMod l) := by
  let u := X^2/(2*Y^2)
  have h : u^2+u+1=0 := by
    unfold u
    field_simp
    linear_combination he
  have hu : u^3=1 := by linear_combination (u-1)*h
  refine ⟨⟨2*u+1,?_⟩,⟨X*u/Y,?_⟩⟩
  · linear_combination -4*h
  have hv : u*(2*Y^2)=X^2 := div_mul_cancel₀ _ (mul_ne_zero ht (pow_ne_zero 2 hy))
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy hy)]
  linear_combination u^2*hv - 2*Y^2*hu

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma divisor (hq : q.Prime) (h₇ : q%8=7) (s : Sample q x y)
    (hl : l.Prime) (ht : l≠2) (hd : (l:ℤ) ∣ form x y) :
    (l%8=1 ∨ l%8=7) ∧ IsSquare (-3:ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,form] at hd
  push_cast at hd
  have hy : (y:ZMod l)≠0 := by
    intro h
    have hx : (x:ZMod l)=0 := by simpa [h] using hd
    exact common hq h₇ s hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  obtain ⟨h₃,h₂⟩ := roots (Circle.two_ne hl ht) hy hd
  exact ⟨(ZMod.exists_sq_eq_two_iff ht).mp h₂,h₃⟩

lemma tiny (h₇ : q%8=7) (s : Sample q x y) (hl : l%8=7)
    (he : form x y=(q:ℤ)*(l*n:ℕ)) : l<q := by
  have hq : 0<(q:ℤ) := by omega
  have h₀ := s.pos
  have hu := s.lim
  rw [he,Nat.cast_mul] at h₀ hu
  have hp : 0<n := by by_contra! h; have : n=0 := (by omega); simp [this] at h₀
  by_contra! hh
  have h₁ : (q:ℤ)^2≤form x y := by
    rw [he,sq]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact_mod_cast hh.trans (Nat.le_mul_of_pos_right _ hp)
  have h₂ : n<7 := by
    by_contra! h
    have he' := Nat.mul_le_mul hh h
    have hu' : q*(l*n)<7*q^2 := by exact_mod_cast (show (q:ℤ)*(l*n:ℤ)<7*(q:ℤ)^2 from hu)
    nlinarith [Nat.mul_le_mul_left q he']
  have hc := s.alt.resolve_left (not_lt.mpr h₁)
  rw [he] at hc
  push_cast at hc
  have hq' : (q:ZMod 8)=7 := by rw [← ZMod.natCast_mod q 8,h₇]; rfl
  have hl' : (l:ZMod 8)=7 := by rw [← ZMod.natCast_mod l 8,hl]; rfl
  rw [hq',hl'] at hc
  interval_cases n <;> revert hc <;> decide

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def useful (p q : ℕ) := q.Prime ∧ q%8=7 ∧ IsSquare (-3:ZMod q) ∧ ¬IsSquare (q:ZMod p)

lemma cofactor (hq : 0<q) (s : Sample q x y) :
    ∃ n : ℕ, 0<n ∧ n<7*q ∧ form x y=(q:ℤ)*n := by
  obtain ⟨d,hd⟩ := s.divides
  have h₁ : 0<(q:ℤ) := by positivity
  have h₂ := s.pos
  have h₃ := s.lim
  rw [hd] at h₂ h₃
  have h₄ := pos_of_mul_pos_right h₂ h₁.le
  have h₅ : d<7*(q:ℤ) := by apply lt_of_mul_lt_mul_left _ h₁.le; linarith
  exact ⟨d.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg h₄.le];exact hd⟩

variable [Fact p.Prime]

lemma lower (hp : p%8=7) (hu : useful p q) (h : 7*q<p) (s : Sample q x y)
    (hs : IsSquare (form x y:ZMod p)) :
    (∃ l, Sieve.Eligible p l ∧ l<7*q) ∨ ∃ l, useful p l ∧ l<q := by
  obtain ⟨hq,h₇,h₃,hn⟩ := hu
  obtain ⟨n,h₀,hl,he⟩ := cofactor hq.pos s
  have ha : ¬IsSquare (n:ZMod p) := by
    intro h'
    rw [he] at hs
    push_cast at hs
    have h₁ : (n:ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt h₀ (hl.trans h)
    exact hn (by simpa [mul_div_cancel_right₀ _ h₁] using hs.div h')
  obtain ⟨l,ht,hd,hn'⟩ := Sieve.factor ha
  have h₂ : l≠2 := by
    rintro rfl
    exact hn' (by simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp))
  have hd' : (l:ℤ) ∣ form x y := by
    rw [he]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  obtain ⟨ht',h₃'⟩ := divisor hq h₇ s ht h₂ hd'
  rcases ht' with h₁|h₁
  · have : Fact l.Prime := ⟨ht⟩
    exact .inl ⟨l,⟨ht, ZMod.exists_sq_eq_neg_one_iff.mpr (by omega),hn'⟩,
      (Nat.le_of_dvd h₀ hd).trans_lt hl⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  exact .inr ⟨l,⟨ht,h₁,h₃',hn'⟩,tiny h₇ s h₁ he⟩

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]

lemma root_form (ha : (a:ZMod p)≠0) (h : IsSquare ((b:ZMod p)^2-a*c)) :
    ∃ r : ZMod p, (a:ZMod p)*r^2+2*b*r+c=0 := by
  obtain ⟨s,hs⟩ := h
  refine ⟨(s-b)/a,?_⟩
  field_simp
  linear_combination -hs

lemma small_form (ha : 0<a) (ha' : a<p) (hD : 0<d) (hd : a*c=d+b^2)
    (hs : IsSquare (-(d:ZMod p))) :
    ∃ u v m : ℤ, 0< m ∧ 3*m^2≤4*d ∧
       (p:ℤ)*m=a*u^2+2*b*u*v+c*v^2 := by
  have hp := (Fact.out : p.Prime).pos
  have h₁ : (a:ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => (not_le.mpr ha') (Int.le_of_dvd ha h)
  have h₂ : (b:ZMod p)^2-a*c= -(d:ZMod p) := by
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) hd
    push_cast at ht
    linear_combination -ht
  obtain ⟨r,hr⟩ := root_form (b:=b) (c:=c) h₁ (h₂.symm ▸ hs)
  have hc : (p:ℤ) ∣ a*(r.val:ℤ)^2+2*b*r.val+c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using hr
  obtain ⟨k,hk⟩ := hc
  have hh : (a*p)*k=d+(a*r.val+b)^2 := by linear_combination hd-a*hk
  obtain ⟨u,v,m,hm,hm',he⟩ := shortForm hD _ _ _ (by positivity : 0<a*p) hh
  refine ⟨p*u+r.val*v,v,m,hm,hm',?_⟩
  rw [he]
  linear_combination -v^2*hk

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]

lemma build (hp : p%8=7) (h : 7*q<p) (s : Sample q x y)
    (hs : ¬IsSquare (form x y:ZMod p)) :
    ∃ m : ℕ, 0< m ∧ m<5*q ∧ Good (p*m) := by
  have h₀ : ¬IsSquare (-1:ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff];omega
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr hp)
  have hd : IsSquare (-((2*form x y:ℤ):ZMod p)) := by
    push_cast
    rw [← mul_neg]
    exact h₂.mul ((Fractions.sqSign h₀ _).resolve_left hs)
  have ht : len x y ^ 2 ≤ 2*form x y := by unfold len form;nlinarith [sq_nonneg (x^2-2*y^2)]
  have hq : 7*(q:ℤ)<p := by exact_mod_cast h
  have hl : 0<len x y := by nlinarith [len_ge x y,f_le x y,s.pos]
  have hu : len x y<p := by nlinarith [s.lim,Int.natCast_nonneg q]
  have ha : len x y*(2*len x y)=2*form x y+(-2*x*y)^2 := by rw [f_eq];ring
  obtain ⟨v,u,m,hm,hb,he⟩ := small_form hl hu (by linarith [s.pos]) ha hd
  have hm' : m<5*(q:ℤ) := by nlinarith [s.lim,Int.natCast_nonneg q]
  refine ⟨m.toNat,by omega,by omega,?_⟩
  apply ofInt (x*u-y*v) (x*u-y*v) (x*v) (2*y*u) (x*u+y*v)
  · exact mul_self_nonneg _
  · rw [Nat.cast_mul,Int.toNat_of_nonneg hm.le,he,len];ring
  ring

lemma by_split (hp : p%8=7) (h : 7*q<p) (he : Sieve.Eligible p l) (hl : l<7*q) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) := by
  have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
  obtain ⟨a,b,ha,hb⟩ := Sieve.leastEdge h₂ he
  obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) ha (by omega)
  exact ⟨m,hm,by omega,ofZeroCross hz⟩

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.QuarticEdge

variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

variable [Fact p.Prime]

theorem from_useful (hp : p%8=7) (hu : useful p q) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : 7*q<p
    · obtain ⟨x,y,s⟩ := produce hu.1 hu.2.1 hu.2.2.1
      by_cases hs : IsSquare (form x y:ZMod p)
      · rcases lower hp hu h s hs with ⟨l,he,hl⟩|⟨l,he,hl⟩
        · exact by_split hp h he hl
        obtain ⟨m,hm,hm',hg⟩ := ih l hl he
        exact ⟨m,hm,by omega,hg⟩
      obtain ⟨m,hm,hm',hg⟩ := build hp h s hs
      exact ⟨m,hm,by omega,hg⟩
    exact ⟨p,(Fact.out : p.Prime).pos,by have := hu.1.two_le;omega,
      ofTwoSquares (u:=p) (v:=0) (by ring)⟩

lemma neg_three (hq : q.Prime) (hr : q%24=7) : IsSquare (-3:ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p:=q) (q:=3) (by omega) (by decide) (by omega)
  have hs : IsSquare (q:ZMod 3) := by
    rw [← ZMod.natCast_mod q 3,show q%3=1 by omega]
    exact ⟨1,by simp⟩
  have hn : ¬IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff];omega
  have ht := (Fractions.sqSign hn (↑(3:ℕ))).resolve_left (mt he.mp (not_not.mpr hs))
  simpa using ht

theorem extra (hp : p%8=7) (hq : q.Prime) (hr : q%24=7) (hn : ¬IsSquare (q:ZMod p)) :
    ∃ m : ℕ, 0< m ∧ m<14*q ∧ Good (p*m) :=
  from_useful hp ⟨hq,by omega,neg_three hq hr,hn⟩

end FourSquareRefinement.QuarticEdge

namespace FourSquareRefinement.Collision

open Point

variable {u v w : Point} {p m k d b j c : ℤ}

lemma norm_nonneg (v : Point) : 0≤v.N := by unfold N; positivity

lemma dot_square (v w : Point) : v.dot w ^ 2 ≤ v.N*w.N := by
  have e := norm_nonneg (v.comb w (w.N) (-(v.dot w)))
  rw [norm_comb] at e
  by_cases hw : w.N=0
  · unfold N at hw
    have hx : w.x=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.w]
    have hy : w.y=0 := by nlinarith [sq_nonneg w.x,sq_nonneg w.z,sq_nonneg w.w]
    have hz : w.z=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.x,sq_nonneg w.w]
    have hu : w.w=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.x]
    simp [N,dot,hx,hy,hz,hu]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
  linarith only [e]

lemma cone_expand (v w : Point) (c p : ℤ) :
    (v.comb w c p).Q=c^2*v.Q+c*p*v.polar w+p^2*w.Q := by
  simp only [Q,comb,polar]; ring

lemma square_le (v : Point) :
    -v.N ≤ v.Q+v.t^2 ∧ v.Q+v.t^2≤v.N := by
  simp only [N,Q]
  constructor <;> nlinarith [sq_nonneg (v.x+v.y),sq_nonneg (v.x-v.y),
    sq_nonneg (v.z+v.w),sq_nonneg (v.z-v.w)]

end FourSquareRefinement.Collision

namespace FourSquareRefinement.Collision

open Point

variable {u v w : Point} {p m k d b j c : ℤ}

def dual (v : Point) : Point := ⟨v.y,v.x,2*v.w,2*v.z,0⟩

lemma polar_square (hv : v.t^2≤v.N) (hu : u.t^2≤u.N) :
    (v.polar u)^2≤16*v.N*u.N := by
  have hn : (dual v).N≤4*v.N := by
    unfold dual N; dsimp; nlinarith
  have e : v.polar u=(dual v).dot u-2*v.t*u.t := by
    unfold dual dot polar; dsimp; ring
  have h₁ := (dot_square (dual v) u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg u))
  have h₂ := mul_le_mul hv hu (sq_nonneg _) (norm_nonneg _)
  rw [e]
  nlinarith only [h₁,h₂,sq_nonneg ((dual v).dot u+2*v.t*u.t)]

lemma error_square (hu : u.t^2≤u.N) : u.Q^2≤4*u.N^2 := by
  obtain ⟨h₁,h₂⟩ := square_le u
  have a : -2*u.N ≤ u.Q := by linarith
  have b : u.Q ≤ 2*u.N := by nlinarith [norm_nonneg u]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma vanishing (hn : v.N=0) (hq : v.Q=0) : v=⟨0,0,0,0,0⟩ := by
  cases v with
  | mk x y z w t =>
    simp only [N,Q] at hn hq
    have a : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
    have b : y=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w]
    have c : z=0 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg w]
    have d : w=0 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    simp [a,b,c,d] at hq
    simp [a,b,c,d,hq]

end FourSquareRefinement.Collision

namespace FourSquareRefinement.Clifford

open Spin Point

variable {v u : Point} {f g : Spin}

def J (v : Point) (f : Spin) : Spin :=
  ⟨v.t*f.a-v.y*f.c-v.z*f.d,v.t*f.b-2*v.w*f.c+v.x*f.d,
   v.x*f.a+v.z*f.b-v.t*f.c,2*v.w*f.a-v.y*f.b-v.t*f.d⟩

def scale (c : ℤ) (f : Spin) : Spin := ⟨c*f.a,c*f.b,c*f.c,c*f.d⟩

def zero : Spin := ⟨0,0,0,0⟩

lemma square (v : Point) (f : Spin) :
    J v (J v f)=scale (-v.Q) f := by
  simp only [J,scale,Q,Spin.mk.injEq]
  and_intros <;> ring

lemma anti (v u : Point) (f : Spin) :
    (J v (J u f)).addMul (J u (J v f)) 1 1=scale (-v.polar u) f := by
  simp only [J,addMul,scale,polar,Spin.mk.injEq]
  and_intros <;> ring

lemma j_zero (v : Point) : J v zero=zero := by simp [J,zero]

lemma j_square (hv : v.Q=0) (f : Spin) : J v (J v f)=zero := by
  simp [square,hv,scale,zero]

lemma image (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (f : Spin) :
    J v (J v (J u f))=zero ∧ J u (J v (J u f))=zero := by
  refine ⟨j_square hv _,?_⟩
  have hh := anti v u (J u f)
  rw [j_square hu,j_zero,h] at hh
  generalize J u (J v (J u f))=x at hh ⊢
  cases x
  simpa [addMul,scale,zero] using hh

end FourSquareRefinement.Clifford

namespace FourSquareRefinement.Clifford

open Spin Point

variable {v u : Point} {f g : Spin}

lemma lagrange (v u : Point) :
    v.delta u=(v.x*u.y-v.y*u.x)^2+(v.x*u.z-v.z*u.x)^2+(v.x*u.w-v.w*u.x)^2+
      (v.y*u.z-v.z*u.y)^2+(v.y*u.w-v.w*u.y)^2+(v.z*u.w-v.w*u.z)^2 := by
  unfold delta N Point.dot
  ring

lemma nontrivial (hd : 0<v.delta u) : ∃ f : Spin, J v (J u f)≠zero := by
  by_contra! e
  have a := e ⟨1,0,0,0⟩
  have b := e ⟨0,1,0,0⟩
  have c := e ⟨0,0,1,0⟩
  have d := e ⟨0,0,0,1⟩
  simp [J,zero] at a b c d
  have xy : v.x*u.y-v.y*u.x=0 := by linarith only [a.1,c.2.2.1]
  have xz : v.x*u.z-v.z*u.x=0 := by linarith only [d.2.2.1]
  have xw : v.x*u.w-v.w*u.x=0 := by linarith only [a.2.1]
  have yz : v.y*u.z-v.z*u.y=0 := by linarith only [b.1]
  have yw : v.y*u.w-v.w*u.y=0 := by linarith only [c.2.2.2]
  have zw : v.z*u.w-v.w*u.z=0 := by linarith only [b.2.1,c.2.2.1]
  rw [lagrange,xy,xz,xw,yz,yw,zw] at hd
  norm_num at hd

end FourSquareRefinement.Clifford

namespace FourSquareRefinement.Clifford

open Spin Point

variable {v u : Point} {f g : Spin}

def pair (f g : Spin) := f.a*g.a+f.b*g.b+f.c*g.c+f.d*g.d

lemma primitive (hn : f≠zero) : ∃ (m : ℤ) (s t : Spin), m≠0 ∧ f=scale m s ∧ pair t s=1 := by
  obtain ⟨k,a,b,c,x,y,z,ha,hb,hc,h⟩ := splitTriple f.a f.b f.c
  obtain ⟨m,u,d,v,w,hu,hd,he⟩ := splitPair k f.d
  have hf : f=scale m ⟨u*a,u*b,u*c,d⟩ := by
    cases f
    simp only [scale,Spin.mk.injEq]
    exact ⟨by rw [← mul_assoc,← hu];exact ha,by rw [← mul_assoc,← hu];exact hb,
      by rw [← mul_assoc,← hu];exact hc,hd⟩
  refine ⟨m,_,⟨v*x,v*y,v*z,w⟩,?_,hf,?_⟩
  · intro e; apply hn; rw [hf]; simp [e,scale,zero]
  simp only [pair]
  linear_combination v*u*h+he

lemma unscale {m : ℤ} (hm : m≠0) (h : J v (scale m f)=zero) : J v f=zero := by
  have he : J v (scale m f)=scale m (J v f) := by
    simp only [scale,J,Spin.mk.injEq]
    and_intros <;> ring
  rw [he] at h
  generalize J v f=x at h ⊢
  cases x
  simpa [scale,zero,hm] using h

lemma kernel (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (hd : 0<v.delta u) :
    ∃ f g, pair g f=1 ∧ J v f=zero ∧ J u f=zero := by
  obtain ⟨a,ha⟩ := nontrivial hd
  obtain ⟨m,f,g,hm,he,hg⟩ := primitive ha
  have hh := image hv hu h a
  rw [he] at hh
  exact ⟨f,g,hg,unscale hm hh.1,unscale hm hh.2⟩

end FourSquareRefinement.Clifford

namespace FourSquareRefinement.Clifford

open Spin Point

variable {v u : Point} {f g : Spin}

def contract (v : Point) (g : Spin) : Spin :=
  ⟨g.b*v.t+g.c*v.z-g.d*v.y,-g.a*v.t-g.c*v.x-2*g.d*v.w,
    -g.a*v.z+g.b*v.x-g.d*v.t,g.a*v.y+2*g.b*v.w+g.c*v.t⟩

lemma produce (h : pair g f=1) (hv : J v f=zero) :
    f.Produces (contract v g) v := by
  simp only [J,zero,Spin.mk.injEq] at hv
  obtain ⟨a,b,c,d⟩ := hv
  unfold pair at h
  simp only [Produces,contract,omegaPair,Spin.X,Spin.Y,Spin.Z,Spin.W,Spin.T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination -g.c*c-g.d*d-g.a*a-g.b*b
  · linear_combination v.x*h-g.a*c-g.d*b
  · linear_combination v.y*h+g.b*d+g.c*a
  · linear_combination v.z*h-g.b*c+g.d*a
  · linear_combination 2*v.w*h-g.a*d+g.c*b
  linear_combination v.t*h-g.a*a-g.b*b

theorem common (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (hd : 0<v.delta u) :
    ∃ f g i j : Spin, pair g f=1 ∧ f.Produces i v ∧ f.Produces j u := by
  obtain ⟨f,g,hg,h₁,h₂⟩ := kernel hv hu h hd
  exact ⟨f,g,_,_,hg,produce hg h₁,produce hg h₂⟩

end FourSquareRefinement.Clifford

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

noncomputable def win (V : Finset F) (x : F) := ∑ a∈V, χ (x+a)

end FourSquareRefinement.Moment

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

lemma prime_sum (hM : 0<M) (hm : M≤N) :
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

namespace FourSquareRefinement.High

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable [CharP F p]

lemma chi_prod {ι : Type*} (A : Finset ι) (g : ι → F) :
    χ (∏ j∈A, g j)= ∏ j∈A, χ (g j) := by
  unfold χ
  rw [map_prod,Int.cast_prod]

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

end FourSquareRefinement.High

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

noncomputable def twistLog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => log n*f n,by simp⟩

noncomputable def kernel (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Λ n*f n,by simp⟩

lemma deriv (f g : ArithmeticFunction ℝ) :
    twistLog (f*g)=twistLog f*g+f*twistLog g := by
  ext n
  rw [ArithmeticFunction.add_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  change log n*((f*g) n)=_
  rw [ArithmeticFunction.mul_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨d,i⟩ h
  simp only [twistLog,ArithmeticFunction.coe_mk]
  obtain ⟨rfl,hp⟩ := Nat.mem_divisorsAntidiagonal.mp h
  have hh := mul_ne_zero_iff.mp hp
  rw [Nat.cast_mul,log_mul (by exact_mod_cast hh.1) (by exact_mod_cast hh.2)]
  ring

lemma log_eq (hf : ∀ a b : ℕ, f (a*b)=f a*f b) : twistLog f=kernel f*f := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  simp only [twistLog,ArithmeticFunction.coe_mk,kernel]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (Λ a*f a)*f b),
    ← ArithmeticFunction.vonMangoldt_sum,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_assoc,← hf,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

noncomputable def base : ArithmeticFunction ℝ :=
  ⟨chi,by simp [chi]⟩

lemma base_one : base 1=1 := by simp [base,chi]

lemma base_unit : IsUnit base :=
  ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [base_one];exact isUnit_one)

lemma quotient (f : ArithmeticFunction ℝ) : ∃ h, f=h*base := by
  obtain ⟨u,hu⟩ := base_unit
  exact ⟨f*↑u⁻¹,by rw [← hu,mul_assoc,Units.inv_mul,mul_one]⟩

lemma quotient_log (hf : ∀ a b : ℕ, f (a*b)=f a*f b) (he : f=h*base) :
    twistLog h=h*(kernel f-kernel base) := by
  have hh := log_eq hf
  rw [he,deriv,log_eq (f:=base) chi_mul,← he] at hh
  apply base_unit.mul_left_cancel
  rw [he] at hh ⊢
  linear_combination hh

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

lemma conv (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f*g) n= ∑ d ∈ n.divisors, f d * g (n/d) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => f i*g j)]

structure Model (X : ℕ) (f h r : ArithmeticFunction ℝ) : Prop where
  eqn : f=h*base
  init : h 1=1
  recu : twistLog h=h*r
  lim : ∀ d≤X, 0≤r d ∧ r d≤2*Λ d

lemma model_of (hi : f 1=1) (hf : ∀ a b : ℕ, f (a*b)=f a*f b)
    (hr : ∀ d≤X, 0≤Λ d*(f d-chi d) ∧ Λ d*(f d-chi d)≤2*Λ d) :
    ∃ h, Model X f h (kernel f-kernel base) := by
  obtain ⟨h,he⟩ := quotient f
  refine ⟨h,he,?_,quotient_log hf he,?_⟩
  · rwa [he,ArithmeticFunction.mul_apply_one,base_one,mul_one] at hi
  intro d hd
  change 0≤Λ d*f d-Λ d*chi d ∧ Λ d*f d-Λ d*chi d≤2*Λ d
  simpa only [mul_sub] using hr d hd

lemma Model.pos (hm : Model X f h r) (hn : n≤X) : 0≤h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n 1 with ht|rfl|ht
    · simp [show n=0 by omega]
    · rw [hm.init];norm_num
    apply nonneg_of_mul_nonneg_right _ (log_pos (show (1:ℝ)<n by exact_mod_cast ht))
    change 0≤twistLog h n
    rw [hm.recu,mul_comm,conv]
    apply sum_nonneg
    intro d hd
    obtain ⟨h₁,h₂⟩ := Nat.mem_divisors.mp hd
    have hp := Nat.pos_of_dvd_of_pos h₁ (by omega)
    have hb := Nat.le_of_dvd (by omega) h₁
    have hu := hm.lim d (by omega)
    rcases eq_or_lt_of_le (show 1≤d by omega) with hd|hd
    · subst d
      have h₃ : r 1=0 := le_antisymm (by simpa using hu.2) hu.1
      simp [h₃]
    have hs := Nat.div_lt_self (by omega : 0<n) hd
    exact mul_nonneg hu.1 (ih _ hs (by omega))

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

lemma raw_sum (a b : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, a d*total b (N/d) =
    total (fun n => ∑ d ∈ n.divisors, a d*b (n/d)) N := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    have hd (d : ℕ) : a d*total b ((N+1)/d)=a d*total b (N/d)+
        (if d ∣ N+1 then a d*b ((N+1)/d) else 0) := by
      by_cases h : d ∣ N+1
      · rw [Nat.succ_div,if_pos h,if_pos h,total_step,mul_add]
      rw [Nat.succ_div,if_neg h,if_neg h,add_zero,add_zero]
    simp_rw [hd]
    rw [sum_add_distrib,sum_Icc_succ_top (by omega : 1≤N+1) (fun d => a d*total b (N/d)),
      Nat.div_eq_of_lt (Nat.lt_succ_self N),total_zero,mul_zero,add_zero,ih]
    have he : (Icc 1 (N+1)).filter (fun i => i ∣ N+1) = (N+1).divisors := by
      ext i
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      have hh (h : i ∣ N+1) := Nat.le_of_dvd (Nat.succ_pos N) h
      have hi (h : i ∣ N+1) := Nat.pos_of_dvd_of_pos h (Nat.succ_pos N)
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      exact fun h => ⟨⟨hi h.1,hh h.1⟩,h.1⟩
    rw [← sum_filter,he,total_step]

lemma total_conv (f g : ArithmeticFunction ℝ) (N : ℕ) :
    total (⇑(f*g)) N=∑ i ∈ Icc 1 N, f i*total g (N/i) := by
  rw [raw_sum]
  exact sum_congr rfl (fun n _ => conv f g n)

noncomputable def H (f : ArithmeticFunction ℝ) (N : ℕ) :=
  total (fun n => f n/n) N

lemma H_conv (f g : ArithmeticFunction ℝ) (N : ℕ) :
    H (f*g) N=∑ i ∈ Icc 1 N, f i/i*H g (N/i) := by
  unfold H
  rw [raw_sum]
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [conv,Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

variable (hm : Model X f h r)

include hm

lemma Model.small (hn : n≤X) : 0≤h n/n :=
  div_nonneg (hm.pos hn) (by positivity)

lemma Model.mono (hMN : M≤N) (hN : N≤X) : H h M≤H h N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMN)
    (fun _ h _ => hm.small ((mem_Icc.mp h).2.trans hN))

lemma Model.one (hp : 1≤N) (hN : N≤X) : 1≤H h N := by
  have hh : H h 1=1 := by simp [H,total,hm.init]
  exact hh.ge.trans (hm.mono hp hN)

lemma Model.r_mono (hMN : M≤N) (hN : N≤X) : H r M≤H r N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMN)
    (fun _ h _ => div_nonneg (hm.lim _ ((mem_Icc.mp h).2.trans hN)).1 (by positivity))

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

variable (hm : Model X f h r)

include hm

lemma Model.tail (ha : A≤X) :
    H (twistLog h) X-H (twistLog h) A≤log X*(H h X-H h A) := by
  have hs : Icc 1 A ⊆ Icc 1 X := Icc_subset_Icc le_rfl ha
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp (mem_sdiff.mp hi).1
  change log i*h i/i≤_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (log_le_log (show 0<(i:ℝ) by positivity)
    (by exact_mod_cast hu)) (hm.small hu)

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

variable {p q : ℕ} [Fact p.Prime]

noncomputable def phase4 (b : Bool) (n : ℕ) := if b then chi n else (1:ℝ)

noncomputable def probe (p : ℕ) [Fact p.Prime] (b : Bool) : ArithmeticFunction ℝ :=
  ⟨fun n => phase4 b n*Moment.χ (n:ZMod p),by simp [Moment.chi_zero]⟩

lemma probe_one (b : Bool) : probe p b 1=1 := by
  cases b <;> simp [probe,phase4,chi,Moment.χ]

lemma probe_mul (b : Bool) (i j : ℕ) : probe p b (i*j)=probe p b i*probe p b j := by
  cases b <;> simp [probe,phase4,chi_mul,Nat.cast_mul,Moment.chi_mul]; ring

def excludes (p X : ℕ) := ∀ q≤X, ¬Sieve.Eligible p q

lemma at_prime (hx : X<p) (h : excludes p X) (hq : q.Prime) (hl : q≤X) :
    probe p false q=1 ∨ (probe p false q= -1 ∧ chi q= -1) := by
  have hn : (q:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (hl.trans_lt hx)
  have he : probe p false q=Moment.χ (q:ZMod p) := by simp [probe,phase4]
  rw [he]
  rcases Moment.cases' (q:ZMod p) with hh|hh|hh
  · exact (hn (Moment.chi_eq_zero.mp hh)).elim
  · exact .inl hh
  have ht : ¬IsSquare (q:ZMod p) := by
    intro hs
    have : quadraticChar (ZMod p) (q:ZMod p)=1 :=
      (quadraticChar_one_iff_isSquare hn).mpr hs
    norm_num [Moment.χ,this] at hh
  have hc : ¬IsSquare (-1:ZMod q) := fun hs => h q hl ⟨hq,hs,ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm : q%4=3 := by have := mt ZMod.exists_sq_eq_neg_one_iff.mpr hc;omega
  refine .inr ⟨hh,?_⟩
  simp [chi,ZMod.χ₄_nat_three_mod_four hm]

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.Transfer

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

variable {p q : ℕ} [Fact p.Prime]

lemma at_power (hx : X<p) (h : excludes p X) (hq : IsPrimePow n) (hl : n≤X) :
    probe p false n=1 ∨ (probe p false n= -1 ∧ chi n= -1) := by
  obtain ⟨q,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hq
  have hh := at_prime hx h hprime ((Nat.le_self_pow hk.ne' q).trans hl)
  clear hl hk hq
  rcases hh with he|⟨he,ht⟩
  · left
    induction k with
    | zero => simp [probe_one]
    | succ k ih => rw [pow_succ,probe_mul,ih,he,one_mul]
  suffices h : probe p false (q^k)=1 ∧ chi (q^k)=1 ∨ probe p false (q^k)= -1 ∧ chi (q^k)= -1 by exact h.imp_left And.left
  induction k with
  | zero => simp [probe_one,chi]
  | succ k ih =>
    rw [pow_succ,probe_mul,chi_mul]
    rcases ih with ⟨hi,hu⟩|⟨hi,hu⟩ <;> simp [hi,hu,he,ht]

noncomputable def diff (p : ℕ) [Fact p.Prime] (b : Bool) := kernel (probe p b)-kernel base

lemma diff_val (b : Bool) (n : ℕ) : diff p b n=Λ n*(probe p b n-chi n) := by
  change Λ n*probe p b n-Λ n*chi n=_
  ring

lemma pair (hx : X<p) (h : excludes p X) (hl : n≤X) :
    (∀ b, 0≤diff p b n ∧ diff p b n≤2*Λ n) ∧
    diff p false n+diff p true n=Λ n*(1-chi n) := by
  simp only [diff_val]
  by_cases he : Λ n=0
  · simp [he]
  have hu := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  have ht : probe p true n=chi n*probe p false n := by simp [probe,phase4]
  have hv := abs_le.mp (chi_abs n)
  rcases at_power hx h (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp he) hl with e|⟨e,hc⟩
  · constructor
    · intro b
      cases b <;> constructor <;> simp only [ht,e,mul_one] <;> nlinarith
    rw [ht,e];ring
  constructor
  · intro b
    cases b <;> simp [ht,e,hc]; linarith
  rw [ht,e,hc];ring

end FourSquareRefinement.Transfer

namespace FourSquareRefinement.RationalSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

variable [CharP F p]

lemma power {x : F} (hc : Fintype.card F=p) (hp : 20≤p) (ho : p%2=1)
    (hx : χ x=1) : x≠0 ∧ x^((p-1)/2)=1 := by
  have h₂ : ringChar F≠2 := by rw [ringChar.eq F p];omega
  have h : quadraticChar F x=1 := by unfold χ at hx;exact_mod_cast hx
  have he := quadraticChar_eq_pow_of_char_ne_two' h₂ x
  rw [hc,h,Int.cast_one,show p/2=(p-1)/2 by omega] at he
  exact ⟨fun hz => by rw [hz,chi_zero] at hx;norm_num at hx, he.symm⟩

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

lemma crude {n : ℕ} (hc : Fintype.card F=p) (a : Fin n → F) :
    (∑ x : F, ∏ j, χ (x+a j))≤(p:ℝ) := by
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simp [hc]
  intro x _
  rw [← High.chi_prod]
  exact (le_abs_self _).trans (Moment.abs_le _)

open High

variable [CharP F p]

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

lemma shift (a : ℕ → ℝ) (N D : ℕ) :
    total (fun i => a (i+D)) N=total a (N+D)-total a D := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    rw [total_step,ih,Nat.succ_add,total_step a]
    ring

lemma bounded {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N : ℕ) :
    |total a N|≤(N:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=Icc 1 N) (fun i _ => ha i)

lemma diff_shift {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N D : ℕ) :
    |total a N-total (fun i => a (i+D)) N|≤2*D := by
  rw [shift,add_comm N D,show total a N-(total a (D+N)-total a D)=
    total a D-(total a (D+N)-total a N) by ring,← shift]
  exact (abs_sub _ _).trans ((add_le_add (bounded ha _) (bounded (fun i => ha (i+N)) D)).trans_eq
    (by ring))

variable [Fact p.Prime]

lemma phase_abs (b : Bool) (i : ℕ) : |phase4 b i|≤1 := by
  cases b <;> simp [phase4,chi_abs]

lemma phase_plus (b : Bool) (i q j : ℕ) :
    phase4 b (i+4*q*j)=phase4 b i := by
  unfold phase4 chi
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,show ((4:ℕ):ZMod 4)=0 from ZMod.natCast_self _]
  simp

lemma bounded_probe (b : Bool) (i : ℕ) : |probe p b i|≤1 := by
  rw [probe,ArithmeticFunction.coe_mk,abs_mul]
  exact mul_le_one₀ (phase_abs _ _) (abs_nonneg _) (Moment.abs_le _)

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

def pairs (P : Finset ℕ) (N : ℕ) := Icc 1 N ×ˢ P

def good (P : Finset ℕ) (N : ℕ) := (pairs P N).filter (fun z => ¬z.2 ∣ z.1)

lemma pair_count (P : Finset ℕ) (N : ℕ) : (pairs P N).card=N*P.card := by
  simp [pairs]

lemma move {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N : ℕ)
    (hU : ∀ q∈P, q≤U) (V : ℕ) :
    (P.card:ℝ)*V*|total a N|≤
    |∑ z ∈ pairs P N, total (fun j => a (z.1+4*z.2*j)) V|+
    (P.card:ℝ)*V*(8*(U:ℝ)*V) := by
  let T := P ×ˢ Icc 1 V
  let b := fun z : ℕ × ℕ => total (fun i => a (i+4*z.1*z.2)) N
  have ht : T.card=P.card*V := by simp [T]
  have he : ∑ z ∈ pairs P N, total (fun j => a (z.1+4*z.2*j)) V=∑ z∈T,b z := by
    unfold pairs T b total
    rw [sum_product,sum_product,sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  have hh : |∑ z∈T,(total a N-b z)| ≤ (P.card:ℝ)*V*(8*(U:ℝ)*V) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ (8*(U:ℝ)*V) ?_)
    · rw [nsmul_eq_mul,ht,Nat.cast_mul]
    rintro ⟨q,j⟩ hz
    obtain ⟨hq,hj⟩ := mem_product.mp hz
    apply (diff_shift ha N (4*q*j)).trans
    push_cast
    have h := hU q hq
    have h' := (mem_Icc.mp hj).2
    rw [show (2:ℝ)*(4*q*j)=8*q*j by ring]
    gcongr
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,ht,Nat.cast_mul] at hh
  rw [he,← abs_of_nonneg (by positivity : 0≤(P.card:ℝ)*V),← abs_mul]
  rw [abs_of_nonneg (by positivity : 0≤(P.card:ℝ)*V)]
  linarith only [hh,abs_sub_abs_le_abs_sub ((P.card:ℝ)*V*total a N) (∑ z∈T,b z)]

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

structure Supply (P : Finset ℕ) (M U : ℕ) : Prop where
  prime : ∀ q∈P, Nat.Prime q
  lower : ∀ q∈P, M<q
  upper : ∀ q∈P, q≤U

lemma loss (h : Supply P M U) (hs : N≤M^2) :
    (pairs P N \ good P N).card≤N := by
  let T := pairs P N \ good P N
  have he (z : ℕ × ℕ) (hz : z∈T) : z.1∈Icc 1 N ∧ z.2∈P ∧ z.2 ∣ z.1 := by
    obtain ⟨hh,ht⟩ := mem_sdiff.mp hz
    have hu := mem_product.mp hh
    exact ⟨hu.1,hu.2,of_not_not (fun he => ht (mem_filter.mpr ⟨hh,he⟩))⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1) T := by
    rintro ⟨i,q⟩ hz ⟨j,r⟩ hw (e : i=j)
    subst j
    obtain ⟨ht,hq,hu⟩ := he _ hz
    obtain ⟨_,hr,hv⟩ := he _ hw
    obtain ⟨hp,hb⟩ := mem_Icc.mp ht
    change q∈P at hq
    change r∈P at hr
    suffices q=r by simp [this]
    by_contra ho
    have hd : q*r ∣ i := ((Nat.coprime_primes (h.prime q hq) (h.prime r hr)).mpr ho).mul_dvd_of_dvd_of_dvd hu hv
    have hl : M^2<q*r := by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt (h.lower _ hq) (h.lower _ hr)
    exact hl.not_ge ((Nat.le_of_dvd hp hd).trans (hb.trans hs))
  simpa using card_le_card_of_injOn Prod.fst (s:=T) (t:=Icc 1 N) (fun z hz => (he z hz).1) hi

lemma trim (h : Supply P M U) (hs : N≤M^2)
    {a : ℕ × ℕ → ℝ} (ha : ∀ z, |a z|≤V) :
    |∑ z∈pairs P N,a z|≤(∑ z∈good P N,|a z|)+(N:ℝ)*V := by
  have hh : good P N⊆pairs P N := filter_subset _ _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_sdiff hh,add_comm]
  apply add_le_add le_rfl
  apply (sum_le_card_nsmul _ _ (V:ℝ) (fun z _ => ha z)).trans
  rw [nsmul_eq_mul]
  have := loss h hs
  gcongr

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

variable [Fact p.Prime]

noncomputable def ratio (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) : ZMod p :=
  (z.1:ZMod p)/(4*z.2)

lemma cast_inj (hi : i<p) (hj : j<p) (h : (i:ZMod p)=j) : i=j := by
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using hh

lemma denom (hp : 4<p) (hq : 0<q) (hl : q<p) : (4:ZMod p)*q≠0 := by
  apply mul_ne_zero
  · intro he
    exact (by decide : (4:ℕ)≠0) (cast_inj hp (by omega) (by simpa using he))
  intro he
  exact hq.ne' (cast_inj hl (by omega) (by simpa using he))

lemma inject (hp : 4<p) (hu : U<p) (h : Supply P M U) (hs : N*U<p) :
    Set.InjOn (ratio p) (good P N) := by
  rintro ⟨i,q⟩ hi ⟨j,r⟩ hj he
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  obtain ⟨hj,hr⟩ := mem_filter.mp hj
  obtain ⟨hi,hq'⟩ := mem_product.mp hi
  obtain ⟨hj,hr'⟩ := mem_product.mp hj
  change q∈P at hq'
  change r∈P at hr'
  have h1 := h.upper q hq'
  have h2 := h.upper r hr'
  have pq := h.prime q hq'
  have pr := h.prime r hr'
  replace he := (div_eq_div_iff (denom hp pq.pos (h1.trans_lt hu)) (denom hp pr.pos (h2.trans_lt hu))).mp he
  have h4 : (4:ZMod p)≠0 := by
    intro hz;have := denom hp pq.pos (h1.trans_lt hu);simp [hz] at this
  have he' : i*r=j*q := by
    apply cast_inj ((Nat.mul_le_mul (mem_Icc.mp hi).2 h2).trans_lt hs)
      ((Nat.mul_le_mul (mem_Icc.mp hj).2 h1).trans_lt hs)
    push_cast
    apply mul_left_cancel₀ h4
    linear_combination he
  have hd : q ∣ i*r := by rw [he'];exact dvd_mul_left _ _
  have ht : q=r := (Nat.prime_dvd_prime_iff_eq pq pr).mp ((pq.dvd_mul.mp hd).resolve_left hq)
  subst r
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right pq.pos he') rfl

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

variable [Fact p.Prime]

def shifts (p V : ℕ) : Finset (ZMod p) := (Icc 1 V).image Nat.cast

lemma shifts_inj (hv : V<p) : Set.InjOn (Nat.cast : ℕ → ZMod p) (Icc 1 V : Finset ℕ) := by
  intro i hi j hj h
  exact cast_inj ((mem_Icc.mp hi).2.trans_lt hv) ((mem_Icc.mp hj).2.trans_lt hv) h

lemma shifts_card (hv : V<p) : (shifts p V).card=V := by
  rw [shifts,card_image_of_injOn (shifts_inj hv)]
  simp

noncomputable def line (p : ℕ) [Fact p.Prime] (b : Bool) (V : ℕ) (z : ℕ × ℕ) :=
  total (fun j => probe p b (z.1+4*z.2*j)) V

lemma line_bound (b : Bool) (V : ℕ) (z : ℕ × ℕ) : |line p b V z|≤V :=
  bounded (fun _ => bounded_probe _ _) _

lemma line_win (hp : 4<p) (hv : V<p) (hq : 0<q) (hl : q<p) (b : Bool) (i : ℕ) :
    |line p b V (i,q)| ≤ |win (shifts p V) (ratio p (i,q))| := by
  have he : line p b V (i,q) =
      (phase4 b i*χ (4*(q:ZMod p))) * win (shifts p V) (ratio p (i,q)) := by
    rw [line,total,win,shifts,sum_image (shifts_inj hv),mul_sum]
    apply sum_congr rfl
    intro j hj
    have ht : ((i+4*q*j:ℕ):ZMod p)=4*q*(ratio p (i,q)+j) := by
      push_cast
      simp only [ratio,mul_add,mul_div_cancel₀ _ (denom hp hq hl)]
    change phase4 b (i+4*q*j)*χ ((i+4*q*j:ℕ):ZMod p)=_
    rw [phase_plus,ht,Moment.chi_mul,mul_assoc]
  rw [he,abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (mul_le_one₀ (phase_abs _ _) (abs_nonneg _) (Moment.abs_le _))

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.RationalSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real

lemma log_tick (h : 0<N) : 1/((N:ℝ)+1)≤log ((N:ℝ)+1)-log N := by
  have hp : 0<(N:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (show 0<(N:ℝ)/(N+1) by positivity)
  rw [log_div hp.ne' (by positivity)] at hh
  have he : (N:ℝ)/(N+1)=1-1/((N:ℝ)+1) := by field_simp;ring
  linarith

lemma abel_step {s t : ℝ} (h : 0<N) (hs : s≤4*N) :
    s/N+t/(N+1:ℝ) ≤ (s+t)/(N+1:ℝ)+4*(log (N+1:ℝ)-log N) := by
  have hp : 0<(N:ℝ) := by positivity
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_tick h) (by norm_num : (0:ℝ)≤4)))
  field_simp
  linarith

lemma abel_aux {f : ArithmeticFunction ℝ} {k : ℝ} (hk : 0≤k)
    (hm : 0<M) (hn : M≤N) (h : ∀ i, M≤ i → i≤N → k*|total f i|≤4*i) :
    k*(H f N-H f M) ≤ k*total f N/N+4+4*(log N-log M) := by
  induction N,hn using Nat.le_induction with
  | base =>
    have hh := h M le_rfl le_rfl
    have he : -4≤k*total f M/M := by
      rw [le_div_iff₀ (by positivity : 0<(M:ℝ))]
      linarith only [hh,mul_le_mul_of_nonneg_left (neg_le_abs (total f M)) hk]
    linarith
  | succ N hn ih =>
    have hh := ih (fun i hi hj => h i hi (by omega))
    have he : k*total f N≤4*N := (mul_le_mul_of_nonneg_left (le_abs_self _) hk).trans
      (h N hn (by omega))
    have ht := abel_step (t:=k*f (N+1)) (by omega) he
    rw [show H f (N+1)=H f N+f (N+1)/(N+1:ℕ) by exact total_step _ _,total_step,Nat.cast_succ,mul_add,add_div] 
    rw [add_div] at ht
    rw [mul_sub,mul_add,← mul_div_assoc]
    linarith

end FourSquareRefinement.RationalSum

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

def tab (k : Fin 7) (x : ZMod 24) : ℤ :=
  (((( ![40210710958665,159538994581785,23164127385945,27595585952025,163901749924185,19349122912665,164451363133785] : Fin 7 → ℕ) k / 4^x.val % 4 : ℕ) : ℤ)-1)

def pref (k : Fin 7) (x : ZMod 24) : ℤ :=
  (((( ![1423178940042906776730,1266257479454219871450,1433596449089578481370,1432278186013211075802,1264940503115732956890,1434872259553195313370,1264899327507238631130] : Fin 7 → ℕ) k / 8^x.val % 8 : ℕ) : ℤ)-2)

set_option maxHeartbeats 3000000 in
lemma mul_tab : ∀ (k : Fin 7) (a b : ZMod 24), tab k (a*b)=tab k a*tab k b := by decide +kernel

lemma step_tab : ∀ (k : Fin 7) (a : ZMod 24), pref k (a+1)=pref k a+tab k (a+1) := by decide +kernel

lemma size_tab : ∀ (k : Fin 7) (a : ZMod 24),
    -2≤pref k a ∧ pref k a≤4 ∧ |tab k a|≤1 := by decide +kernel

lemma init : ∀ k : Fin 7, pref k 0=0 ∧ pref k 1=1 ∧
    0≤pref k 2 ∧ 0≤pref k 3 ∧ 0≤pref k 4 := by decide +kernel

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

noncomputable def ch (k : Fin 7) (n : ℕ) : ℝ := tab k n

noncomputable def P (k : Fin 7) (n : ℕ) : ℝ := pref k n

noncomputable def W (k : Fin 7) (f : ℕ → ℝ) := total (fun n => ch k n*f n)

lemma mult (k : Fin 7) (a b : ℕ) : ch k (a*b)=ch k a*ch k b := by
  simp only [ch,Nat.cast_mul,mul_tab,Int.cast_mul]

lemma P_step (k : Fin 7) (n : ℕ) : P k (n+1)=P k n+ch k (n+1) := by
  simp only [P,ch,Nat.cast_add,Nat.cast_one,step_tab,Int.cast_add]

lemma W_step (k : Fin 7) (n : ℕ) (f : ℕ → ℝ) :
    W k f (n+1)=W k f n+ch k (n+1)*f (n+1) := total_step _ _

lemma size (k : Fin 7) (n : ℕ) : -2≤P k n ∧ P k n≤4 ∧ |ch k n|≤1 := by
  unfold P ch
  exact_mod_cast size_tab k n

lemma start (k : Fin 7) : P k 0=0 ∧ P k 1=1 ∧
    0≤P k 2 ∧ 0≤P k 3 ∧ 0≤P k 4 := by
  unfold P
  push_cast
  exact_mod_cast init k

lemma W_tail (k : Fin 7) (f : ℕ → ℝ) (hm : M≤N)
    (hp : ∀ n, M<n → 0≤f n) (hd : ∀ n, M<n → f (n+1)≤f n) :
    |W k f N-W k f M|≤8*f (M+1) := by
  suffices h : |W k f N-W k f M+P k M*f (M+1)-P k N*f (N+1)| ≤
      4*(f (M+1)-f (N+1)) by
    have hb (i : ℕ) (hi : M≤ i) : |P k i*f (i+1)|≤4*f (i+1) := by
      rw [abs_mul,abs_of_nonneg (hp (i+1) (by omega))]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr (by have := size k i;constructor <;> linarith))
        (hp _ (by omega))
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp (hb M le_rfl),abs_le.mp (hb N hm)]
  induction N,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh := hd (n+1) (by omega)
    have he := mul_le_mul_of_nonneg_right (size k (n+1)).1 (sub_nonneg.mpr hh)
    have ht := mul_le_mul_of_nonneg_right (size k (n+1)).2.1 (sub_nonneg.mpr hh)
    rw [W_step,abs_le]
    have hw := congrArg (fun v => v*f (n+1)) (P_step k n)
    constructor <;> linarith only [abs_le.mp ih,he,ht,hw,hh]

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

noncomputable def ct (k : Fin 7) (n : ℕ) := ch k n/n

noncomputable def val (k : Fin 7) (N : ℕ) := total (ct k) N

lemma link (k : Fin 7) (N : ℕ) : val k N=W k (fun i => 1/i) N := by
  simp [val,W,ct,total,div_eq_mul_inv]

lemma low4 (k : Fin 7) : 1/2+P k 4/5≤val k 4 := by
  have hh := start k
  unfold val
  rw [total_step _ 3,total_step _ 2,total_step _ 1,total_step _ 0,total_zero]
  unfold ct
  have h0 := P_step k 0
  have h1 := P_step k 1
  have h2 := P_step k 2
  have h3 := P_step k 3
  norm_num at *
  linarith

lemma low (k : Fin 7) (hn : 4≤N) : 1/10≤val k N := by
  suffices h : 1/10+(P k N+2)/(N+1:ℝ)≤val k N by
    exact le_trans (le_add_of_nonneg_right (div_nonneg (by linarith [(size k N).1]) (by positivity))) h
  induction N,hn using Nat.le_induction with
  | base => norm_num;linarith [low4 k]
  | succ n hn ih =>
    rw [val,total_step,← val,ct,Nat.cast_succ]
    have he := div_le_div_of_nonneg_left (show 0≤P k (n+1)+2 by linarith [(size k (n+1)).1])
      (by positivity : 0<(n:ℝ)+1) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    apply le_trans (add_le_add le_rfl he)
    rw [P_step,add_right_comm (P k n),add_div (P k n+2)]
    linarith only [ih]

lemma cutoff (k : Fin 7) (h : M≤N) :
    |val k N-val k M| ≤ 8/((M:ℝ)+1) := by
  rw [link,link]
  have he := W_tail k (fun i => 1/i) h (fun _ _ => by positivity)
    (fun i hi => by apply one_div_le_one_div_of_le (by exact_mod_cast (show 0< i by omega));norm_cast;omega)
  simpa [div_eq_mul_inv] using he

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

lemma weighted (k : Fin 7) (hn : 4≤N) :
    |total (fun i => log i*ct k i) N|≤9 := by
  have hv : (fun i : ℕ => log i*ct k i)=(fun i => ch k i*ld i) := by
    funext i;unfold ld ct;ring
  rw [hv]
  change |W k ld N|≤9
  have ht := W_tail k ld (by omega : 2≤N)
    (fun i hi => div_nonneg (log_nonneg (by exact_mod_cast (show 1≤ i by omega))) (by positivity))
    (fun _ => ld_decreasing)
  have hh : |W k ld 2|≤1 := by
    rw [W_step _ 1,W_step _ 0,show W k ld 0=0 by simp [W,total]]
    norm_num [ld]
    apply mul_le_one₀ (size _ _).2.2 (abs_nonneg _)
    rw [abs_le];constructor <;> linarith [log_two_lt_d9,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hi : ld (2+1)≤1 := by
    norm_num [ld];linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [hh,ht,hi,abs_sub_abs_le_abs_sub (W k ld N) (W k ld 2)]

lemma ct_mul (k : Fin 7) (i j : ℕ) : ct k (i*j)=ct k i*ct k j := by
  rw [ct,mult,Nat.cast_mul,ct,ct,mul_div_mul_comm]

noncomputable def twist (k : Fin 7) (N : ℕ) := ∑ d∈Icc 1 N, Λ d*ct k d

lemma error (k : Fin 7) (hN : 0<N) (hd : 0<d) :
    |Λ d*ct k d*(val k N-val k (N/d))|≤8*(Λ d/N) := by
  have hp : 0<(d:ℝ) := by positivity
  have hn : 0<(N:ℝ) := by positivity
  have h0 : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have ht := cutoff k (Nat.div_le_self N d)
  rw [abs_mul,abs_mul,abs_of_nonneg h0,ct,abs_div,abs_of_pos hp]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (size k d).2.2 hp.le) h0) ht (abs_nonneg _) (by positivity))
  rw [show Λ d*(1/d)*(8/(((N/d:ℕ):ℝ)+1))=8*Λ d/((((N/d:ℕ):ℝ)+1)*d) by rw [← div_div];ring,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hn (by linarith [fl_lt N hd])

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

lemma cap (k : Fin 7) (hN : 4≤N) : |twist k N|≤570 := by
  have he : |twist k N*val k N-total (fun i => log i*ct k i) N|≤48 := by
    rw [twist,← Weight.sum_div (ct k) (ct_mul k),sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh : ∑ d ∈ Icc 1 N, 8*(Λ d/N)≤48 := by
      rw [← mul_sum,← Finset.sum_div]
      have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
      linarith only [(div_le_iff₀ hn).mpr (psi_bound N)]
    apply le_trans _ hh
    apply sum_le_sum
    intro d hd
    rw [← mul_sub]
    exact error k (by omega) (mem_Icc.mp hd).1
  have ht := abs_sub_abs_le_abs_sub (twist k N*val k N) (total (fun i => log i*ct k i) N)
  have hh := low k hN
  rw [abs_mul,abs_of_nonneg (show 0≤val k N by linarith)] at ht
  nlinarith only [he,ht,weighted k hN,mul_le_mul_of_nonneg_left hh (abs_nonneg (twist k N))]

noncomputable def bonus (n : ℕ) :=
  1+ch 0 n+ch 1 n+ch 2 n-ch 3 n-ch 4 n-ch 5 n-ch 6 n

def score24 (a : ZMod 24) :=
  1+tab 0 a+tab 1 a+tab 2 a-tab 3 a-tab 4 a-tab 5 a-tab 6 a

lemma cases24 : ∀ a : ZMod 24, score24 a=0 ∨ (a.val=7 ∧ score24 a=8) ∨
    (a.val=15) ∨ (a.val%2=0 ∧ score24 a≤2) := by decide +kernel

lemma bonus_cases (d : ℕ) : bonus d=0 ∨ (d%24=7 ∧ bonus d=8) ∨
    d%24=15 ∨ (d%2=0 ∧ bonus d≤2) := by
  have h := cases24 d
  rw [ZMod.val_natCast,Nat.mod_mod_of_dvd d (by decide : 2 ∣ 24)] at h
  unfold bonus ch
  unfold score24 at h
  exact_mod_cast h

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

lemma powers (x : ZMod 24) (k : ℕ) :
    x^k=1 ∨ x^k=x ∨ x^k=x^2 ∨ x^k=x^3 ∨ x^k=x^4 := by
  induction k with
  | zero => exact .inl (pow_zero _)
  | succ k ih =>
    have h : ∀ x : ZMod 24, x^4*x=x^3 := by decide +kernel
    rw [pow_succ]
    rcases ih with e|e|e|e|e <;> rw [e]
    · simp
    · exact .inr (.inr (.inl (sq _).symm))
    · exact .inr (.inr (.inr (.inl (pow_succ _ _).symm)))
    · exact .inr (.inr (.inr (.inr (pow_succ _ _).symm)))
    exact .inr (.inr (.inr (.inl (h _))))

lemma residue (q k : ℕ) (hq : q.Prime) (h : q^k%24=7 ∨ q^k%24=15) : q%24=7 := by
  have he : ∀ x y : ZMod 24, (x^2=y ∨ x^3=y ∨ x^4=y ∨ x=y ∨ 1=y) →
    (y.val=7 ∨ y.val=15) → (x.val=7 ∨ x.val=15) := by decide +kernel
  have hu : ((q:ZMod 24)^k).val=7 ∨ ((q:ZMod 24)^k).val=15 := by
    rwa [← Nat.cast_pow,ZMod.val_natCast]
  have hh := he (q:ZMod 24) ((q:ZMod 24)^k) (by have := powers (q:ZMod 24) k; tauto) hu
  rw [ZMod.val_natCast] at hh
  rcases hh with hh|hh
  · exact hh
  have hd : 3 ∣ q := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd
  omega

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

noncomputable def count (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d*bonus d/d

lemma count_eq (N : ℕ) :
    count N=mass N+twist 0 N+twist 1 N+twist 2 N-
      twist 3 N-twist 4 N-twist 5 N-twist 6 N := by
  unfold count mass twist
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold bonus ct;ring

lemma count_bound (hn : 4≤N) : |count N-log N|≤4000 := by
  have hh := mass_estimate (by omega : 0<N)
  rw [count_eq,abs_le]
  have ht := fun k => abs_le.mp (cap k hn)
  constructor <;> linarith only [hh,ht 0,ht 1,ht 2,ht 3,ht 4,ht 5,ht 6]

lemma approx (N : ℕ) : |count N-log N|≤5000 := by
  by_cases hn : 4≤N
  · linarith [count_bound hn]
  have hh : count N=0 ∨ 0≤count N ∧ count N≤100 := by
    right
    have h₁ : ∀ d∈Icc 1 N, 0≤Λ d*bonus d/d ∧ Λ d*bonus d/d≤20 := by
      intro d hd
      have hu : ∀ i : ZMod 24, 0≤ score24 i ∧ score24 i≤8 := by decide +kernel
      have hb : 0≤bonus d ∧ bonus d≤8 := by
        unfold bonus ch
        have he := hu d
        unfold score24 at he
        exact_mod_cast he
      have hq : Λ d≤log d := ArithmeticFunction.vonMangoldt_le_log
      have hd' := mem_Icc.mp hd
      have hp : 0<(d:ℝ) := by exact_mod_cast hd'.1
      have hv := ArithmeticFunction.vonMangoldt_nonneg (n:=d)
      constructor
      · exact div_nonneg (mul_nonneg hv hb.1) hp.le
      rw [div_le_iff₀ hp]
      nlinarith [log_le_sub_one_of_pos hp]
    constructor
    · exact sum_nonneg fun i hi => (h₁ i hi).1
    apply (sum_le_card_nsmul _ _ 20 (fun i hi => (h₁ i hi).2)).trans
    rw [nsmul_eq_mul]
    have : (Icc 1 N).card≤3 := by simp;omega
    linarith [show ((Icc 1 N).card:ℝ)≤3 by exact_mod_cast this]
  have hv : 0≤log N ∧ log N≤3 := by
    rcases Nat.eq_zero_or_pos N with e|e
    · simp [e]
    exact ⟨log_nonneg (by exact_mod_cast e),by
      linarith [log_le_sub_one_of_pos (show 0<(N:ℝ) by positivity),
        show (N:ℝ)≤3 by exact_mod_cast (show N≤3 by omega)]⟩
  rw [abs_le];rcases hh with hh|hh <;> constructor <;> linarith

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Residue

open Finset Real Weight

open scoped ArithmeticFunction

variable {N M i d : ℕ} {k : Fin 7}

open Transfer

variable {X p q : ℕ} [Fact p.Prime]

def extra (p X : ℕ) := ∀ q≤X, Nat.Prime q → q%24=7 → IsSquare (q:ZMod p)

lemma pow7 (hx : X<p) (h : extra p X) (hd : d≤X)
    (hh : IsPrimePow d) (hr : d%24=7 ∨ d%24=15) :
    probe p false d=1 := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hh
  have hl : q≤X := (Nat.le_self_pow hk.ne' q).trans hd
  have hs := h q hl hq (residue _ _ hq hr)
  have hn : (q:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (hl.trans_lt hx)
  have hh' := (quadraticChar_one_iff_isSquare hn).mpr hs
  change phase4 false (q^k) * (quadraticChar (ZMod p) ((q^k:ℕ):ZMod p):ℝ)=1
  rw [Nat.cast_pow,map_pow,hh'];simp [phase4]

lemma even (hd : d%2=0) : chi d=0 := by
  obtain ⟨u,rfl⟩ := (Nat.dvd_iff_mod_eq_zero).mpr hd
  rw [chi_mul,chi_two,zero_mul]

lemma local_bound (hx : X<p) (h : extra p X) (he : excludes p X) (hd : d≤X) :
    Λ d*bonus d≤4*diff p false d := by
  have hr := (pair hx he hd).1 false
  by_cases hm : Λ d=0
  · rw [hm,zero_mul];linarith
  have hh := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm
  rcases bonus_cases d with ht|⟨ht,hv⟩|ht|⟨ht,hv⟩
  · rw [ht,mul_zero];linarith
  · have hc : chi d= -1 := by
      simp [chi,ZMod.χ₄_nat_three_mod_four (by omega : d%4=3)]
    rw [diff_val,pow7 hx h hd hh (.inl ht),hc,hv];ring_nf;exact le_rfl
  · obtain ⟨q,k,hq,hk,hv⟩ := (isPrimePow_nat_iff d).mp hh
    have hr := residue q k hq (.inr (hv.symm ▸ ht))
    have hp : ∀ x : ZMod 24, x.val=7 → ∀ y : ZMod 24, (y=1 ∨ y=x ∨ y=x^2 ∨ y=x^3 ∨ y=x^4) → y.val≠15 := by decide +kernel
    have hh : ((q:ZMod 24)^k).val=15 := by rw [← Nat.cast_pow,hv,ZMod.val_natCast,ht]
    exact (hp (q:ZMod 24) (by rwa [ZMod.val_natCast]) _ (powers _ k) hh).elim
  have hc := even ht
  have hv' := (at_power hx he hh hd).resolve_right (by simp [hc])
  rw [diff_val,hv',hc]
  nlinarith only [hv,ArithmeticFunction.vonMangoldt_nonneg (n:=d)]

end FourSquareRefinement.Residue

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

noncomputable def norm (h : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun i => |h i|,by simp⟩

structure Data (X : ℕ) (f h r : ArithmeticFunction ℝ) extends Model X f h r where
  abs_bound : ∀ i, |r i|≤2*Λ i
  lower : ∀ i≤X, Λ i*Residue.bonus i≤4*r i

theorem production {p : ℕ} [Fact p.Prime] (hx : X<p) (he : excludes p X)
    (ht : Residue.extra p X) :
    ∃ h, Data X (probe p false) h (diff p false) := by
  have hh : ∃ h, Model X (probe p false) h (diff p false) := by
    apply model_of (probe_one _) (probe_mul _)
    intro d hd;rw [← diff_val]
    exact (pair hx he hd).1 _
  obtain ⟨h,hm⟩ := hh
  refine ⟨h,hm,?_,fun _ hd => Residue.local_bound hx ht he hd⟩
  intro i
  rw [diff_val,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  exact (abs_sub _ _).trans (by linarith [RationalSum.bounded_probe (p:=p) false i,chi_abs i])

lemma log_div (hn : 1≤ i) (hi : i≤N) :
    log N-log i-1≤log (N/i:ℕ) ∧ log (N/i:ℕ)≤log N-log i := by
  have hp : 0<N/i := Nat.div_pos hi hn
  have ha : 0<(i:ℝ) := by positivity
  have hb : 0<((N/i:ℕ):ℝ) := by positivity
  have hc : 0<(N:ℝ) := by exact_mod_cast hn.trans hi
  have hu := log_le_log (mul_pos hb ha)
    (show ((N/i:ℕ):ℝ)*i≤N by exact_mod_cast Nat.div_mul_le_self N i)
  have he := log_le_log hc (show (N:ℝ)≤2*(N/i:ℕ)*i by
    nlinarith [fl_lt N hn,show (1:ℝ)≤(N/i:ℕ) by exact_mod_cast hp])
  rw [log_mul hb.ne' ha.ne'] at hu
  rw [log_mul (by positivity) ha.ne',log_mul (by norm_num) hb.ne'] at he
  constructor <;> linarith [log_two_lt_d9]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)

include z

lemma Data.up (ha : 0<A) (hb : A≤B) :
    H (norm r) B-H (norm r) A≤2*(log B-log A+7) := by
  have hs := Icc_subset_Icc (le_refl 1) hb
  apply le_trans (b:=2*(mass B-mass A))
  · unfold H total mass
    rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (z.abs_bound d) (by positivity)
  linarith only [(mass_estimate (ha.trans_le hb)).2,(mass_estimate ha).1]

lemma Data.top (N : ℕ) : H (norm r) N≤2*(log N+6) := by
  rcases Nat.eq_zero_or_pos N with hn|hn
  · simp [hn,H,total_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_estimate hn).2 (by norm_num : (0:ℝ)≤2))
  unfold H total mass
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.abs_bound d) (by positivity)

lemma Data.down (ha : A≤B) (hb : B≤X) :
    log B-log A-10000≤4*(H r B-H r A) := by
  have hs := Icc_subset_Icc (le_refl 1) ha
  apply le_trans (b:=Residue.count B-Residue.count A)
  · linarith only [abs_le.mp (Residue.approx B),abs_le.mp (Residue.approx A)]
  unfold H total Residue.count
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.lower d ((mem_Icc.mp (mem_sdiff.mp hd).1).2.trans hb)) (by positivity)

lemma Data.increase (_ha : 0<A) (hab : A≤B) (hb : B≤X)
    (hi : i∈Icc 1 A) :
    log B-log A-10001 ≤ 4*(H r (B/i)-H r (A/i)) := by
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  linarith only [(log_div hp hi).2,(log_div hp (hi.trans hab)).1,
    z.down (Nat.div_le_div_right hab) ((Nat.div_le_self B i).trans hb)]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

lemma diff_eq (h r : ArithmeticFunction ℝ) (ha : A≤B) :
    H (h*r) B-H (h*r) A =
      ∑ i∈Icc 1 B,h i/i*(H r (B/i)-H r (A/i)) := by
  rw [H_conv,H_conv]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  apply sum_subset (Icc_subset_Icc le_rfl ha)
  intro i hi h
  rw [mem_Icc] at h hi
  rw [Nat.div_eq_of_lt (by omega : A< i),H,total_zero,mul_zero]

lemma norm_nonneg (h : ArithmeticFunction ℝ) (i : ℕ) : 0≤norm h i/i :=
  div_nonneg (abs_nonneg _) (by positivity)

lemma norm_mono (h : ArithmeticFunction ℝ) (ha : A≤B) :
    H (norm h) A≤H (norm h) B :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl ha) (fun i _ _ => norm_nonneg h i)

lemma delta (r : ArithmeticFunction ℝ) (ha : A≤B) :
    |H r B-H r A|≤H (norm r) B-H (norm r) A := by
  have hs := Icc_subset_Icc (le_refl 1) ha
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs]
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)];rfl)

lemma Data.norm_eq (z : Data X f h r) (ha : A≤X) :
    H (norm h) A=H h A := by
  unfold H total
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun t : ℝ => t/i) (abs_of_nonneg (z.toModel.pos ((mem_Icc.mp hi).2.trans ha)))

lemma Data.norm_log (z : Data X f h r) (n : ℕ) :
    twistLog (norm h) n≤(norm h*norm r) n := by
  have hl : 0≤log n := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn]
    exact log_nonneg (by exact_mod_cast hn)
  have he : twistLog (norm h) n=|twistLog h n| := by
    change log n*|h n|=|log n*h n|
    rw [abs_mul,abs_of_nonneg hl]
  rw [he,z.recu,conv,conv]
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => abs_mul _ _)

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)

include z

lemma Data.raise (ha : 0<A) (hab : A≤B) (hb : B≤X) :
    (log B-log A-10001)*H h A ≤ 4*(log B*(H h B-H h A)) := by
  have hs := Icc_subset_Icc (le_refl 1) hab
  have hm : Model B f h r := ⟨z.eqn,z.init,z.recu,fun _ h => z.lim _ (h.trans hb)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm.tail hab) (by norm_num : (0:ℝ)≤4))
  rw [z.recu,diff_eq h r hab,H,total,mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs _ )
  swap
  · intro i hi _
    exact mul_nonneg (by norm_num) (mul_nonneg (z.toModel.small ((mem_Icc.mp hi).2.trans hb))
      (sub_nonneg.mpr (hm.r_mono (Nat.div_le_div_right hab) (Nat.div_le_self _ _))))
  apply sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_right (z.increase ha hab hb hi)
    (z.toModel.small ((mem_Icc.mp hi).2.trans (hab.trans hb)))).trans_eq (by ring)

lemma Data.dbl (hp : 0<A) (ha : A^2≤X) (hl : 10^6≤log A) :
    28/25*H h A≤H h (A^2) := by
  have he : A≤A^2 := Nat.le_self_pow (by decide) _
  have hh := z.raise hp he ha
  rw [Nat.cast_pow,log_pow] at hh
  norm_num at hh
  have hn := z.toModel.one hp (he.trans ha)
  apply le_of_mul_le_mul_left _ (show 0<log A by linarith)
  linarith only [hh,hn,mul_le_mul_of_nonneg_right hl (show 0≤H h A by linarith)]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)

include z

lemma Data.iter (hp : 0<A) (ha : A^(2^n)≤X) (hl : 10^6≤log A) :
    (28/25)^n*H h A≤H h (A^(2^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul] at ha
    rw [pow_succ,pow_succ 2,pow_mul]
    have hh : A≤A^(2^n) := Nat.le_self_pow (by positivity) _
    have he := hl.trans (log_le_log (show 0<(A:ℝ) by positivity)
      (show (A:ℝ)≤(A^(2^n):ℕ) by exact_mod_cast hh))
    have ht := ih ((Nat.le_self_pow (by decide : 2≠0) _).trans ha)
    apply le_trans _ (z.dbl (by positivity) ha he)
    linarith only [ht]

lemma Data.factor (hp : 0<L) (hl : 10^6≤log L)
    (hX : (L^8)^(2^24)≤X) : 14*H h (L^8)≤H h X := by
  have he := hl.trans (log_le_log (show 0<(L:ℝ) by positivity)
    (show (L:ℝ)≤(L^8:ℕ) by exact_mod_cast Nat.le_self_pow (by decide : 8≠0) L))
  have hh := z.iter (by positivity) hX he
  have ho := z.toModel.one (show 0<L^8 by positivity)
    ((Nat.le_self_pow (by decide : 2^24≠0) _).trans hX)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ)≤(28/25)^24) (zero_le_one.trans ho)).trans (hh.trans (z.toModel.mono hX le_rfl))

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)

include z

lemma Data.absolute (ha : 0<A) (hab : A≤B) (hi : i∈Icc 1 B) :
    H (norm r) (B/i)-H (norm r) (A/i)≤2*(log B-log A+8) := by
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rcases le_or_gt i A with h|h
  · linarith only [z.up (Nat.div_pos h hp) (Nat.div_le_div_right hab),
      (log_div hp hi).2,(log_div hp h).1]
  rw [Nat.div_eq_of_lt h,show H (norm r) 0=0 from total_zero _]
  have hh := log_le_log (show 0<(A:ℝ) by positivity)
    (show (A:ℝ)≤ i by exact_mod_cast h.le)
  linarith only [hh,(log_div hp hi).2,z.top (B/i)]

lemma Data.abs_tail (ha : 0<A) (hab : A≤B) :
    log A*(H (norm h) B-H (norm h) A)≤2*(log B-log A+8)*H (norm h) B := by
  have hs := Icc_subset_Icc (le_refl 1) hab
  apply le_trans (b:=H (norm h*norm r) B-H (norm h*norm r) A)
  · unfold H total
    rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
    apply sum_le_sum
    intro i hi
    have ht := (mem_sdiff.mp hi).2
    have hu := mem_Icc.mp (mem_sdiff.mp hi).1
    rw [mem_Icc] at ht
    have he := log_le_log (show 0<(A:ℝ) by positivity)
      (show (A:ℝ)≤ i by exact_mod_cast (show A≤ i by omega))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right he (abs_nonneg (h i))).trans (z.norm_log i)) (by positivity)
  rw [diff_eq _ _ hab]
  conv_rhs => rhs;rw [H,total]
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (z.absolute ha hab hi) (norm_nonneg _ _)

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

structure Band (X A B Y : ℕ) (t : ℝ) : Prop where
  ht : 10^6≤t
  hy : 0<Y
  hx : Y≤X
  ha : X≤A
  hb : A≤B
  div : B≤X*Y
  big : 10^6*t≤log X
  width : log B-log A=2*t
  high : log B-log X=8*t

variable {t : ℝ}

lemma Band.xpos (b : Band X A B Y t) : 0<X := b.hy.trans_le b.hx

lemma Band.pos (b : Band X A B Y t) : 0<t := by linarith [b.ht]

lemma Data.close (z : Data X f h r) (b : Band X A B Y t) :
    H (norm h) B-H h X ≤ H h X/10000 := by
  have hh := z.abs_tail b.xpos (b.ha.trans b.hb)
  rw [b.high,z.norm_eq le_rfl] at hh
  have ht := z.toModel.one b.xpos le_rfl
  have he := norm_mono h (b.ha.trans b.hb)
  rw [z.norm_eq le_rfl] at he
  have hu := mul_le_mul_of_nonneg_right b.big (sub_nonneg.mpr he)
  have hv := mul_le_mul_of_nonneg_right b.ht (show 0≤H (norm h) B by linarith)
  apply le_of_mul_le_mul_left _ b.pos
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left he b.pos.le,
    mul_nonneg b.pos.le (show 0≤H h X by linarith),show 0≤H (norm h) B by linarith]

noncomputable def term (h r : ArithmeticFunction ℝ) (A B i : ℕ) :=
  h i/i*(H r (B/i)-H r (A/i))

lemma Data.term_abs (z : Data X f h r) (ha : 0<A) (hb : A≤B) (hi : i∈Icc 1 B) :
    |term h r A B i| ≤ 2*(log B-log A+8)*(norm h i/i) := by
  rw [term,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((delta r (Nat.div_le_div_right hb)).trans (z.absolute ha hb hi)) (norm_nonneg h i)

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)

include z b

lemma Data.worst (hi : i∈Icc 1 B) :
    -(5*t)*(norm h i/i)≤term h r A B i := by
  have hh := z.term_abs (b.xpos.trans_le b.ha) b.hb hi
  rw [b.width] at hh
  have ht := mul_le_mul_of_nonneg_right (show 2*(2*t+8)≤5*t by linarith [b.ht])
    (norm_nonneg h i)
  linarith only [(abs_le.mp hh).1,ht]

lemma Data.best (hi : i∈Icc 1 X \ Icc 1 Y) :
    9/20*t*(h i/i)≤term h r A B i := by
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rw [mem_Icc] at hj
  have hv : B/i≤X := by
    have hh := b.div.trans (Nat.mul_le_mul_left X (show Y≤ i by omega))
    have hu : B/i≤X*i/i := Nat.div_le_div_right hh
    rwa [Nat.mul_div_cancel _ hp] at hu
  have hd := z.down (Nat.div_le_div_right b.hb) hv
  have ha := hi.trans b.ha
  rw [term,mul_comm (h i/i)]
  apply mul_le_mul_of_nonneg_right _ (z.toModel.small hi)
  linarith only [hd,(log_div hp ha).2,(log_div hp (ha.trans b.hb)).1,b.width,b.ht]

lemma Data.middle :
    9/20*t*(H h X-H h Y)≤∑ i∈Icc 1 X \ Icc 1 Y,term h r A B i := by
  unfold H total
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc (le_refl 1) b.hx),mul_sum]
  exact sum_le_sum fun _ hi => z.best b hi

lemma Data.ends :
    -(5*t)*(H (norm h) B-H h X+H h Y)≤
      (∑ i∈Icc 1 B \ Icc 1 X,term h r A B i) + ∑ i∈Icc 1 Y,term h r A B i := by
  rw [← z.norm_eq le_rfl,← z.norm_eq b.hx]
  unfold H total
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc (le_refl 1) (b.ha.trans b.hb)),mul_add,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum fun _ hi => z.worst b (mem_sdiff.mp hi).1)
    (sum_le_sum fun _ hi => z.worst b (Icc_subset_Icc le_rfl (b.hx.trans (b.ha.trans b.hb)) hi))

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)

include z b

lemma Data.main (hf : 14*H h Y≤H h X) :
    t*H h X/20≤H (twistLog h) B-H (twistLog h) A := by
  rw [z.recu,diff_eq _ _ b.hb]
  change _ ≤ ∑ i∈Icc 1 B,term h r A B i
  rw [← sum_sdiff (Icc_subset_Icc (le_refl 1) (b.ha.trans b.hb)),
      ← sum_sdiff (Icc_subset_Icc (le_refl 1) b.hx)]
  have hh := z.toModel.one b.xpos le_rfl
  linarith only [z.middle b,z.ends b,mul_le_mul_of_nonneg_left (z.close b) b.pos.le,
    mul_le_mul_of_nonneg_left hf b.pos.le,mul_nonneg b.pos.le (show 0≤H h X by linarith)]

lemma Data.adjust :
    H (twistLog h) B-H (twistLog h) A-log B*(H h B-H h A)≤
    2*t*(H (norm h) B-H h X) := by
  have hs := Icc_subset_Icc (le_refl 1) b.hb
  have he := norm_mono h b.ha
  rw [z.norm_eq le_rfl] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left he (H (norm h) B))
    (show 0≤2*t by linarith [b.ht]))
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum,mul_sum,
      ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rw [mem_Icc] at hu
  have ha := b.xpos.trans_le b.ha
  have hl := log_le_log (show 0<(A:ℝ) by positivity)
    (show (A:ℝ)≤ i by exact_mod_cast (show A≤ i by omega))
  have hh := log_le_log (show 0<(i:ℝ) by positivity) (show (i:ℝ)≤B by exact_mod_cast hi)
  change log i*h i/i-log B*(h i/i)≤2*t*(|h i|/i)
  rw [mul_div_assoc,← sub_mul] 
  have hn : |log i-log B|≤2*t := abs_le.mpr (by constructor <;> linarith [b.width])
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)

include z

lemma Data.abs_psi (N : ℕ) : total ⇑(twistLog (norm h)) N≤12*N*H (norm h) N := by
  apply le_trans (b:=total ⇑(norm h*norm r) N)
  · exact sum_le_sum fun i _ => z.norm_log i
  rw [total_conv,H,total,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  have hp : 0<(i:ℝ) := by positivity
  have hl : ((N/i:ℕ):ℝ)≤(N:ℝ)/i :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self N i)
  have hq : total (norm r) (N/i)≤2*(6*((N/i:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (psi_bound _) (by norm_num : (0:ℝ)≤2))
    rw [mul_sum]
    exact sum_le_sum fun d _ => z.abs_bound d
  have he := mul_le_mul_of_nonneg_left (show total (norm r) (N/i)≤12*(N/i:ℝ) by linarith)
    (show 0≤norm h i from abs_nonneg _)
  exact he.trans_eq (by ring)

lemma Data.early (N : ℕ) :
    log N*total (norm h) N≤13*N*H (norm h) N := by
  have he : log N*total (norm h) N≤total ⇑(twistLog (norm h)) N+N*H (norm h) N := by
    unfold H total
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hu⟩ := mem_Icc.mp hi
    have hp : 0<(i:ℝ) := by positivity
    have hp' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hh := log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at hh
    change _≤log i*norm h i+_
    exact (mul_le_mul_of_nonneg_right (show log N≤log i+N/i by linarith)
      (show 0≤norm h i from abs_nonneg _)).trans_eq (by ring)
  linarith only [he,z.abs_psi N]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

lemma replace (z : Data X f h r) (hn : 0<N) (hb : N≤B) :
    |H f N-H h N*partialChi B|≤ total (norm h) N/N := by
  rw [z.eqn,H_conv]
  conv_lhs => arg 1; rhs; lhs;rw [H,total]
  rw [total,sum_mul,← sum_sub_distrib,Finset.sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hp := (mem_Icc.mp hi).1
  have hp' : 0<(i:ℝ) := by positivity
  have hn' : 0<(N:ℝ) := by positivity
  have ht : |H base (N/i)-partialChi B|≤(i:ℝ)/N := by
    rw [abs_sub_comm]
    apply le_trans (Weight.tail ((Nat.div_le_self N i).trans hb))
    rw [div_le_div_iff₀ (by positivity) hn']
    linarith only [fl_lt N hp]
  rw [← mul_sub,abs_mul,abs_div,abs_of_nonneg hp'.le]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0≤|h i|/i)).trans
  change _≤|h i|/N
  exact le_of_eq (by field_simp)

variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)

include z b

lemma Data.endpoint (ha : A≤N) (hb : N≤B) :
    |log B*(H f N-H h N*partialChi B)|≤52*H h X := by
  have ht := z.toModel.one b.xpos le_rfl
  have hn := (b.xpos.trans_le b.ha).trans_le ha
  have hp := hn.trans_le hb
  have hu := log_le_log (show 0<(X:ℝ) by exact_mod_cast b.xpos)
    (show (X:ℝ)≤N by exact_mod_cast b.ha.trans ha)
  have hv := log_nonneg (show 1≤(B:ℝ) by exact_mod_cast hp)
  rw [abs_mul,abs_of_nonneg hv]
  apply le_trans (mul_le_mul_of_nonneg_left (replace z hn hb) hv)
  have hs : 0≤total (norm h) N := sum_nonneg fun _ _ => abs_nonneg _
  have hh := mul_le_mul_of_nonneg_right (show log B≤2*log N by linarith [b.high,b.big,b.ht]) hs
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<(N:ℝ))]
  have he : H (norm h) N≤2*H h X := by linarith only [norm_mono h hb,z.close b,ht]
  linarith only [hh,z.early N,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) N)]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.Growth

open Finset Real Weight Transfer

open scoped ArithmeticFunction

variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable {t : ℝ}

theorem Data.gain (z : Data X f h r) (b : Band X A B Y t) (hf : 14*H h Y≤H h X) :
    t/100≤log B*(H f B-H f A) := by
  have hh := z.toModel.one b.xpos le_rfl
  have ht : 0≤H h X := by linarith
  have hd : t*H h X/25≤log B*(H h B-H h A) := by
    linarith only [z.main b hf,z.adjust b,mul_le_mul_of_nonneg_left (z.close b) b.pos.le,
      mul_nonneg b.pos.le ht]
  have h₁ := (abs_le.mp (z.endpoint b b.hb le_rfl)).1
  have h₂ := (abs_le.mp (z.endpoint b le_rfl b.hb)).2
  have hl := Weight.lower ((b.xpos.trans_le b.ha).trans_le b.hb)
  have he := mul_le_mul hd hl (by norm_num) ((show 0≤t*H h X/25 by have := b.pos;positivity).trans hd)
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right b.ht ht,
    mul_le_mul_of_nonneg_left hh b.pos.le,ht]

def D : ℕ := 8*2^24

lemma params (hp : 0<L) (hl : 10^6≤log L) :
    Band (L^D) (L^(D+6)) (L^(D+8)) (L^8) (log L) := by
  refine ⟨hl,by positivity,Nat.pow_le_pow_right hp (by decide),
    Nat.pow_le_pow_right hp (by omega),Nat.pow_le_pow_right hp (by omega),?_,?_,?_,?_⟩
  · rw [pow_add]
  all_goals simp only [Nat.cast_pow,log_pow,Nat.cast_add];norm_num [D];linarith

theorem lower {p : ℕ} [Fact p.Prime] (hp : 0<L) (hl : 10^6≤log L)
    (hx : L^D<p) (he : excludes p (L^D)) (ht : Residue.extra p (L^D)) :
    (1:ℝ)/10^11≤ H (probe p false) (L^(D+8))-H (probe p false) (L^(D+6)) := by
  obtain ⟨h,z⟩ := production hx he ht
  have hh := z.gain (params hp hl) (z.factor hp hl (by rw [← pow_mul];exact le_rfl))
  rw [Nat.cast_pow,log_pow] at hh
  have hd : ((D+8:ℕ):ℝ)=134217736 := by norm_num [D]
  rw [hd] at hh
  apply le_of_mul_le_mul_left _ (show 0<log L by linarith)
  linarith only [hh,hl]

end FourSquareRefinement.Growth

namespace FourSquareRefinement.LongSum

open Polynomial Finset

variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

open Stepanov

lemma term_le (hf : f.natDegree≤1000000000) (a : Ix r s) :
    (term Q h f a).natDegree≤Q*r+s+1000000000*h := by
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hu := calc
    (X^(Q*a.1.val)*f^(a.2.2.val*h)).natDegree
       ≤ (X^(Q*a.1.val) : F[X]).natDegree+(f^(a.2.2.val*h)).natDegree := natDegree_mul_le
    _ ≤ Q*r+1*h*1000000000 := by rw [natDegree_X_pow,natDegree_pow]; gcongr <;> omega
  omega

lemma turn_le (hf : f.natDegree≤1000000000) (k : ℕ) (A : F[X]) :
    (turn f k A).natDegree ≤ A.natDegree+1000000000 := by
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

lemma turn_many (hf : f.natDegree≤1000000000) (k l j : ℕ) :
    ((turn f k)^[l] (X^j)).natDegree≤j+1000000000*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (turn_le hf k _).trans (by omega)

lemma row_le (hf : f.natDegree≤1000000000) {l : ℕ} (hl : l<D) (a : Ix r s) :
    (row f h e l a).natDegree < s+r+1000000000*D := by
  apply lt_of_le_of_lt natDegree_mul_le
  have he := natDegree_mul_le (p:=(X:F[X])^a.1.val) (q:=C (e^a.2.2.val))
  rw [natDegree_X_pow,natDegree_C] at he
  have := turn_many hf (a.2.2.val*h) l a.2.1.val
  omega

variable [Fintype F] [CharP F p]

lemma point_count (hc : Fintype.card F=Q) (hz : (Q:F)=0)
    (hQ : 2*h≤Q) (hs : s≤h) (hd : D*(s+r+1000000000*D)<r*s*2)
    (hD : 0<D) (hp : D≤p) {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤1000000000)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^h=e) :
    S.card*D≤Q*r+s+1000000000*h := by
  obtain ⟨c,hcn,hb⟩ := choose_coeff hd (row (X*g) h e) (fun _ hl => row_le hf hl)
  have hn := blend_ne hQ hs hg hcn
  refine (count S hD hn ?_).trans (blend_le (term_le hf))
  intro y hy
  obtain ⟨h₁,h₂⟩ := hx y hy
  apply multiplicity hp hn h₁
  intro l hl
  rw [row_eval hz (by rw [← hc];exact FiniteField.pow_card _) h₂,hb l hl,eval_zero]

lemma params (hr : 1≤r) (hp : 1000000000000*r≤p) :
    (2*r-1)*(10000000000*r^2+r+1000000000*(2*r-1))<r*(10000000000*r^2)*2 ∧
    10000000000*r^2≤(p^2-1)/2 := by
  constructor
  · calc
      _ ≤ (2*r-1)*(10000000000*r^2+r+1000000000*(2*r)) := by gcongr;omega
      _ < _ := by rw [Nat.sub_mul];have : 0<r^2 := by positivity
                  have : 0<r^3 := by positivity
                  rw [tsub_lt_iff_right (Nat.mul_le_mul_right _ (show 1≤2*r by omega))]
                  nlinarith
  have : (1000000000000*r)^2≤p^2 := by gcongr
  have : 0<r^2 := by positivity
  linarith [show p^2≤2*((p^2-1)/2)+2 by omega]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] {p m W : ℕ}

lemma numeric {r s : ℕ} (hp : 2000000000000≤ m) (hr : r=m/1000000000000)
    (hl : p≤(m+1)^2)
    (hs : s*(2*r-1)≤ p*r+10000000000*r^2+1000000000*((p-1)/2)) :
    2*s≤ p+1000000000000000000000000*m := by
  have he : 1000000000000*r≤ m ∧ m≤2000000000000*r ∧ 2≤ r := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*r-1 by omega)
  rw [mul_assoc,Nat.mul_sub (p+1000000000000000000000000*m),mul_one]
  apply Nat.le_sub_of_add_le
  have hn : p≤(2000000000001*r)^2 := hl.trans (Nat.pow_le_pow_left (by omega) _)
  nlinarith [show 2*((p-1)/2)≤ p by omega,
    Nat.mul_le_mul_right m he.2.2,Nat.mul_le_mul_right r he.1,Nat.mul_le_mul_right r he.2.1]

variable [CharP F p]

lemma upper (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤ p) (hl : p≤(m+1)^2)
    {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤1000000000)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^((p-1)/2)=1) :
    2*S.card≤ p+1000000000000000000000000*m := by
  let r := m/1000000000000
  obtain ⟨hd,hs⟩ := params (p:=m) (r:=r) (by unfold r;omega) (by unfold r;omega)
  apply numeric hp (r:=r) rfl hl
  apply point_count hc (CharP.cast_eq_zero F p) _ _ hd
    (by unfold r;omega) _ hg hf S hx
  · omega
  · omega
  unfold r;have : m≤ p := (Nat.le_self_pow (by decide : 2≠0) m).trans hm
  omega

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

variable [CharP F p]

lemma complete (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    {g : F[X]} (hg : g.eval 0≠0) (hd : (X*g).natDegree≤1000000000) :
    (∑ x : F, χ ((X*g).eval x))≤10^25*(m:ℝ) := by
  let S := univ.filter (fun x : F => χ ((X*g).eval x)=1)
  have hs : 2*S.card≤p+10^24*m := upper hc hp hm hl hg hd S
    (fun _ hx => RationalSum.power hc (by nlinarith) ho (mem_filter.mp hx).2)
  have hv := sum_estimate (X*g) (mul_ne_zero X_ne_zero (by intro he; simp [he] at hg))
  rw [hc] at hv
  change _≤2*(S.card:ℝ)+_ at hv
  linarith only [hv,show (2:ℝ)*S.card≤(p:ℝ)+10^24*m by exact_mod_cast hs,
    show ((X*g).natDegree:ℝ)≤1000000000 by exact_mod_cast hd,show (2000000000000:ℝ)≤ m by exact_mod_cast hp]

lemma singleton_bound {n : ℕ} (hn : n≤1000000000) (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    (a : Fin n → F) (j : Fin n) (hj : ∀ k, a k=a j → k=j) :
    (∑ x : F, ∏ k, χ (x+a k))≤10^25*(m:ℝ) := by
  let T := univ.erase j
  let g := ∏ k∈T, (X+C (a k-a j))
  have ht : T.card=n-1 := by simp [T]
  have hg : g.eval 0≠0 := by
    rw [show g=∏ k∈T, (X+C (a k-a j)) by rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro k hk
    simpa using sub_ne_zero.mpr (fun he => (mem_erase.mp hk).1 (hj k he))
  have hd : (X*g).natDegree≤1000000000 := by
    have he : g.natDegree≤n-1 := (natDegree_prod_le _ _).trans (by simp only [natDegree_X_add_C,sum_const,ht];norm_num)
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    have := j.isLt;omega
  have hu := complete hc hp hm hl ho hg hd
  rw [← Equiv.sum_comp (Equiv.addRight (a j))] at hu
  convert hu using 1
  apply sum_congr rfl
  intro x _
  rw [← High.chi_prod,← mul_prod_erase _ _ (mem_univ j)]
  simp only [g,eval_mul,eval_prod,eval_X,eval_add,eval_C,Equiv.coe_addRight]
  congr 2
  apply prod_congr rfl
  intros;ring

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

open High

variable [CharP F p]

lemma raw {r : ℕ} (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    (V : Finset F) :
    (∑ x : F, win V x^(2*r)) ≤ (V.card:ℝ)^(2*r)*(10^25*m)+
      (r:ℝ)^(2*r)*V.card^r*p := by
  let S := diagonals (Fin (2*r)) r (↥V)
  let f := fun a : Fin (2*r) → V => ∑ x : F, ∏ j, χ (x+(a j:F))
  have hs : ∀ a∉S, f a≤10^25*m := by
    intro a ha
    have : Nonempty (Fin (2*r)) := ⟨⟨0,by omega⟩⟩
    obtain ⟨j,hj⟩ := heavy (by rw [Fintype.card_fin] : Fintype.card (Fin (2*r))=2*r) ha
    exact LongSum.singleton_bound hr hc hp hm hl ho (fun k => (a k:F)) j (fun k hk => hj k (Subtype.ext hk))
  have ht := expend S f (by positivity : (0:ℝ)≤10^25*m)
    (fun a => RationalSum.crude hc (fun j => (a j:F))) hs
  rw [expand_power]
  apply ht.trans
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow]
  apply add_le_add le_rfl
  have hh : S.card ≤ r^(2*r)*V.card^r := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      (diag_card (α:=↥V) (β:=Fin (2*r)) (n:=r))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Polynomial Finset Moment

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

set_option maxRecDepth 5000 in
section

variable [CharP F p]

variable {r : ℕ}

lemma moment (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 4*10^24≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^(2*r)) :
    (∑ x : F, win V x^(2*r))≤(10^25+(r:ℝ)^(2*r))*(V.card:ℝ)^r*V.card^(2*r) := by
  have hs : 2000000000000≤p.sqrt := Nat.le_sqrt.mpr hp
  have h₁ : p.sqrt^2≤p := by rw [sq];exact Nat.sqrt_le _
  have h₂ : p≤(p.sqrt+1)^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  apply (raw hr0 hr hc hs h₁ h₂ ho V).trans
  have hh : p.sqrt≤V.card^r := by
    by_contra! h
    have he := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    rw [← pow_mul,mul_comm r 2] at he
    exact (Nat.not_lt.mpr (h₁.trans hv)) he
  have hu := mul_le_mul_of_nonneg_left (show (p.sqrt:ℝ)≤(V.card:ℝ)^r by exact_mod_cast hh)
    (show 0≤(V.card:ℝ)^(2*r) by positivity)
  have ht := mul_le_mul_of_nonneg_left (show (p:ℝ)≤(V.card:ℝ)^(2*r) by exact_mod_cast hv)
    (show 0≤(r:ℝ)^(2*r)*V.card^r by positivity)
  linarith only [ht,hu]

lemma trick {t B k : ℝ} {n : ℕ} (hn : 0<n) (ht : 0≤t) (hB : 0≤B) (hk : 0≤k) :
    k*B^n*t≤B^n*B+k^n*t^n*B := by
  rcases le_total (k*t) B with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (show 0≤B^n by positivity),
      show 0≤k^n*t^n*B by positivity]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB h (n-1))
    (show 0≤k*t*B by positivity)
  rw [show B^(n-1)*(k*t*B)=k*B^n*t by
    conv_rhs => rw [← Nat.sub_add_cancel hn,pow_succ]
    ring,show (k*t)^(n-1)*(k*t*B)=(k*t)^n*B by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn],mul_pow] at hu
  exact hu.trans (le_add_of_nonneg_left (by positivity))

lemma mean {ι : Type*} (hr0 : 0<r) (hr : 2*r≤1000000000) (hc : Fintype.card F=p) (hp : 4*10^24≤p) (ho : p%2=1)
    (V : Finset F) (hv : p≤V.card^(2*r)) (S : Finset ι) (R : ι → F)
    (hi : Set.InjOn R S) (k : ℝ) (hk : 0≤k) :
    k*(∑ i∈S, |win V (R i)|) ≤ (S.card+(10^25+(r:ℝ)^(2*r))*k^(2*r)*V.card^r)*V.card := by
  have hV : 0<V.card := by
    by_contra! hh
    have : V.card=0 := by omega
    rw [this] at hv
    rw [zero_pow (by omega : 2*r≠0)] at hv
    norm_num at hp
    omega
  have ht : ∑ i∈S, win V (R i)^(2*r) ≤ (10^25+(r:ℝ)^(2*r))*(V.card:ℝ)^r*V.card^(2*r) := by
    apply le_trans _ (moment hr0 hr hc hp ho V hv)
    rw [← sum_image (f:=fun x => win V x^(2*r)) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by rw [pow_mul];positivity)
  have hu := sum_le_sum (s:=S) (fun i _ => trick (by omega : 0<2*r) (abs_nonneg (win V (R i)))
    (Nat.cast_nonneg (α:=ℝ) V.card) hk)
  have he (x : ℝ) : |x|^(2*r)=x^(2*r) := by rw [pow_mul,sq_abs,pow_mul]
  simp only [he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [← sum_mul,← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (show 0<(V.card:ℝ)^(2*r) by positivity)
  linear_combination hu+k^(2*r)*(V.card:ℝ)*ht

end

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open RationalSum Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

variable [Fact p.Prime] {r : ℕ}

lemma estimate (hr0 : 0<r) (hr : 2*r≤1000000000) (hp : 4*10^24≤p) (ho : p%2=1) (hu : U<p) (h : Supply P M U)
    (hs : N*U<p) (hv : V<p) (hc : p≤V^(2*r)) (b : Bool) (k : ℝ) (hk : 0≤k) :
    k*(∑ z∈good P N,|line p b V z|)≤
      ((N:ℝ)*P.card+(10^25+(r:ℝ)^(2*r))*k^(2*r)*V^r)*V := by
  norm_num at hp
  have he := mean hr0 hr (ZMod.card p) (by norm_num;exact hp) ho (shifts p V) (by rwa [shifts_card hv])
    _ _ (inject (by omega) hu h hs) k hk
  rw [shifts_card hv] at he
  have hq : (good P N).card≤N*P.card := by rw [← pair_count];exact card_le_card (filter_subset _ _)
  apply le_trans _ (he.trans (by gcongr;exact_mod_cast hq))
  apply mul_le_mul_of_nonneg_left _ hk
  apply sum_le_sum
  rintro ⟨i,q⟩ hz
  have hq' : q∈P := (mem_product.mp (mem_filter.mp hz).1).2
  exact line_win (by omega) hv (h.prime q hq').pos ((h.upper q hq').trans_lt hu) _ _

lemma amplify (hr0 : 0<r) (hr : 2*r≤1000000000) (hp : 4*10^24≤p) (ho : p%2=1) (hu : U<p) (h : Supply P M U)
    (hs : N*U<p) (hm : N≤M^2) (hv : V<p) (hc : p≤V^(2*r))
    (b : Bool) (k : ℝ) (hk : 0≤k) :
    k*((P.card:ℝ)*V*|total (probe p b) N|)≤
      ((N:ℝ)*P.card+(10^25+(r:ℝ)^(2*r))*k^(2*r)*V^r)*V+
      k*(N*V:ℝ)+k*((P.card:ℝ)*V*(8*U*V)) := by
  have ht := move (bounded_probe (p:=p) b) N h.upper V
  have hh := trim h hm (line_bound (p:=p) b V)
  have he := LongSum.estimate hr0 hr hp ho hu h hs hv hc b k hk
  change (P.card:ℝ)*V*|total (probe p b) N|≤|∑ z∈pairs P N,line p b V z|+_ at ht
  linarith only [mul_le_mul_of_nonneg_left ht hk,mul_le_mul_of_nonneg_left hh hk,he]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

lemma pool_count (hl : 10^11≤L) (ht : 30≤log L) (hd : 2≤d) (hu : d≤10^9) :
    L^(d+1)≤(Window.pool (L^(d+2)) (L^(d+4))).card := by
  have hp : 0<L := by omega
  have hb := Window.pool_lower (M:=L^(d+2)) (N:=L^(d+4)) (by positivity)
    (Nat.pow_le_pow_right hp (by omega))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_add] at hb
  push_cast at hb
  have ha : (10:ℝ)^11≤L := by exact_mod_cast hl
  have hf : (d:ℝ)≤10^9 := by exact_mod_cast hu
  have hg : 0≤log L := by linarith
  have he : √((L:ℝ)^(d+4))≤(L:ℝ)^(d+1) := by
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,pow_le_pow_right₀ (by linarith) (by omega)⟩
  let n := ((Window.pool (L^(d+2)) (L^(d+4))).card:ℝ)
  have hx : 0≤n := by unfold n;positivity
  have h₁ : (L:ℝ)^(d+2)*log L≤
      n*(2*((d+4:ℝ)*log L))+4*√((L:ℝ)^(d+4))*((d+4:ℝ)*log L) := by
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h₂ : (d+4:ℝ)*log L≤2*10^9*log L := by
    apply mul_le_mul_of_nonneg_right _ hg;linarith
  have h₃ := mul_le_mul he h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hx
  have h₅ := mul_le_mul_of_nonneg_right ha (show 0≤(L:ℝ)^(d+1)*log L by positivity)
  rw [show (L:ℝ)^(d+2)=(L:ℝ)^(d+1)*L from pow_succ _ _] at h₁
  suffices (L:ℝ)^(d+1)≤n by unfold n at this;exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<log L by linarith)
  linarith only [h₁,h₃,h₄,h₅,show 0≤(L:ℝ)^(d+1)*log L by positivity]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

noncomputable def scale (L : ℕ) := 10^15*log L

lemma cost (hr : 0<r) (hh : 2*r≤10^9) (hp : 0<L) (h : 10^24≤log L) :
    0≤ scale L ∧ 8*scale L≤L ∧
    (10^25+(r:ℝ)^(2*r))*scale L^(2*r)≤(L:ℝ) := by
  have ht : 1≤ scale L := by unfold scale;linarith
  have hv : 0< scale L := by linarith
  have hu : (2:ℝ)*r≤10^9 := by exact_mod_cast hh
  have hl : 0<(L:ℝ) := by positivity
  have hc : ((10:ℝ)^26*scale L)^(2*r)≤L := by
    apply (log_le_log_iff (by positivity) hl).mp
    have ho : 0<log L := by linarith
    have he := log_le_sub_one_of_pos (show 0<log L/10^12 by positivity)
    rw [Real.log_div ho.ne' (by positivity),log_pow] at he
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow,scale,log_mul (by positivity)
      ho.ne',log_pow]
    push_cast at he ⊢
    have ha := log_le_sub_one_of_pos (show 0<(10:ℝ) by norm_num)
    apply le_trans (b:=((2:ℝ)*r)*(log L/10^9))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nth_rw 2 [show log L=10^9*(log L/10^9) by ring]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hz : 1≤(10:ℝ)^26*scale L := by linarith
  have hn : 1≤2*r := by omega
  refine ⟨hv.le,?_,?_⟩
  · have hq := (pow_le_pow_right₀ hz hn).trans hc
    rw [pow_one] at hq
    linarith
  rw [mul_pow] at hc
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ : (10:ℝ)^25≤(10^25)^(2*r) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10^25) hn
  have h₂ : (r:ℝ)^(2*r)≤(10^25)^(2*r) := by
    apply pow_le_pow_left₀ (by positivity);linarith
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) hn)
    (show 0≤((10:ℝ)^25)^(2*r) by positivity)
  rw [← mul_pow,pow_one] at h₃
  rw [show (10:ℝ)^26=10*10^25 by ring]
  linarith

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Moment Weight Transfer

variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real

lemma pay {C k T Q J Y n : ℝ} (hn : 0≤n)
    (hQ : 0<Q) (hJ : 0<J) (h₁ : k≤Q) (h₂ : k*(8*Y*J)≤n)
    (h₃ : C≤n*Q)
    (ht : k*(Q*J*|T|)≤(n*Q+C)*J+k*(n*J)+k*(Q*J*(8*Y*J))) :
    k*|T|≤4*n := by
  apply le_of_mul_le_mul_left _ (mul_pos hQ hJ)
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn hJ.le),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hQ hJ).le,mul_le_mul_of_nonneg_right h₃ hJ.le]

variable {d r : ℕ}

lemma shift_cost (h : L^(d+6)≤N) (hk : 8*scale L≤L) :
    scale L*(8*(L^(d+4):ℕ)*(L:ℝ))≤N := by
  push_cast
  rw [show scale L*(8*(L:ℝ)^(d+4)*L)=8*scale L*((L:ℝ)^(d+4)*L) by ring]
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0≤(L:ℝ)^(d+4)*L)).trans
  rw [mul_comm,← pow_succ,← pow_succ]
  exact_mod_cast h

lemma main_cost {P : Finset ℕ} {C : ℝ} (hl : 0<L) (h : L^(d+6)≤N)
    (hj : L^(d+1)≤P.card) (hk : C≤(L:ℝ)) :
    C*(L:ℝ)^(2*d+2)≤N*(P.card:ℝ) := by
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0≤(L:ℝ)^(2*d+2))).trans
  exact_mod_cast (calc
    L*L^(2*d+2) = L^(2*d+3) := (pow_succ' _ _).symm
    _ ≤ L^((d+6)+(d+1)) := Nat.pow_le_pow_right hl (by omega)
    _ = L^(d+6)*L^(d+1) := pow_add _ _ _
    _ ≤ N*P.card := Nat.mul_le_mul h hj)

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

variable [Fact p.Prime]

theorem cancellation (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L) (hd : 4≤d) (hu' : 2*(2*d+2)≤10^9)
    (h₁ : L^(2*d+12)<p) (h₂ : p≤L^(2*(2*d+2)))
    (ha : L^(d+6)≤N) (hb : N≤L^(d+8)) (b : Bool) :
    scale L*|total (probe p b) N|≤4*(N:ℝ) := by
  have hl' : 0<L := by omega
  let P := Window.pool (L^(d+2)) (L^(d+4))
  have hh : Supply P (L^(d+2)) (L^(d+4)) :=
    ⟨fun _ h => (Window.pool_spec.mp h).2.2.1,fun _ h => (Window.pool_spec.mp h).1,
      fun _ h => (Window.pool_spec.mp h).2.1⟩
  have hP : L^(d+1)≤P.card := LongSum.pool_count hl (by linarith) (by omega) (by omega)
  have hs : N*L^(d+4)<p := lt_of_le_of_lt (Nat.mul_le_mul_right _ hb)
    (by rw [← pow_add,show d+8+(d+4)=2*d+12 by omega];exact h₁)
  have hu : L^(d+4)<p := lt_of_le_of_lt (Nat.pow_le_pow_right hl' (by omega)) h₁
  have hv : L<p := lt_of_le_of_lt (Nat.le_self_pow (by omega) _) h₁
  have hm : N≤(L^(d+2))^2 := hb.trans (by rw [← pow_mul];exact Nat.pow_le_pow_right hl' (by omega))
  obtain ⟨h0,hk,hc'⟩ := cost (by omega : 0<2*d+2) hu' hl' he
  have hP' : L≤P.card := (Nat.le_self_pow (by omega) _).trans hP
  have ht := LongSum.amplify (by omega) hu' hp ho hu hh hs hm hv h₂ b (scale L) h0
  have hQ : 0<P.card := by omega
  apply LongSum.pay (by positivity) (by positivity) (by positivity)
    ((show scale L≤L by linarith).trans (by exact_mod_cast hP'))
    (shift_cost ha hk) (main_cost hl' ha hP hc') ht

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

variable [Fact p.Prime]

theorem band (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L) (hd : 4≤d) (hu : 2*(2*d+2)≤10^9)
    (h₁ : L^(2*d+12)<p) (h₂ : p≤L^(2*(2*d+2))) (b : Bool) :
    H (probe p b) (L^(d+8))-H (probe p b) (L^(d+6))<1/10^11 := by
  have hl' : 0<L := by omega
  have ha : L^(d+6)≤L^(d+8) := Nat.pow_le_pow_right hl' (by omega)
  have hk : 0< scale L := by unfold scale;linarith
  have hab := abel_aux (f:=probe p b) hk.le (by positivity) ha
    (fun _ hi hj => LongSum.cancellation hp ho hl he hd hu h₁ h₂ hi hj b)
  have hv : scale L*total (probe p b) (L^(d+8))/(L^(d+8):ℕ) ≤ 4 := by
    rw [div_le_iff₀ (by positivity : 0<((L^(d+8):ℕ):ℝ))]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le).trans
      (LongSum.cancellation hp ho hl he hd hu h₁ h₂ ha le_rfl b)
  have hh : log (L^(d+8):ℕ)-log (L^(d+6):ℕ)=2*log L := by
    simp only [Nat.cast_pow,log_pow,Nat.cast_add]
    push_cast;ring
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [hh] at hab
  apply hab.trans_lt
  unfold scale at hv ⊢
  linarith only [hv,he]

open Growth

theorem exclusion (hp : 4*10^24≤p) (ho : p%2=1)
    (hl : 10^11≤L) (he : 10^24≤log L)
    (h₁ : L^(2*D+12)<p) (h₂ : p≤L^(2*(2*D+2))) (h : excludes p (L^D)) :
    ¬Residue.extra p (L^D) := by
  have ht := LongSum.band hp ho hl he (by decide : 4≤D) (by decide) h₁ h₂ false
  have hl' : 0<L := by omega
  have hx : L^D<p := (Nat.pow_le_pow_right hl' (by omega)).trans_lt h₁
  exact fun hm => ht.not_ge (Growth.lower hl' (by linarith) hx h hm)

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

lemma root (hp : 0<p) (hd : 0<d) :
    ∃ L : ℕ, 0<L ∧ p≤L^d ∧ d*log L≤log p+d := by
  have hh : ∃ k : ℕ, p≤k^d := ⟨p,Nat.le_self_pow hd.ne' _⟩
  let L := Nat.find hh
  have h : p≤L^d := Nat.find_spec hh
  have hl : 0<L := by by_contra! hl;rw [show L=0 by omega,zero_pow hd.ne'] at h;omega
  refine ⟨L,hl,h,?_⟩
  by_cases h₁ : L=1
  · have := log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)
    simp [h₁];positivity
  have h₂ : (L-1)^d<p := lt_of_not_ge (Nat.find_min hh (show L-1<L by omega))
  have : 0<L-1 := by omega
  have hv := log_le_log (show 0<((L-1:ℕ):ℝ)^d by positivity)
    (show ((L-1:ℕ):ℝ)^d≤p by exact_mod_cast h₂.le)
  have ht := log_le_log (show 0<(L:ℝ) by positivity)
    (show (L:ℝ)≤2*(L-1:ℕ) by exact_mod_cast (show L≤2*(L-1) by omega))
  rw [log_pow] at hv
  rw [log_mul (by positivity) (by exact_mod_cast (by omega : L-1≠0))] at ht
  have he := mul_le_mul_of_nonneg_left
    (show log L≤1+log (L-1:ℕ) by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) d)
  linarith

lemma large (hp : 0<p) (hl : 0<L) (hd : 20≤d) (hu : 2*(2*d+2)≤10^9) (he : 10^35≤log p)
    (ha : p≤L^(2*(2*d+2))) (hb : (2*(2*d+2:ℕ):ℕ)*log L≤log p+(2*(2*d+2:ℕ):ℕ)) :
    4*10^24≤p ∧ 10^11≤L ∧ 10^24≤log L ∧ L^(2*d+12)<p := by
  have hi := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^(2*(2*d+2)) by exact_mod_cast ha)
  rw [log_pow] at hi
  have hf : ((2*(2*d+2):ℕ):ℝ)≤10^9 := by exact_mod_cast hu
  have hl' := log_nonneg (show (1:ℝ)≤L by exact_mod_cast hl)
  have hx : 10^24≤log L := by
    linarith only [hi,he,mul_le_mul_of_nonneg_right hf hl']
  refine ⟨?_,?_,hx,?_⟩
  · have h : (4:ℝ)*10^24≤p := by linarith [log_le_sub_one_of_pos (show 0<(p:ℝ) by positivity)]
    exact_mod_cast h
  · have h : (10:ℝ)^11≤L := by linarith [log_le_sub_one_of_pos (show 0<(L:ℝ) by positivity)]
    exact_mod_cast h
  suffices (L:ℝ)^(2*d+12)<p by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  have hh : ((2*d+12:ℕ):ℝ)+1≤((2*(2*d+2):ℕ):ℝ) := by exact_mod_cast (show 2*d+12+1≤2*(2*d+2) by omega)
  linarith only [mul_le_mul_of_nonneg_right hh hl',hb,hx,hf]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

open Growth

lemma result [Fact p.Prime] (ho : p%8=7)
    (he : 10^35≤log p) :
    ∃ L m : ℕ, 10^24≤log L ∧ p≤L^(2*(2*D+2)) ∧ 0< m ∧
      m≤14*L^D ∧ (2*(2*D+2):ℕ)*log L≤log p+(2*(2*D+2):ℕ) ∧ Good (p*m) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L,hL,h₁,h₂⟩ := root hp (show 0<2*(2*D+2) by omega)
  obtain ⟨hp',hl,ht,hs⟩ := large hp hL (by decide : 20≤D) (by decide) he h₁ h₂
  by_cases hx : excludes p (L^D)
  · have ha := exclusion hp' (by omega) hl ht hs h₁ hx
    unfold Residue.extra at ha
    push Not at ha
    obtain ⟨q,hq,hp,hc,hd⟩ := ha
    obtain ⟨m,hm,hb,hg⟩ := QuarticEdge.extra ho hp hc hd
    exact ⟨L,m,ht,h₁,hm,by omega,h₂,hg⟩
  unfold excludes at hx
  push Not at hx
  obtain ⟨q,hq,hc⟩ := hx
  have ha := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr ho)
  have hq' : q<p := hq.trans_lt ((Nat.pow_le_pow_right hL (by omega)).trans_lt hs)
  obtain ⟨a,b,hf,_⟩ := Sieve.leastEdge ha hc
  obtain ⟨m,hm,hb,hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
  exact ⟨L,m,ht,h₁,hm,by omega,h₂,ofZeroCross hz⟩

lemma margin {m : ℕ} (hl : 10^24≤log L) (hd : 2*(2*d+2)≤10^9)
    (hp : 0<p) (hm : 0< m) (h₁ : p≤L^(2*(2*d+2))) (h₂ : m≤14*L^d)
    (he : (2*(2*d+2):ℕ)*log L≤log p+(2*(2*d+2):ℕ)) :
    4*log m+log p/10^9≤log p := by
  have ha : 0<L := by by_contra! h;rw [show L=0 by omega] at hl;norm_num at hl
  have hu := log_le_log (show 0<(m:ℝ) by positivity)
    (show (m:ℝ)≤14*(L:ℝ)^d by exact_mod_cast h₂)
  rw [log_mul (by positivity) (by positivity),log_pow] at hu
  have hi := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^(2*(2*d+2)) by exact_mod_cast h₁)
  rw [log_pow] at hi
  have hf : ((2*(2*d+2):ℕ):ℝ)≤10^9 := by exact_mod_cast hd
  have hj := mul_le_mul_of_nonneg_right hf (show 0≤log L by linarith)
  push_cast at hi he hf hj
  linarith only [hi,he,hf,hj,hl,hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<14)]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.LongSum

open Finset Real Weight Transfer RationalSum

variable {p L d r N : ℕ}

theorem saving [Fact p.Prime] (ho : p%8=7) (he : 10^35≤log p) :
    ∃ m : ℕ, 0< m ∧ 4*log m+log p/10^9≤log p ∧ Good (p*m) := by
  obtain ⟨L,m,hl,h₁,hm,h₂,ht,hg⟩ := result ho he
  exact ⟨m,hm,margin hl (by decide) (Fact.out : p.Prime).pos hm h₁ h₂ ht,hg⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) (he : 10^35≤log p) :
    4*log m+log p/10^9≤log p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega) he
  have hm := h.least.positive
  have hu := log_le_log (show 0<(m:ℝ) by positivity)
    (show (m:ℝ)≤k by exact_mod_cast h.least.least k hk hg)
  linarith

theorem fourth {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) (he : 10^35≤log p) :
    10^100*m^4<p := by
  have hm := h.least.positive
  have ht := hp.pos
  suffices 10^100*(m:ℝ)^4<p by exact_mod_cast this
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  norm_num
  linarith only [prime_bound h hp he,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

end FourSquareRefinement.LongSum

namespace FourSquareRefinement.Ratios

open Point Collision

variable {v u w : Point} {p m k j l d b c : ℤ}

structure Pair (p m k j l d b c : ℤ) (v u w : Point) : Prop where
  hp : 0<p
  hm : 0< m
  hk : 0<k
  nv : v.N=p*m
  nu : u.N=p*k
  qv : v.Q=p*j
  qu : u.Q=p*l
  dv : v.dot u=p*d
  bv : v.polar u=p*b
  tv : v.t^2≤v.N
  tu : u.t^2≤u.N
  rel : u=v.comb w c p

lemma of_comb (hp : 0<p) (hm : 0< m) (hk : 0<k)
    (nv : v.N=p*m) (nu : u.N=p*k) (qv : v.Q=p*j) (qu : u.Q=p*l)
    (tv : v.t^2≤v.N) (tu : u.t^2≤u.N) (rel : u=v.comb w c p) :
    ∃ d b, Pair p m k j l d b c v u w := by
  refine ⟨c*m+v.dot w,2*c*j+v.polar w,hp,hm,hk,nv,nu,qv,qu,?_,?_,tv,tu,rel⟩
  · rw [rel]
    simp only [dot,comb]
    unfold N at nv
    linear_combination c*nv
  · rw [rel]
    simp only [polar,comb]
    unfold Q at qv
    linear_combination 2*c*qv

def res (m k j l d b : ℤ) :=
  (m*l-k*j)^2-(m*b-2*d*j)*(2*d*l-k*b)

lemma pair_rel (h : Pair p m k j l d b c v u w) :
    m*c^2-2*d*c+k=p*w.N ∧ j*c^2-b*c+l=p*w.Q := by
  have e : v.comb u (-c) 1 = w.comb w p 0 := by
    rw [h.rel]
    simp only [comb,Point.mk.injEq]
    repeat' apply And.intro <;> try ring1
  have a := congrArg N e
  have z := congrArg Q e
  rw [norm_comb,norm_comb,h.nv,h.nu,h.dv] at a
  rw [cone_expand,cone_expand,h.qv,h.qu,h.bv] at z
  constructor <;> apply mul_left_cancel₀ h.hp.ne'
  · linear_combination a
  · linear_combination z

lemma res_dvd (h : Pair p m k j l d b c v u w) : p ∣ res m k j l d b := by
  obtain ⟨a,z⟩ := pair_rel h
  have h₁ : m*l-k*j=c*(m*b-2*d*j)+p*(m*w.Q-j*w.N) := by
    linear_combination m*z-j*a
  have h₂ : 2*d*l-k*b=c*(m*l-k*j)+p*((2*d-c*m)*w.Q+(c*j-b)*w.N) := by
    linear_combination (2*d-c*m)*z+(c*j-b)*a
  use (m*l-k*j)*(m*w.Q-j*w.N)-(m*b-2*d*j)*((2*d-c*m)*w.Q+(c*j-b)*w.N)
  unfold res
  linear_combination (m*l-k*j)*h₁-(m*b-2*d*j)*h₂

end FourSquareRefinement.Ratios

namespace FourSquareRefinement.Ratios

open Point Collision

variable {v u w : Point} {p m k j l d b c : ℤ}

lemma size (h : Pair p m k j l d b c v u w) :
    d^2≤ m*k ∧ b^2≤16*m*k ∧ j^2≤4*m^2 ∧ l^2≤4*k^2 := by
  have e := dot_square v u
  have f := polar_square h.tv h.tu
  have a := error_square h.tv
  have z := error_square h.tu
  rw [h.dv,h.nv,h.nu] at e
  rw [h.bv,h.nv,h.nu] at f
  rw [h.qv,h.nv] at a
  rw [h.qu,h.nu] at z
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ (pow_pos h.hp 2)
  · linear_combination e
  · linear_combination f
  · linear_combination a
  · linear_combination z

lemma res_bound (h : Pair p m k j l d b c v u w) : res m k j l d b ≤ 80*m^2*k^2 := by
  obtain ⟨hd,hb,hj,hl⟩ := size h
  have hr : (m*l-k*j)^2 ≤16*m^2*k^2 := by
    nlinarith only [sq_nonneg (m*l+k*j),mul_le_mul_of_nonneg_left hj (sq_nonneg k),
      mul_le_mul_of_nonneg_left hl (sq_nonneg m)]
  have hs : (m*b-2*d*j)^2≤64*m^3*k := by
    nlinarith only [sq_nonneg (m*b+2*d*j),mul_le_mul_of_nonneg_left hb (sq_nonneg m),
      mul_le_mul hd hj (sq_nonneg _) ((sq_nonneg d).trans hd)]
  have ht : (2*d*l-k*b)^2≤64*m*k^3 := by
    nlinarith only [sq_nonneg (k*b+2*d*l),mul_le_mul_of_nonneg_left hb (sq_nonneg k),
      mul_le_mul hd hl (sq_nonneg _) ((sq_nonneg d).trans hd)]
  have e : -((m*b-2*d*j)*(2*d*l-k*b))≤64*m^2*k^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linear_combination mul_le_mul hs ht (sq_nonneg _) ((sq_nonneg _).trans hs)
  unfold res
  linarith only [hr,e]

end FourSquareRefinement.Ratios

namespace FourSquareRefinement.Ratios

open Point Collision

variable {v u w : Point} {p m k j l d b c : ℤ}

lemma res_eq (h : Pair p m k j l d b c v u w) :
    (v.comb u (m*l-k*j) (-(m*b-2*d*j))).N=p*m*res m k j l d b ∧
    (v.comb u (m*l-k*j) (-(m*b-2*d*j))).Q=p*j*res m k j l d b := by
  rw [norm_comb,cone_expand,h.nv,h.nu,h.dv,h.qv,h.qu,h.bv,res]
  constructor <;> ring

lemma res_zero (h : Pair p m k j l d b c v u w) (hl : 80*m^2*k^2<p) :
    res m k j l d b = 0 := by
  have hpos := norm_nonneg (v.comb u (m*l-k*j) (-(m*b-2*d*j)))
  rw [(res_eq h).1] at hpos
  have hz := nonneg_of_mul_nonneg_right hpos (mul_pos h.hp h.hm)
  by_contra hh
  have : p≤res m k j l d b := Int.le_of_dvd (lt_of_le_of_ne hz (Ne.symm hh)) (res_dvd h)
  exact not_lt.mpr this ((res_bound h).trans_lt hl)

lemma rigid (h : Pair p m k j l d b c v u w) (hl : 80*m^2*k^2<p) :
    m*l=k*j ∧ m*b=2*d*j ∧ 2*d*l=k*b := by
  obtain ⟨e,z⟩ := res_eq h
  rw [res_zero h hl,mul_zero] at e z
  have hx := vanishing e z
  have he : v.comb v (m*l-k*j) 0 = u.comb u (m*b-2*d*j) 0 := by
    simp only [comb,Point.mk.injEq] at hx ⊢
    obtain ⟨a,b,c,d,e⟩ := hx
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hn := congrArg N he
  have hq := congrArg Q he
  simp only [norm_comb,cone_expand,h.nv,h.nu,h.qv,h.qu,mul_zero,zero_mul,add_zero,
    zero_pow (by decide : 2≠0)] at hn hq
  have hs : (m*l-k*j)^2*(m*l-k*j)=0 := by
    apply mul_left_cancel₀ h.hp.ne'
    linear_combination l*hn-k*hq
  have hr : m*l=k*j := sub_eq_zero.mp (by aesop)
  rw [hr,sub_self,zero_pow (by decide : 2≠0),zero_mul] at hn
  have hb : m*b=2*d*j := sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hn.symm).resolve_right (mul_pos h.hp h.hk).ne'))
  refine ⟨hr,hb,mul_left_cancel₀ h.hm.ne' ?_⟩
  linear_combination 2*d*hr-k*hb

end FourSquareRefinement.Ratios

namespace FourSquareRefinement.Ratios

open Point Collision

variable {v u w : Point} {p m k j l d b c : ℤ}

theorem span (h : Pair p m k j l d b c v u w)
    (hl : 80*m^2*k^2<p) (x y : ℤ) :
    m*(v.comb u x y).Q=j*(v.comb u x y).N := by
  obtain ⟨hr,hs,_⟩ := rigid h hl
  rw [cone_expand,norm_comb,h.nv,h.nu,h.qv,h.qu,h.dv,h.bv]
  linear_combination p*y^2*hr+p*x*y*hs

theorem uniform {P M : ℕ} (h : MinimalFailure P M) (hp : P.Prime)
    (hl : 10^35≤Real.log P)
    (hv : 0< v.N) (hu : 0< u.N)
    (nv : v.N≤(P:ℤ)*M) (nu : u.N≤(P:ℤ)*M)
    (dv : (P:ℤ) ∣ v.N) (qv : (P:ℤ) ∣ v.Q)
    (tv : v.t^2≤v.N) (tu : u.t^2≤u.N)
    (rel : u=v.comb w c P) (x y : ℤ) :
    v.N*(v.comb u x y).Q=v.Q*(v.comb u x y).N := by
  obtain ⟨m,hm⟩ := dv
  obtain ⟨j,hj⟩ := qv
  have du : (P:ℤ) ∣ u.N := by
    rw [rel,norm_comb,hm]
    use c^2*m+2*c*v.dot w+P*w.N
    ring
  have qu : (P:ℤ) ∣ u.Q := by
    rw [rel,cone_expand,hj]
    use c^2*j+c*v.polar w+P*w.Q
    ring
  obtain ⟨k,hk⟩ := du
  obtain ⟨l,hl'⟩ := qu
  have ht : 0<(P:ℤ) := by exact_mod_cast hp.pos
  have am := pos_of_mul_pos_right (hm ▸ hv : 0<(P:ℤ)*m) ht.le
  have ak := pos_of_mul_pos_right (hk ▸ hu : 0<(P:ℤ)*k) ht.le
  obtain ⟨d,b,e⟩ := of_comb ht am ak hm hk hj hl' tv tu rel
  have mb := le_of_mul_le_mul_left (hm ▸ nv : (P:ℤ)*m≤P*M) ht
  have kb := le_of_mul_le_mul_left (hk ▸ nu : (P:ℤ)*k≤P*M) ht
  have h₁ : 80*m^2*k^2<P := by
    calc
      _ ≤ 80*(M:ℤ)^2*M^2 := by gcongr
      _ = 80*(M:ℤ)^4 := by ring
      _ ≤ 10^100*(M:ℤ)^4 := by gcongr; norm_num
      _ < P := by exact_mod_cast LongSum.fourth h hp hl
  rw [hm,hj,mul_assoc,mul_assoc,span e h₁]

end FourSquareRefinement.Ratios

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma forced (hu : u.Q=0) (hv : v.Q=0) (ho : u.polar v=0)
    (pu : u.x*u.y<0) (pv : v.x*v.y<0) : 0< u.x*v.x*(u.dot v) := by
  have h₁ : 0< u.z*u.w := by unfold Q at hu; nlinarith
  have h₂ : 0< v.z*v.w := by unfold Q at hv; nlinarith
  have nz {x y : ℤ} (h : 0<x*y) : 0<x^2 := by
    exact sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')
  have h₃ := cone_comb hu hv ho v.z (-u.z)
  have h₄ := cone_comb hu hv ho v.w (-u.w)
  simp only [Q,comb] at h₃ h₄
  let r := u.x*v.y+u.y*v.x
  have hz : u.z*v.z*r<0 := by
    unfold r
    linear_combination -h₃ + mul_neg_of_pos_of_neg (nz h₂) pu +
      mul_neg_of_pos_of_neg (nz h₁) pv + sq_nonneg (v.z*u.t + -u.z*v.t)
  have hw : u.w*v.w*r<0 := by
    unfold r
    linear_combination -h₄ + mul_neg_of_pos_of_neg (nz (show 0< v.w*v.z by rw [mul_comm];exact h₂)) pu +
      mul_neg_of_pos_of_neg (nz (show 0< u.w*u.z by rw [mul_comm];exact h₁)) pv + sq_nonneg (v.w*u.t + -u.w*v.t)
  have hx : u.x*v.x*r<0 := by
    unfold r
    linear_combination mul_neg_of_pos_of_neg (nz (show 0< u.x*(-u.y) by simpa using pu)) pv +
      mul_neg_of_pos_of_neg (nz (show 0< v.x*(-v.y) by simpa using pv)) pu
  have pos {s : ℤ} (h : s*r<0) : 0< u.x*v.x*s := by
    apply pos_of_mul_pos_left (b:=r^2) _ (sq_nonneg r)
    linear_combination mul_pos_of_neg_of_neg hx h
  unfold Point.dot
  linear_combination pos hx + mul_pos_of_neg_of_neg pu pv + pos hz + pos hw

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma orient (hu : f.Contains u) (hv : f.Contains v)
    (hb : 0≤u.dot v) (ha : u.dot v<u.N) (hc : u.dot v<v.N) :
    0≤u.x*u.y ∨ 0≤v.x*v.y ∨
      (0< u.dot v ∧ 0≤(v.comb u 1 (-1)).x*(v.comb u 1 (-1)).y) := by
  by_cases pu : 0≤u.x*u.y
  · exact .inl pu
  by_cases pv : 0≤v.x*v.y
  · exact .inr (.inl pv)
  have neg {r s : Point} (hr : f.Contains r) (hs : f.Contains s)
      (pr : ¬0≤ r.x*r.y) (ps : ¬0≤ s.x*s.y) : 0< r.x*s.x*(r.dot s) :=
    forced (cone hr.choose_spec) (cone hs.choose_spec) (copolar hr hs)
      (lt_of_not_ge pr) (lt_of_not_ge ps)
  have he := neg hu hv pu pv
  have h := pos_of_mul_pos_left he hb
  have h' := pos_of_mul_pos_right he h.le
  refine .inr (.inr ⟨h',?_⟩)
  by_contra hdiff
  let z := v.comb u 1 (-1)
  have hz : f.Contains z := combine hv hu _ _
  have ua : u.dot z<0 := by
    simp only [z,comb,Point.dot];simp only [Point.dot,N] at ha
    linear_combination ha
  have va : 0< v.dot z := by
    simp only [z,comb,Point.dot];simp only [Point.dot,N] at hc
    linear_combination hc
  have a := neg_of_mul_pos_left (neg hu hz pu hdiff) ua.le
  have b := pos_of_mul_pos_left (neg hv hz pv hdiff) va.le
  have e := mul_neg_of_neg_of_pos a b
  nlinarith only [e,mul_nonneg h.le (sq_nonneg z.x)]

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

structure Frame (f : Spin) (n K a b c : ℤ) (u v : Point) : Prop where
  hu : f.Contains u
  hv : f.Contains v
  pos : 0<n
  det : a*c-b^2=K
  hk : 0<K
  nu : u.N=n*a
  nv : v.N=n*c
  mid : u.dot v=n*b

namespace Frame

variable (h : Frame f n K a b c u v)

include h

lemma first : 0<a := by
  have he : 0<a*c := by nlinarith [h.det,h.hk,sq_nonneg b]
  have hc := nonneg_of_mul_nonneg_right (h.nv ▸ Collision.norm_nonneg v : 0≤n*c) h.pos
  exact pos_of_mul_pos_left he hc

lemma change (k : ℤ) : Frame f n K (c-2*b*k+a*k^2) (b-a*k) a (v.comb u 1 (-k)) u := by
  refine ⟨combine h.hv h.hu _ _,h.hu,h.pos,by linear_combination h.det,h.hk,?_,h.nu,?_⟩
  · rw [norm_comb,symmDot v u,h.mid,h.nu,h.nv]
    ring
  · have : (v.comb u 1 (-k)).dot u=u.dot v-k*u.N := by
      simp only [comb,Point.dot,N];ring
    rw [this,h.mid,h.nu];ring

lemma swap : Frame f n K c b a v u :=
  ⟨h.hv,h.hu,h.pos,by rw [mul_comm,h.det],h.hk,h.nv,h.nu,by rw [symmDot,h.mid]⟩

lemma flip : Frame f n K a (-b) c u (v.comb v (-1) 0) := by
  refine ⟨h.hu,combine h.hv h.hv _ _,h.pos,by rw [neg_sq,h.det],h.hk,h.nu,?_,?_⟩
  · rw [norm_comb,h.nv];ring
  simp only [Point.dot,comb]
  have := h.mid
  unfold Point.dot at this
  linear_combination -this

omit h in
lemma reduce {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) : ∃ (a b c : ℤ) (u v : Point), Frame f n K a b c u v ∧ 0≤b ∧ 2*b≤a ∧ a≤c := by
  obtain ⟨k,hl,hr⟩ := center a b h.first
  have h' := h.change k
  rcases lt_or_ge (c-2*b*k+a*k^2) a with ht|ht
  · exact reduce h'
  rcases le_total 0 (b-a*k) with hp|hp
  · exact ⟨_,_,_,_,_,h'.swap,hp,hr,ht⟩
  exact ⟨_,_,_,_,_,h'.swap.flip,by omega,by omega,ht⟩
termination_by a.toNat
decreasing_by
  have := h.first
  omega

end Frame

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

def Cap (K a r : ℤ) := a≤r ∧ r≤K ∧ a*r≤2*K

lemma max_bound (ha : 0<a) (hd : a*c-b^2=K) (hb : 0≤b)
    (hr : 2*b≤a) (hc : a≤c) : Cap K a c ∧
      (0<b → Cap K a (a+c-2*b)) := by
  have e : a*(a+c-2*b)≤2*K := by
    nlinarith only [hd,mul_nonneg ha.le (sub_nonneg.mpr hc),
      mul_nonneg hb (show 0≤a-b by omega)]
  have e' : 0<b → a+c-2*b≤K := by
    intro h
    have h₁ := mul_le_mul (show b-1≤a-1 by omega) (show b-1≤c-1 by omega)
      (by omega : 0≤b-1) (by omega : 0≤a-1)
    nlinarith only [hd,h₁]
  refine ⟨⟨hc,?_,?_⟩,fun h => ⟨by omega,e' h,e⟩⟩
  · rcases eq_or_lt_of_le hb with h|h
    · subst b;nlinarith
    have := e' h
    omega
  · nlinarith only [e,mul_nonneg ha.le (sub_nonneg.mpr hr)]

lemma reduced_hit (h : Frame f n K a b c u v) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) :
    ∃ (r : ℤ) (w : Point), f.Contains w ∧ w.N=n*r ∧ 0≤w.x*w.y ∧ Cap K a r := by
  have hp := h.first
  obtain ⟨he,ht⟩ := max_bound hp h.det hb hr hc
  have h₁ : u.dot v<u.N := by
    rw [h.mid,h.nu]; exact mul_lt_mul_of_pos_left (by omega) h.pos
  have h₂ : u.dot v<v.N := by
    rw [h.mid,h.nv]; exact mul_lt_mul_of_pos_left (by omega) h.pos
  have h₃ : 0≤u.dot v := by rw [h.mid]; exact mul_nonneg h.pos.le hb
  rcases orient h.hu h.hv h₃ h₁ h₂ with hu|hv|⟨ho,hv⟩
  · exact ⟨a,u,h.hu,h.nu,hu,le_rfl,hc.trans he.2.1,
      (mul_le_mul_of_nonneg_left hc hp.le).trans he.2.2⟩
  · exact ⟨c,v,h.hv,h.nv,hv,he⟩
  rw [h.mid] at ho
  refine ⟨_,_,combine h.hv h.hu _ _,?_,hv,ht (pos_of_mul_pos_right ho h.pos.le)⟩
  rw [norm_comb,symmDot v u,h.mid,h.nu,h.nv]
  ring

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma take_line (h : Frame f n K a b c u v) {q r t : ℤ} (hq : 0<q)
    (he : a*r^2+2*b*r+c=q*t) :
    Frame f (q*n) K (a*q) (a*r+b) t (u.comb v q 0) (u.comb v r 1) := by
  refine ⟨combine h.hu h.hv _ _,combine h.hu h.hv _ _,mul_pos hq h.pos,
    by linear_combination h.det-a*he,h.hk,?_,?_,?_⟩
  · rw [norm_comb,h.nu];ring
  · rw [norm_comb,h.nu,h.nv,h.mid]
    linear_combination n*he
  rw [bilinear,h.nu,h.mid]
  ring

lemma root {q : ℕ} (hq : q.Prime) (hs : IsSquare (-(K:ZMod q)))
    (hd : a*c-b^2=K) (ha : ¬(q:ℤ) ∣ a) :
    ∃ r : ℤ, (q:ℤ) ∣ a*r^2+2*b*r+c := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : (a:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨s,hs⟩ := hs
  let r : ZMod q := (s-b)/a
  have hr : (a:ZMod q)*r+b=s := by
    dsimp [r];rw [mul_div_cancel₀ _ hn];ring
  refine ⟨r.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have he : (a:ZMod q)*c-b^2=K := by rw [← hd];push_cast;rfl
  apply mul_left_cancel₀ hn
  rw [← hr] at hs
  linear_combination he-hs

lemma step (h : Frame f n K a b c u v) {q : ℕ} (hq : q.Prime) (hs : IsSquare (-(K:ZMod q))) :
    ∃ a b c u v, Frame f (q*n) K a b c u v := by
  have hp : 0<(q:ℤ) := by exact_mod_cast hq.pos
  by_cases ha : (q:ℤ) ∣ a
  · obtain ⟨t,ht⟩ := ha
    exact ⟨_,_,_,_,_,take_line (r:=0) (t:=t) h.swap hp (by simpa using ht)⟩
  obtain ⟨r,t,ht⟩ := root hq hs h.det ha
  exact ⟨_,_,_,_,_,take_line h hp ht⟩

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v : Point} {n a b c K : ℤ}

variable {N₀ m : ℕ}

def Loc (N₀ : ℕ) (K : ℤ) :=
  ∀ p : ℕ, p.Prime → p ∣ N₀ → IsSquare (-(K:ZMod p))

theorem build (hn : 0<N₀) (hk : 0<f.K) (hs : Loc N₀ f.K) :
    ∃ a b c u v, Frame f N₀ f.K a b c u v := by
  induction N₀ using induction_on_primes with
  | zero => omega
  | one =>
    obtain ⟨u,v,hu,hv,hd⟩ := initialBasis f
    exact ⟨u.N,u.dot v,v.N,u,v,hu,hv,by simp,hd,hk,by simp,by simp,by simp⟩
  | prime_mul p m hp ih =>
    obtain ⟨a,b,c,u,v,h⟩ := ih (Nat.pos_of_mul_pos_left hn)
      (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
    rw [Nat.cast_mul]
    exact step h hp (hs p hp (dvd_mul_right _ _))

theorem vectors (hn : 0<N₀) (hk : 0<f.K) (hs : Loc N₀ f.K) :
    ∃ (a r : ℕ) (u v : Point), 0<a ∧ a≤r ∧ (r:ℤ)≤f.K ∧
      (a:ℤ)*r≤2*f.K ∧ 3*(a:ℤ)^2≤4*f.K ∧ f.Contains u ∧ f.Contains v ∧
      u.N=(N₀:ℤ)*a ∧ v.N=(N₀:ℤ)*r ∧ 0≤v.x*v.y ∧ Good (N₀*r) := by
  obtain ⟨_,_,_,_,_,g⟩ := build hn hk hs
  obtain ⟨a,b,c,u,v,h,hb,hr,hc⟩ := g.reduce
  obtain ⟨r,w,hw,hne,hxy,h₁,h₂,h₃⟩ := reduced_hit h hb hr hc
  have ha := h.first
  have ht : 3*a^2≤4*f.K := by
    nlinarith only [h.det,mul_nonneg ha.le (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤a+2*b by omega)]
  have hh : w.N=↑(N₀*r.toNat) := by rw [hne,Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  refine ⟨a.toNat,r.toNat,u,w,by omega,by omega,by omega,?_,?_,h.hu,hw,?_,?_,hxy,
    ofPoint (cone hw.choose_spec) hxy hh⟩
  all_goals simp only [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg (show 0≤r by omega)]
  all_goals first | assumption | exact h.nu

theorem bound (h : LeastMultiplier N₀ m) (hn : 0<N₀)
    (hk : 0<f.K) (hs : Loc N₀ f.K) : (m:ℤ)≤f.K := by
  obtain ⟨a,r,u,v,ha,hl,he,_,_,_,_,_,_,_,hg⟩ := vectors hn hk hs
  have := h.least r (ha.trans_le hl) hg
  omega

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

def best (a b c : ℤ) (u v : Point) : ℤ :=
  if 0≤u.x*u.y then a else if 0≤v.x*v.y then c else a+c-2*b

def InSpan (u v w : Point) := ∃ i j : ℤ, u.comb v i j=w

lemma lower_form (ha : 0<a) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c)
    (hi : i≠0) (hj : j≠0) : a+c-2*b≤a*i^2+2*b*i*j+c*j^2 := by
  have hi' := Int.add_one_le_of_lt (sq_pos_of_ne_zero hi)
  have hj' := Int.add_one_le_of_lt (sq_pos_of_ne_zero hj)
  linear_combination mul_le_mul_of_nonneg_left hi' (show 0≤a-b by omega) +
    mul_le_mul_of_nonneg_left hj' (show 0≤c-b by omega) +
    mul_nonneg hb (sq_nonneg (i+j))

lemma min_form (ha : 0<a) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) (ht : i≠0 ∨ j≠0)
    (hx : 0≤(u.comb v i j).x*(u.comb v i j).y) :
    best a b c u v≤a*i^2+2*b*i*j+c*j^2 := by
  by_cases hi : i=0
  · subst i
    have hj := ht.resolve_left (not_not.mpr rfl)
    have hz := sq_pos_of_ne_zero hj
    have hv : 0≤v.x*v.y := by
      apply nonneg_of_mul_nonneg_right (a:=j^2) _ hz
      simp only [comb] at hx
      linear_combination hx
    simp only [best,if_pos hv]
    split <;> nlinarith
  by_cases hj : j=0
  · subst j
    have hz := sq_pos_of_ne_zero hi
    have hu : 0≤u.x*u.y := by
      apply nonneg_of_mul_nonneg_right (a:=i^2) _ hz
      simp only [comb] at hx
      linear_combination hx
    simp only [best,if_pos hu]
    nlinarith
  have he := lower_form ha hb hr hc hi hj
  unfold best
  split_ifs <;> omega

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

def Optimal (n : ℤ) (u v : Point) (r : ℤ) :=
  0<r ∧ (∃ w, InSpan u v w ∧ 0≤w.x*w.y ∧ w.N=n*r) ∧
  ∀ w, InSpan u v w → 0≤w.x*w.y → 0<w.N → n*r≤w.N

lemma best_spec (h : Frame f n K a b c u v)
    (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) :
    Optimal n u v (best a b c u v) := by
  have ha := h.first
  refine ⟨by unfold best; split_ifs <;> omega,?_,?_⟩
  · unfold best
    split
    next hu => exact ⟨u,⟨1,0,by simp [comb]⟩,hu,h.nu⟩
    next hu =>
      split
      next hv => exact ⟨v,⟨0,1,by simp [comb]⟩,hv,h.nv⟩
      next hv =>
        have h₁ : u.dot v<u.N := by
          rw [h.mid,h.nu];exact mul_lt_mul_of_pos_left (by omega) h.pos
        have h₂ : u.dot v<v.N := by
          rw [h.mid,h.nv];exact mul_lt_mul_of_pos_left (by omega) h.pos
        have h₃ : 0≤u.dot v := by rw [h.mid];exact mul_nonneg h.pos.le hb
        have hl := ((orient h.hu h.hv h₃ h₁ h₂).resolve_left hu).resolve_left hv
        refine ⟨_,⟨-1,1,?_⟩,hl.2,?_⟩
        · simp only [comb];congr 1 <;> ring
        rw [norm_comb,symmDot v u,h.nu,h.nv,h.mid];ring
  rintro w ⟨i,j,rfl⟩ hx hn
  have ht : i≠0 ∨ j≠0 := by
    by_contra! e
    simp [norm_comb,e] at hn
  rw [norm_comb,h.nu,h.mid,h.nv]
  linear_combination mul_le_mul_of_nonneg_left (min_form ha hb hr hc ht hx) h.pos.le

lemma Optimal.transfer {s t : Point} {r : ℤ} (h : Optimal n u v r)
    (he : ∀ w, InSpan u v w ↔ InSpan s t w) : Optimal n s t r := by
  unfold Optimal at *
  simpa only [he] using h

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

lemma span_turn (u v : Point) (k : ℤ) (w : Point) :
    InSpan (v.comb u 1 (-k)) u w ↔ InSpan u v w := by
  constructor
  · rintro ⟨i,j,rfl⟩
    refine ⟨j-k*i,i,?_⟩
    simp only [comb];congr 1 <;> ring
  rintro ⟨i,j,rfl⟩
  refine ⟨j,i+k*j,?_⟩
  simp only [comb];congr 1 <;> ring

lemma span_swap (u v w : Point) : InSpan v u w ↔ InSpan u v w := by
  constructor <;> rintro ⟨i,j,rfl⟩ <;> refine ⟨j,i,?_⟩ <;>
    simp only [comb] <;> congr 1 <;> ring

lemma span_flip (u v w : Point) : InSpan u (v.comb v (-1) 0) w ↔ InSpan u v w := by
  constructor <;> rintro ⟨i,j,rfl⟩ <;> refine ⟨i,-j,?_⟩ <;>
    simp only [comb] <;> congr 1 <;> ring

def nearest (a b : ℤ) :=
  if 2*(b-a*(b/a))≤a then b/a else b/a+1

lemma centered (ha : 0<a) (b : ℤ) : -a≤2*(b-a*nearest a b) ∧ 2*(b-a*nearest a b)≤a := by
  have hh := Int.emod_add_mul_ediv b a
  have hl := Int.emod_nonneg b ha.ne'
  have hu := Int.emod_lt_of_pos b ha
  unfold nearest
  split
  · omega
  rw [mul_add,mul_one];omega

def compute (a b c : ℤ) (u v : Point) : ℤ :=
  let k := nearest a b
  let r := v.comb u 1 (-k)
  let e := b-a*k
  let t := c-2*b*k+a*k^2
  if _h : 0<a ∧ t<a then compute t e a r u
  else if 0≤e then best a e t u r else best a (-e) t u (r.comb r (-1) 0)
termination_by a.toNat
decreasing_by
  simp only [t,k] at _h
  omega

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

theorem compute_spec {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) :
    Optimal n u v (compute a b c u v) := by
  rw [compute]
  have hz := h.change (nearest a b)
  have ha := h.first
  obtain ⟨hl,hr⟩ := centered ha b
  split
  next h₁ => exact (compute_spec hz).transfer (span_turn u v _)
  next h₁ =>
    have hc : a≤c-2*b*nearest a b+a*nearest a b^2 := by omega
    have ht := hz.swap
    have he : ∀ w, InSpan u (v.comb u 1 (-(nearest a b))) w ↔ InSpan u v w :=
      fun w => (span_swap _ _ w).trans (span_turn _ _ _ w)
    split
    next h₂ => exact (best_spec ht h₂ hr hc).transfer he
    next h₂ =>
      exact (best_spec ht.flip (by omega) (by omega) hc).transfer fun w =>
        (span_flip _ _ w).trans (he w)
termination_by a.toNat
decreasing_by omega

lemma Optimal.valid {r : ℤ} (h : Frame f n K a b c u v) (hh : Optimal n u v r)
    {N₀ : ℕ} (he : n=N₀) : 0<r.toNat ∧ Good (N₀*r.toNat) := by
  obtain ⟨hr,⟨w,⟨i,j,rfl⟩,hx,hn⟩,_⟩ := hh
  refine ⟨by omega,ofPoint (cone (combine h.hu h.hv i j).choose_spec) hx ?_⟩
  rw [hn,he,Nat.cast_mul,Int.toNat_of_nonneg hr.le]

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia

variable {A B C d e h m : ℤ}

lemma class_root {E Y t : ℤ} (hd : 0<d) (hc : IsCoprime Y e)
    (he : d*e*m=F (d*E) B C (h*Y+e*t) (d*Y)) :
    d*e ∣ F (d*E) B C h d := by
  have hn : e*m = Y^2*(E*h^2+2*B*h+C*d)+e*(E*t*(2*h*Y+e*t)+2*B*t*Y) := by
    apply mul_left_cancel₀ hd.ne'
    unfold F at he
    linear_combination he
  have hr : e ∣ E*h^2+2*B*h+C*d := by
    apply (hc.symm.pow_right (n:=2)).dvd_of_dvd_mul_left
    exact ⟨m-(E*t*(2*h*Y+e*t)+2*B*t*Y),by linear_combination -hn⟩
  obtain ⟨k,hk⟩ := hr
  exact ⟨k,by unfold F; linear_combination d*hk⟩

lemma class_of (hn : 0<n) (hc : IsCoprime i j) (he : n*m=F A B C i j) :
    ∃ d e h Y t : ℤ, Class n A B C d e h ∧ j=d*Y ∧ i=h*Y+e*t := by
  obtain ⟨d,e,Y,hd,he',hn',hY,hc'⟩ := gcdSplit j n hn
  have hca : IsCoprime d i := by
    obtain ⟨s,t,ht⟩ := hc
    exact ⟨t*Y,s,by rw [hY] at ht; linear_combination ht⟩
  have hdA : d ∣ A := by
    apply (hca.pow_right (n:=2)).dvd_of_dvd_mul_left
    refine ⟨e*m-2*B*i*Y-C*d*Y^2,?_⟩
    rw [hn',hY] at he
    unfold F at he
    linear_combination -he
  obtain ⟨h,hl,hu,t,ht⟩ := Cornacchia.residue he' hc' i
  refine ⟨d,e,h,Y,t,⟨hd,he',hn',hdA,hl,hu,?_⟩,hY,ht⟩
  obtain ⟨E,hE⟩ := hdA
  rw [hE,hn',hY,ht] at he
  rw [hE,hn']
  exact class_root hd hc' he

def value (n : ℤ) (u v : Point) (d e h : ℤ) :=
  compute (e*(u.N/d)) ((u.N/d)*h+u.dot v) (F u.N (u.dot v) v.N h d/n)
    (u.comb v e 0) (u.comb v h d)

lemma span_class {Y t : ℤ} (hj : j=d*Y) (hi : i=h*Y+e*t) (hw : u.comb v i j=w) :
    InSpan (u.comb v e 0) (u.comb v h d) w := by
  refine ⟨t,Y,?_⟩
  rw [← hw,hi,hj]
  simp only [comb]
  congr 1 <;> ring

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia

variable {A B C d e h m : ℤ}

lemma class_frame (hf : f.Fixed u v)
    (hs : Class n u.N (u.dot v) v.N d e h) (hk : 0< u.N*v.N-(u.dot v)^2) :
    Frame f n (u.N*v.N-(u.dot v)^2)
      (e*(u.N/d)) ((u.N/d)*h+u.dot v) (F u.N (u.dot v) v.N h d/n)
      (u.comb v e 0) (u.comb v h d) := by
  have ht : 0<n := by rw [hs.prod];exact mul_pos hs.hd hs.hN
  have hm := Int.mul_ediv_cancel' hs.divisor
  have hn := Int.mul_ediv_cancel' hs.root
  have hx : d*(u.N/d)=u.N := by exact hm
  have hy : n*(F u.N (u.dot v) v.N h d/n)=F u.N (u.dot v) v.N h d := by exact hn
  refine ⟨combine hf.full.1 hf.full.2.1 _ _,combine hf.full.1 hf.full.2.1 _ _,ht,?_,hk,?_,?_,?_⟩
  · generalize u.N/d = g at hx ⊢
    generalize F u.N (u.dot v) v.N h d/n = t at hy ⊢
    rw [hs.prod] at hy
    unfold F at hy
    apply mul_left_cancel₀ (pow_ne_zero 2 hs.hd.ne')
    linear_combination d*g*hy+(d^2*v.N-d*g*h^2)*hx
  · rw [norm_comb,hs.prod]
    linear_combination -e^2*hx
  · rw [norm_comb,hy];unfold F;ring
  rw [bilinear,hs.prod]
  linear_combination -e*h*hx

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia

variable {A B C d e h m : ℤ}

lemma value_spec (hk : 0<f.K) (hf : f.Fixed u v)
    (hs : Class n u.N (u.dot v) v.N d e h) :
    Optimal n (u.comb v e 0) (u.comb v h d) (value n u v d e h) := by
  have := hf.det
  exact compute_spec (class_frame hf hs (by omega))

variable {N₀ M : ℕ}

lemma value_good (hk : 0<f.K) (hf : f.Fixed u v)
    (hs : Class N₀ u.N (u.dot v) v.N d e h) :
    0<(value N₀ u v d e h).toNat ∧ Good (N₀*(value N₀ u v d e h).toNat) := by
  have := hf.det
  exact (value_spec hk hf hs).valid (class_frame hf hs (by omega)) rfl

lemma value_le (hn : 0<N₀) (hm : 0<M) (hk : 0<f.K) (hf : f.Fixed u v)
    (hw : f.Contains w) (hx : 0≤w.x*w.y) (he : w.N=(N₀:ℤ)*M)
    (hc : ∀ i j, u.comb v i j=w → IsCoprime i j) :
    ∃ d e h, Class N₀ u.N (u.dot v) v.N d e h ∧ value N₀ u v d e h≤M := by
  obtain ⟨i,j,hij⟩ := hf.full.2.2.2 w hw
  have ht : (N₀:ℤ)*M=F u.N (u.dot v) v.N i j := by
    rw [← he,← hij,norm_comb];unfold F;ring
  obtain ⟨d,e,h,Y,t,hs,hj,hi⟩ := class_of (by positivity) (hc i j hij) ht
  have hu := (value_spec hk hf hs).2.2 w (span_class hj hi hij) hx (by rw [he];positivity)
  rw [he] at hu
  exact ⟨d,e,h,hs,le_of_mul_le_mul_left hu (by positivity)⟩

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia

variable {A B C d e h m : ℤ}

variable {N₀ M : ℕ}

lemma least_primitive (hm : LeastMultiplier N₀ M) (hs : Squarefree N₀)
    (hc : N₀.Coprime M) (hw : w.Q=0) (hx : 0≤w.x*w.y) (he : w.N=(N₀:ℤ)*M) :
    ∀ i j, u.comb v i j=w → IsCoprime i j := by
  rintro i j rfl
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hn
  have hq'' : (q:ℤ) ∣ Int.gcd i j := by exact_mod_cast hq'
  obtain ⟨s,rfl⟩ := dvd_trans hq'' (Int.gcd_dvd_left i j)
  obtain ⟨t,rfl⟩ := dvd_trans hq'' (Int.gcd_dvd_right (q*s) j)
  let z := u.comb v s t
  have hp : 0<(q:ℤ) := by exact_mod_cast hq.pos
  apply FourSquareRefinement.primitive hm hs hc hq z.x z.y z.z z.w (u.comb v (q*s) (q*t)).t
  · rw [Nat.cast_mul,← he]
    simp only [z,comb,N]
    ring
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hp 2)
    simp only [z,comb] at hx ⊢
    linear_combination hx
  simp only [z,Q,comb] at hw ⊢
  linear_combination hw

def Score (N₀ M : ℕ) :=
  ∃ f : Spin, Tight (N₀*M) f ∧ ∀ u v, f.Fixed u v →
    ∃ d e h, Class N₀ u.N (u.dot v) v.N d e h ∧ value N₀ u v d e h=M

lemma Score.good (h : Score N₀ M) : Good (N₀*M) := by
  obtain ⟨f,hf,ht⟩ := h
  obtain ⟨u,v,hv⟩ := fixedExists (Kpos hf.pos)
  obtain ⟨d,e,h,hs,he⟩ := ht u v hv
  have hh := (value_good (Kpos hf.pos) hv hs).2
  simpa only [he,Int.toNat_natCast] using hh

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia

variable {A B C d e h m : ℤ}

variable {N₀ M : ℕ}

theorem least_score (hm : LeastMultiplier N₀ M) (hs : Squarefree N₀) (hc : N₀.Coprime M) :
    Score N₀ M := by
  have ht := hm.positive
  have hn : 0<N₀ := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨f,hf,w,hw,hx,he⟩ := tightOfGood (mul_pos hn ht) hm.rep
  rw [Nat.cast_mul] at he
  refine ⟨f,hf,fun u v hv => ?_⟩
  obtain ⟨d,e,h,hl,hr⟩ := value_le hn ht (Kpos hf.pos) hv hw hx he
    (least_primitive hm hs hc (cone hw.choose_spec) hx he)
  obtain ⟨ha,hb⟩ := value_good (Kpos hf.pos) hv hl
  have := hm.least _ ha hb
  exact ⟨d,e,h,hl,by omega⟩

theorem exact_iff (hs : Squarefree N₀) : Good N₀ ↔ Score N₀ 1 := by
  constructor
  · intro hg
    have hm : LeastMultiplier N₀ 1 := ⟨by decide,by simpa,fun _ ha _ => ha⟩
    exact least_score hm hs (Nat.coprime_one_right _)
  intro h
  simpa using h.good

theorem failure (h : MinimalFailure N₀ M) :
    ¬Score N₀ 1 ∧ (Score N₀ M ∨ M=N₀.minFac) ∧
    (∀ f : Spin, 0<f.K → Loc N₀ f.K → (M:ℤ)≤f.K) := by
  have hs := h.residual.sf
  refine ⟨(exact_iff hs).not.mp h.failure,?_,fun _ hk ht =>
    bound h.least (Nat.pos_of_ne_zero hs.ne_zero) hk ht⟩
  rcases h.coprime with hc|hc
  · exact .inl (least_score h.least hs hc)
  exact .inr hc.1

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

lemma preserve {a b c : ℤ} {u v : Point} (h : Frame f n K a b c u v) :
    ∃ (a b c : ℤ) (s t : Point), Frame f n K a b c s t ∧ 0≤b ∧ 2*b≤a ∧ a≤c ∧
      ∀ w, InSpan s t w → InSpan u v w := by
  obtain ⟨k,hl,hr⟩ := center a b h.first
  have h' := h.change k
  have he := span_turn u v k
  rcases lt_or_ge (c-2*b*k+a*k^2) a with ht|ht
  · obtain ⟨a',b',c',s,t,hs,hb,hr,hc,hz⟩ := preserve h'
    exact ⟨_,_,_,_,_,hs,hb,hr,hc,fun w hw => (he w).mp (hz w hw)⟩
  rcases le_total 0 (b-a*k) with hp|hp
  · exact ⟨_,_,_,_,_,h'.swap,hp,hr,ht,fun w hw => (he w).mp ((span_swap _ _ w).mpr hw)⟩
  exact ⟨_,_,_,_,_,h'.swap.flip,by omega,by omega,ht,fun w hw =>
    (he w).mp ((span_swap _ _ w).mpr ((span_flip _ _ w).mp hw))⟩
termination_by a.toNat
decreasing_by
  have := h.first
  omega

variable {N₀ M : ℕ}

lemma first_vec (hm : LeastMultiplier N₀ M) (h : Frame f N₀ K a b c u v) :
    ∃ (t : ℤ) (w : Point), InSpan u v w ∧ w.N=(N₀:ℤ)*t ∧ 0<t ∧ 3*t^2≤4*K ∧
      t*M≤2*K ∧ (0≤w.x*w.y → (M:ℤ)≤t) := by
  have low (t : ℤ) (w : Point) (hw : f.Contains w) (ht : w.N=(N₀:ℤ)*t)
      (hp : 0<t) (hx : 0≤w.x*w.y) : (M:ℤ)≤t := by
    have hi : Good (N₀*t.toNat) :=
      ofPoint (cone hw.choose_spec) hx (by rw [ht,Nat.cast_mul,Int.toNat_of_nonneg hp.le])
    have := hm.least t.toNat (by omega) hi
    omega
  obtain ⟨x,y,z,s,t,g,hb,hr,hc,he⟩ := preserve h
  obtain ⟨r,w,hw,hne,hxy,h₁,h₂,h₃⟩ := reduced_hit g hb hr hc
  have hp := g.first
  refine ⟨x,s,he s ⟨1,0,by simp [comb]⟩,g.nu,hp,?_,?_,low x s g.hu g.nu hp⟩
  · nlinarith only [g.det,mul_nonneg hp.le (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤x+2*y by omega)]
  exact (mul_le_mul_of_nonneg_left (low r w hw hne (hp.trans_le h₁) hxy) hp.le).trans h₃

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma line_param [NeZero N₀] (hc : IsCoprime A (N₀:ℤ)) (hs : s^2=-(K:ZMod N₀))
    (h : A*C-B^2=K) :
    ∃ r t : ℤ, ((A*r+B:ℤ):ZMod N₀)=s ∧ A*r^2+2*B*r+C=(N₀:ℤ)*t := by
  have hcop := hc.symm
  obtain ⟨x,y,he⟩ := hc
  have hv := congrArg (fun z : ℤ => (z:ZMod N₀)) he
  push_cast at hv
  simp only [ZMod.natCast_self,mul_zero,add_zero] at hv
  let z := (s-B)*x
  have hz : (A:ZMod N₀)*z+B=s := by
    unfold z
    linear_combination (s-B)*hv
  have hr : ((A*(z.val:ℤ)+B:ℤ):ZMod N₀)=s := by
    push_cast
    rw [ZMod.natCast_zmod_val,hz]
  refine ⟨z.val,?_⟩
  have hd : (N₀:ℤ) ∣ A*(A*(z.val:ℤ)^2+2*B*z.val+C) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show A*(A*(z.val:ℤ)^2+2*B*z.val+C)=(A*(z.val:ℤ)+B)^2+K by linear_combination h]
    rw [Int.cast_add,Int.cast_pow,hr,hs,neg_add_cancel]
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_left hd
  exact ⟨t,hr,ht⟩

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

structure Pick (N₀ M : ℕ) (K : ℤ) (u v : Point) (s : ZMod N₀) (i j a : ℤ) : Prop where
  pos : 0<a
  small : 3*a^2≤4*K
  bound : a*M≤2*K
  norm : (u.comb v i j).N=(N₀:ℤ)*a
  line : ((u.N*i+u.dot v*j:ℤ):ZMod N₀)=s*j
  low : 0≤(u.comb v i j).x*(u.comb v i j).y → (M:ℤ)≤a

theorem choose_root (hm : LeastMultiplier N₀ M) (hn : 0<N₀) (hu : f.Contains u)
    (hv : f.Contains v) (hk : 0<K) (hd : u.N*v.N-(u.dot v)^2=K)
    (hc : IsCoprime u.N (N₀:ℤ)) (hs : s^2=-(K:ZMod N₀)) :
    ∃ i j a, Pick N₀ M K u v s i j a := by
  have : NeZero N₀ := ⟨hn.ne'⟩
  obtain ⟨r,t,hr,he⟩ := line_param hc hs hd
  have h : Frame f 1 K u.N (u.dot v) v.N u v :=
    ⟨hu,hv,by decide,hd,hk,by simp,by simp,by simp⟩
  have ht := take_line h (show 0<(N₀:ℤ) by positivity) he
  rw [mul_one] at ht
  obtain ⟨a,w,⟨x,y,hxy⟩,hw,ha,h₁,h₂,h₃⟩ := first_vec hm ht
  have hq : u.comb v (N₀*x+r*y) y=w := by
    rw [← hxy]
    simp only [comb];congr 1 <;> ring
  refine ⟨N₀*x+r*y,y,a,ha,h₁,h₂,by rw [hq,hw],?_,?_⟩
  · rw [show u.N*((N₀:ℤ)*x+r*y)+u.dot v*y =
        N₀*(u.N*x)+(u.N*r+u.dot v)*y by ring,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,hr]
    simp
  rw [hq];exact h₃

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

def axis (u v : Point) := v.comb u u.N (-(u.dot v))

def along (u v : Point) (i j : ℤ) := u.N*i+u.dot v*j

lemma negative (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y) (hp : 0< u.N)
    (h : (u.comb v i j).x*(u.comb v i j).y<0) :
    along u v i j*j*(u.x*(axis u v).y+u.y*(axis u v).x)<0 := by
  have he := mul_neg_of_pos_of_neg (pow_pos hp 2) h
  have ht := mul_nonneg (sq_nonneg (along u v i j)) hu
  have hr := mul_nonneg (sq_nonneg j) hv
  simp only [along,axis,comb] at he ht hr ⊢
  linear_combination he+ht+hr

lemma successful {x y : ℤ} (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y) (hp : 0< u.N)
    (hs : along u v i j*y+along u v x y*j=0) :
    0≤(u.comb v i j).x*(u.comb v i j).y ∨ 0≤(u.comb v x y).x*(u.comb v x y).y := by
  by_contra! he
  let T := u.x*(axis u v).y+u.y*(axis u v).x
  have hi := negative hu hv hp he.1
  have hx := negative hu hv hp he.2
  have hl := mul_pos_of_neg_of_neg hi hx
  have hr : 0<(along u v i j*y*T)*(along u v x y*j*T) := by
    unfold T
    linear_combination hl
  have hh : along u v x y*j*T = -(along u v i j*y*T) := by linear_combination T*hs
  rw [hh,mul_neg,← sq] at hr
  exact not_lt.mpr (sq_nonneg _) (neg_pos.mp hr)

lemma along_norm (hd : u.N*v.N-(u.dot v)^2=K) (i j : ℤ) :
    u.N*(u.comb v i j).N=(along u v i j)^2+K*j^2 := by
  rw [norm_comb];unfold along
  linear_combination j^2*hd

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma composition {x y z w a b : ℤ} (hn : 0<n) (hk : 0<K)
    (hx : A*(n*a)=x^2+K*z^2) (hy : A*(n*b)=y^2+K*w^2)
    (hd : n ∣ x*w+y*z) (hne : x*w+y*z≠0) : K≤A^2*a*b := by
  have h₁ : n^2≤(x*w+y*z)^2 := Int.le_of_dvd (sq_pos_of_ne_zero hne) (pow_dvd_pow_of_dvd hd _)
  have h₂ : (x*y-K*z*w)^2+K*(x*w+y*z)^2=A^2*a*b*n^2 := by
    linear_combination -(y^2+K*w^2)*hx-A*(n*a)*hy
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  rw [← h₂]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left h₁ hk.le)

lemma opposite {x y a b : ℤ} (hn : 0<N₀) (hk : 0<K)
    (hd : u.N*v.N-(u.dot v)^2=K)
    (hp : 0< u.N) (hu : 0≤u.x*u.y) (hv : 0≤(axis u v).x*(axis u v).y)
    (h : Pick N₀ M K u v s i j a) (g : Pick N₀ M K u v (-s) x y b) :
    (M:ℤ)≤a ∨ (M:ℤ)≤b ∨ K≤u.N^2*a*b := by
  by_cases he : along u v i j*y+along u v x y*j=0
  · exact (successful hu hv hp he).imp h.low (fun h' => Or.inl (g.low h'))
  have hh : (N₀:ℤ) ∣ along u v i j*y+along u v x y*j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold along
    rw [Int.cast_add,Int.cast_mul,h.line,Int.cast_mul,g.line]
    ring
  have hx := along_norm hd i j
  have hy := along_norm hd x y
  rw [h.norm] at hx
  rw [g.norm] at hy
  exact .inr (.inr (composition (by exact_mod_cast hn) hk hx hy hh he))

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma pair_bound {m : ℤ} (hm : 0< m) (hk : 0<K) (hu : 0<A)
    (ha : 0<a) (hb : 0<b)
    (hs : 3*a^2≤4*K) (ht : 3*b^2≤4*K)
    (hl : a*m≤2*K) (hr : b*m≤2*K)
    (he : m≤a ∨ m≤b ∨ K≤A^2*a*b) : m^2≤4*A^2*K := by
  have hi := mul_le_mul_of_nonneg_right (show 1≤A^2 from sq_pos_of_ne_zero hu.ne') hk.le
  rcases he with h|h|h
  · nlinarith
  · nlinarith
  have h₁ := mul_le_mul hl hr (mul_pos hb hm).le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg A)
  apply le_of_mul_le_mul_left _ hk
  linear_combination h₂ + mul_le_mul_of_nonneg_right h (sq_nonneg m)

theorem paired_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀) (hu : f.Contains u)
    (hv : f.Contains v) (hk : 0<K) (hd : u.N*v.N-(u.dot v)^2=K)
    (hc : IsCoprime u.N (N₀:ℤ)) (hs : IsSquare (-(K:ZMod N₀)))
    (h₁ : 0≤u.x*u.y) (h₂ : 0≤(axis u v).x*(axis u v).y) :
    (M:ℤ)^2≤4*u.N^2*K := by
  obtain ⟨s,hs⟩ := hs
  rw [← sq] at hs
  obtain ⟨i,j,a,h⟩ := choose_root hm hn hu hv hk hd hc hs.symm
  obtain ⟨x,y,b,g⟩ := choose_root hm hn hu hv hk hd hc (show (-s)^2=_ by rw [neg_sq,← hs])
  have hp := pos_of_mul_pos_left (show 0< u.N*v.N by
    nlinarith [sq_nonneg (u.dot v)]) (Collision.norm_nonneg v)
  exact pair_bound (by exact_mod_cast hm.positive) hk hp h.pos g.pos h.small g.small h.bound
    g.bound (opposite hn hk hd hp h₁ h₂ h g)

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

lemma anchor {d t w z : ℤ} (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hy : 2*b*w+a*z=0) (ht : c*z+2*d*w=t^2)
    (hk : 0<K) (hd : (a*d-b*c)^2+(a^2+b^2)*(z^2+w^2)=K)
    (hc : IsCoprime (a^2+b^2) (N₀:ℤ)) (hs : IsSquare (-(K:ZMod N₀))) :
    (M:ℤ)^2≤4*(a^2+b^2)^2*K := by
  let P : Point := ⟨a,0,b,0,0⟩
  let R : Point := ⟨c,z,d,w,t⟩
  have hp : P.Q=0 := by simp [Q,P]
  have hr : R.Q=0 := sub_eq_zero.mpr (by simpa [P,R] using ht)
  have ho : P.polar R=0 := by
    simp only [P,R,polar];linear_combination hy
  have he : P.N*R.N-(P.dot R)^2=K := by
    simp only [P,R,N,Point.dot];linear_combination hd
  obtain ⟨f,_,i,j,_,hi,hj⟩ := Clifford.common hp hr ho (show 0<P.delta R by rwa [delta,he])
  have h₁ : P.N=a^2+b^2 := by simp [P,N]
  have h₂ : 0≤(axis P R).x*(axis P R).y := by
    have hxy : (axis P R).x*(axis P R).y=(a^2+b^2)*b^2*t^2 := by
      simp only [axis,P,R,comb,N,Point.dot]
      linear_combination (a^2+b^2)*b^2*ht-(a^2+b^2)*b*d*hy
    rw [hxy];positivity
  rw [← h₁] at hc ⊢
  exact paired_bound hm hn (show f.Contains P from ⟨i,hi⟩) ⟨j,hj⟩ hk he hc hs (by simp [P]) h₂

end FourSquareRefinement.Oriented

namespace FourSquareRefinement.Oriented

open Point Spin

variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

variable {N₀ M : ℕ} {s : ZMod N₀} {A B C r : ℤ}

def quartic (r x y : ℤ) := x^4+(4*r^2+1)*(r^2+1)*y^4

theorem quartic_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hc : IsCoprime (4*r^2+1) (N₀:ℤ)) {x y : ℤ} (hk : 0<quartic r x y)
    (hs : IsSquare (-(quartic r x y:ZMod N₀))) :
    (M:ℤ)^2≤4*(4*r^2+1)^2*quartic r x y := by
  rw [show 4*r^2+1=(2*r)^2+1^2 by ring] at hc ⊢
  exact anchor (a:=2*r) (b:=1) (c:=-(x^2)) (d:=0) (z:=-(y^2)) (w:=r*y^2)
    (t:=x*y) hm hn (by ring) (by ring) hk (by unfold quartic;ring) hc hs

theorem ten_bound (hm : LeastMultiplier N₀ M) (hn : 0<N₀)
    (hc : IsCoprime 5 (N₀:ℤ)) {x y : ℤ} (hk : 0<x^4+10*y^4)
    (hs : IsSquare (-((x^4+10*y^4:ℤ):ZMod N₀))) :
    (M:ℤ)^2≤100*(x^4+10*y^4) := by
  have he : quartic 1 x y=x^4+10*y^4 := by unfold quartic;ring
  rw [← he] at hk hs ⊢
  exact quartic_bound hm hn (by norm_num;exact hc) hk hs

theorem ten_square (h : MinimalFailure N₀ M) (hp : N₀.Prime)
    (x y : ℤ) (hk : 100*(x^4+10*y^4)<(M:ℤ)^2) :
    IsSquare (((x^4+10*y^4:ℤ):ZMod N₀)) := by
  have : Fact N₀.Prime := ⟨hp⟩
  have hn := h.large
  have hc : IsCoprime (5:ℤ) (N₀:ℤ) := by
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0<5) (show 5<N₀ by omega))
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_eq_natAbs_gcd_natAbs];simpa using hc.symm.gcd_eq_one)
  by_contra hf
  have ht : 0<x^4+10*y^4 := by
    have hl : 0≤x^4+10*y^4 := by positivity
    exact lt_of_le_of_ne hl fun h₀ => hf (by rw [← h₀,Int.cast_zero];exact IsSquare.zero)
  have he : ¬IsSquare (-1:ZMod N₀) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    have := h.residual.prime_case hp;omega
  exact (not_le.mpr hk) (ten_bound h.least hp.pos hc ht ((Fractions.sqSign he _).resolve_left hf))

end FourSquareRefinement.Oriented
