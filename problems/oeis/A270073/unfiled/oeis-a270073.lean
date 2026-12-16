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

namespace ExtraFilter
def oddFive (p : ℕ) : Bool := p%5==2 || p%5==3
def badFive (p : ℕ) := p≠2 ∧ p%5≠0 ∧ ((p%4==3) != oddFive p)=true
def badTen (p : ℕ) := p≠2 ∧ p%5≠0 ∧ ((p%8==5 || p%8==7) != oddFive p)=true

lemma five_iff (p : ℕ) : ¬IsSquare (p:ZMod 5) ↔ oddFive p=true := by
  rw [← ZMod.natCast_mod p 5]
  unfold oddFive
  have he : ∀ x : Fin 5, (¬ ∃ y : ZMod 5, (x.val:ZMod 5)=y*y) ↔
      (x.val==2 || x.val==3)=true := by decide
  exact he ⟨_,Nat.mod_lt p (by decide)⟩

lemma needed {p : ℕ} [Fact p.Prime] {s : ℤ} (hp : p≠2)
    (h : ¬IsSquare (((s*5:ℤ):ZMod p))) :
    (¬IsSquare (s:ZMod p) ↔ IsSquare (p:ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := (legendreSym.eq_neg_one_iff p (a:=s*5)).mpr h
  have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) hp
  rw [legendreSym.mul] at he
  rw [← legendreSym.eq_neg_one_iff,hr,← not_iff_not, ← legendreSym.eq_neg_one_iff']
  have hn : (s:ZMod p)≠0 := by
    intro hz
    rw [(legendreSym.eq_zero_iff p _).mpr hz] at he
    simp at he
  norm_num
  rcases legendreSym.eq_one_or_neg_one p hn with e|e <;> rw [e] at he ⊢ <;> simp_all
end ExtraFilter

namespace ExtraFilter
lemma at_five {p : ℕ} (hp : p.Prime) (h : ¬IsSquare (-5:ZMod p)) : badFive p := by
  have ht : p≠2 := by rintro rfl;exact h ⟨1,by decide⟩
  have h₅ : p%5≠0 := by
    intro hu
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hu) with h'|h'
    · omega
    subst p; exact h ⟨0,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs := needed (s:=-1) ht (by norm_num;exact h)
  push_cast at hs
  rw [ZMod.exists_sq_eq_neg_one_iff] at hs
  refine ⟨ht,h₅,?_⟩
  have := five_iff p
  simp only [bne_iff_ne]
  cases he : oddFive p <;> simp [he] at this ⊢ <;> tauto

lemma at_ten {p : ℕ} (hp : p.Prime) (h : ¬IsSquare (-10:ZMod p)) : badTen p := by
  have ht : p≠2 := by rintro rfl;exact h ⟨0,by decide⟩
  have h₅ : p%5≠0 := by
    intro hu
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hu) with h'|h'
    · omega
    subst p; exact h ⟨0,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs := needed (s:=-2) ht (by norm_num;exact h)
  push_cast at hs
  rw [ZMod.exists_sq_eq_neg_two_iff ht] at hs
  refine ⟨ht,h₅,?_⟩
  have hv := five_iff p
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr ht
  have hh : (p%8=5 ∨ p%8=7) ↔ IsSquare (p:ZMod 5) := by rw [← hs];omega
  simp only [bne_iff_ne]
  cases he : oddFive p <;> simp [he] at hv ⊢ <;> tauto
end ExtraFilter

namespace ExtraFilter
def productFive := 27568542768838332288257231254104881517990969798902989325772067760303669248032007291734842418421142327
def productTen := 33257021837606286037150957796630019569352164615673681413247368101302918265010216495746050301310224287

instance (p : ℕ) : Decidable (badFive p) := by unfold badFive; infer_instance
instance (p : ℕ) : Decidable (badTen p) := by unfold badTen; infer_instance

def keep (n : ℕ) : Bool :=
  passes n &&
  ((n%5 !=1 && n%5 !=4) || n.gcd productFive != 1 || decide (badFive (bigFactor n))) &&
  (!oddFive n || n.gcd productTen != 1 || decide (badTen (bigFactor n)))

lemma keep_of {n : ℕ} (hn : n≤200000) (h : Residual n) : keep n = true := by
  have hs := passesOf hn h.sf h.negOne h.negTwo
  have hp := Nat.pos_of_ne_zero h.sf.ne_zero
  simp only [keep,hs,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,
    true_and]
  constructor
  · by_cases hv : n%5=1 ∨ n%5=4
    · obtain ⟨q,hq,hd,hv⟩ := h.negFive (by
        rw [← ZMod.natCast_mod n 5]
        rcases hv with hv|hv <;> simp [hv])
      rcases lt_or_ge 447 q with hl|hl
      · exact .inr (by rw [largeFactor hn hp hq hd hl];exact at_five hq hv)
      have hh : ∀ i : Fin 448, possiblePrime i.val → badFive i.val → i.val ∣ productFive :=
        by decide +kernel
      exact .inl (.inr (fun he => hq.not_dvd_one
        (he ▸ Nat.dvd_gcd hd (hh ⟨q,by omega⟩ (possibleOfPrime hq) (at_five hq hv)))))
    exact .inl (.inl (by omega))
  cases he : oddFive n with
  | false => exact .inl (.inl rfl)
  | true =>
    obtain ⟨q,hq,hd,hv⟩ := h.negTen ((five_iff n).mpr he)
    rcases lt_or_ge 447 q with hl|hl
    · exact .inr (by rw [largeFactor hn hp hq hd hl];exact at_ten hq hv)
    have hh : ∀ i : Fin 448, possiblePrime i.val → badTen i.val → i.val ∣ productTen :=
      by decide +kernel
    exact .inl (.inr (fun he => hq.not_dvd_one
      (he ▸ Nat.dvd_gcd hd (hh ⟨q,by omega⟩ (possibleOfPrime hq) (at_ten hq hv)))))
end ExtraFilter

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
  (0x35fee9000000c77e8eb8aa9e57e6b55d1cd30000000000000000000000007fba4d000000bbacf747554e79a4ea2be5f10000000000000000000000007e937b000000b8ed535f7795cfe2aa47ac5a0000000000000000000000007cdee9000000b9779adf3c5538afba453d6a0000000000000000000000006edfc90000000000000000002386051c1a03000000000000000000000000fed25b0000000000000000003239e586c73c000000000000000000000000fed6c9000000000000000000058e080c51e80000000000000000000000006edfc900000000000000000032773c961b23000000000000000000000000000000000000000000b0cf2111c9e09250230000000000000000000000000000000f6158a26e081d6c14892190cb404200000000000000000000000000000000000000000011c8e5f209ec90084c0000000000000000000000000000006161410d01e8e142064b40a6da2c32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc9b5b000000000000000000000000000000000000000000000000000000fc96ed000000000000000000000000000000000000000000000000000000fdbb4900000000000000000000000000000000000000000000000000000027fb5b000000000000000000000000000000000000000000000000000000b7f25b000000000000000000967f2385cb0c000000000000000000000000b49fdb0000000000000000002050d8e28047000000000000000000000000b5b27f00000000000000000070cb258e7f2100000000000000000000000026dfdb000000000000000000a07e18205043000000000000000000000000000000f36b269f48a13065b09720a341c512000000000000000000000000000000000000000000201907804158003e2800000000000000000000000000000096c59418cc278dc8a6f36092d328500000000000000000000000000000000000000000001c3604824005a01e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (6*(20*key8 n t+i)))%64

def key5 (n t : ℕ) := n%5*5+t%5

def count5 (n t : ℕ) : ℕ :=
  (0x842105421088210844108420a94a528 >>> (5*key5 n t))%32

def lookup5 (n t i : ℕ) : ℕ :=
  (0x1bd4d48ab100000000005624c3086f0000000000c29f210d860000000000aa62f129a300000000000000f50c02000000000045b0d81a2e000000000094ee93b17500000000006497799d3500000000006a30eb44d0432d1bccf07087253dab0000000000438cdc42d1000000000049e576557300000000004dcf35b25500000000007610685a2da4107b3b019d52b314970000000000c4894285860000000000224b10d2ad0000000000a148d4c6a10000000000610b2c1a8100000000000001421420000000000cacaf301d690000000011362d06b90000000000106991676011000000000964ea75dc12000000000008e8f51482 >>> (5*(16*key5 n t+i)))%32

def blockCount (n : ℕ) : ℕ :=
  (0xf3aebae78e38e37db6db5d75d74d34cf3cb2cb1befbadb6db6db6db2baebae9a69a279a69a69a69648e38e38a28a07df7de79e75d75d75c6db6586186175d75d65555544d34924514504103cd34d34d30c2ca2492482081c61451440c3081 >>> (6*(n/1600)))%64

def blockPair (n h : ℕ) : ℕ :=
  (0xa5b2b1b096a487a395a2a186a07794938576929190847583668274818065737264557170635462616053445251435042334140323130222120111000 >>> (8*(h%blockCount n)))%256

def tagT (n r : ℕ) : ℕ :=
  (0x40180520080740280420080940180620080840280320000040680120080c40240420080340680820080a40240420000020220420080620220420080c20220420080820220420000000000000000000000000000000000000000000000080000080780d40181b40980b40381380581540181140980f40300040480320080540280120080c40480820080a40280620000020040420280a20040620280c200404202808200406202000000000000000000000000000000000000000000000800 >>> (12*(n%8*16+r%16)))%4096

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
  | k+1, r => if ExtraFilter.keep (s+k)
      then verify (s+k) r && checkPart s k (nextCode (s+k) r)
      else checkPart s k r

def Filtered (s k : ℕ) : Prop := ∀ n, s ≤ n → n < s+k → ExtraFilter.keep n = true → Good n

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
         (checked 0 781 0x4ab0c7cdc8a21e478fa4664f63bda740366cb7a1080027c90aca9c8deede9e262dfb276a00b51e36c99153326f526f037ede104bb74bcbe6456547b76416b5a11765e818e9d5c4fbead754f956c0e8265f1908f46d7fa635cc56f89808534c0471e2e7ae76d5aa7735a84c6e590adf670edfa811e10969f187fee5b6c66b09062acbadfaf0cd49b0de80e9d12a5d90bd3a4492e17427bbda6f38b0e28575ec1d9e5e7712e96e248b3c8f31262cad72a4dea59a58505b0e9125256b (by decide +kernel))
         (checked 781 781 0x1c3bd262a8f152d38d308f818907f0981e19f7b99f01940bb6a624a5af437d6778c1ed610ef00c7b871d3788a806b0f1f53ffa78747feb31e9d9e182cb5446ae06de197080fec745b169c18ef8c77e45b9d6e635ba10e6bbd81dbe073506ab55bb8190688a5da6b252160d4ae946130f168b62d603d026cf9e75b1dac36f75c91d31517b032a0718940f99c4e4d20f762fabe73070c4e8377daa1304d67e23f3762723ce310640ecde8caabf2b830f6330031889ecf7352083ccd53f697298c0b8c28d8a94657707a648c76ebab25278601ac46ac68191ba37fd758b00b942ed0f449d052984 (by decide +kernel)))
        (merge
         (checked 1562 781 0x4856c95470aa2ad980e2784e6ff98de19ab7bdf0102ad6fe0ed535edc2ccd7b127448f1023d27d300ab25ec8f1703c43997834e33b8b32cddde51cf65fe928549088508a9412566212bef8c015ab0c7fe24e2e9a7ce2eff54b9cf198bdc260bfb64c8796487262c81313e07bdb3ae1c7d38f917df0ae971ac6b0755a641f38c822568baa6c6056919f18e195ff82454358aff6f98ef4b42b3109d843f5e2616ce56f4c253351840f7ce960c3b994ab9f9364cfa04b6f3c0f6aebf021462f85ec2b2c9907d3b554510c8766b0201645473158310eb9fea5aa78c3796d62da3ea74b468f680d5ecc9914ee23c1f824577848871026cacef939cc594249c18861af (by decide +kernel))
         (checked 2343 782 0x3b2b19ccb0818d247b5bdb59304fff391b77cfe8fcfbfa6d7ecccc14a4dc1869cedb18545f51cef69cdf69baf75c0c1592b6d884ca2fa3cf61e6e7e79596896ba1bd2460c81dc65e6da28cf5b5922f2af403045d7bbc98ed3d13412567928d5a60583a8206962b7e92efe244a4403cfc56782f60ac7b79ca06a5196925578daaec723578e38dfc88a650195768a5c8ef427f88d967cedcc63c6f698fec5b928e8ea41c29cb6dd7f7c650934beff64422e86c326127a8a8af9e47f0f31e35195c47d025b8e57493058c6bf8fb7b70e69f5193fb9f6d1e0d7bbf5ec96c1bd02dec48b1d107ec051715cee758b8b984e6e6c6f5a05219fe37a5c796e784b1987a847e2687eb972e6d4a1a9b5fcc9c2f2 (by decide +kernel))))
       (merge
        (merge
         (checked 3125 781 0x523f43453778b2a96adc4f9652f396a5fdeb8accc88f169a24b9b7dd1866cc0dfc46e042c0971f58444715ba188f326536308132cbfda3b450004fa5ccb2ac828f990a0e5e196d795a899091e0eacb40d5e506275d9f0329dc6b93a3571f549108deef831cab082bc59d9172321edcb08907af42d26838c0096370f921a716fbedbb488622ec882502c4340b3eb21934036cbc3e78bf3dcab1a94643869f5a6d9a97b629f7737406afd0f6ec8ab098852e68982014b23f8802a286d36a315729de66f1ecba84eafcec8cbdf94e348c3306aa58502fd80b23281df4014e2f5945abef707d5a2e0f39f9a28aa4a5d8373d83c9e19c8e16f0520b8112a0e48b37b604a77072629e34f9995f35f86eca (by decide +kernel))
         (checked 3906 781 0x1fe96b073ac95f23705dbed3e82225f5f4b37c8dbe7b3c9e716cd83908ebe4842070894ebe740ca1018294eab91bb52dbf95b34bf39a187e5731d6b9bba55368381ecd4cddc18eafe5189ac6eeefa7d6ea077d6a5f1e69ce0b2410b5c0a62eab30567b862731dbf7e313fbd8580c587dcf0c78e4e1c521be72a801f77cc2f0c950654f95015e3452deb350fa9c87412c61b6f8ccf3de0fc42969641a656a87ebca87382f681c2a8e2839737f72be3b03a1d045616d8e9198d2253bfe8ac60137e3c4423ef820d7ae930203e6fcc62b4b605c218a94d10c345d48a32a00587417d5f63032b8883963a1a86647e2e79d0f849c0cc7089a33fdd53a39fe2b33853742532615aec34e67d288ac318d356d817ee35115c50efbbcc3a951d8d7f0f54a0f00440ab5 (by decide +kernel)))
        (merge
         (checked 4687 781 0x9d176b0dc0b0687bd7fa271e37a0ef480fe572aac2f99554577b6dba644ed68fb5a9799f66bcdc43646ec85290364bab63aea7bcb8c778c1fd45e9436efee60852cfd1973f608346e2668dc94855c0c8cb34b5553405a5e86a1b3d9f9f169f95409e91bbb983ca1ee6252d39756ad11f1ea856d46b8a106a10d9c4740f83151d55fb047fb2989a5eb858e2e15feb9aa2c17c5b4d3729202175d14e1f08ad8927034f097b1747c505fe4dda63e1202e769ec16a1f1937c6331e253f277c57bd60309f2044005d53bc5ea0ae97677000d7913c7f632d5c80640a48cbed8d3e2f9bbaf32405d0a356c7ca242bd5e5e09f845e5a960a18e7dbbf2e7bdf5b73b3ca6f9899fb21ee1e31dcf023b3891963d14965828d32d21cafa766b854c0ec5b4a6664f64 (by decide +kernel))
         (checked 5468 782 0x4e53326c18fc1e4518e372cb841e80e3357ec1f0eff4e7710ce0df5393591398031c21af749b5ffafda492e5d397248bb6af7c75f36fa2617b1ccaf3530950a146f1609f1083fd0631f850f68515636e00074557dac1113f621ace06cf077dc139fe059fa9b532ead9a06cea9944a1424230a33506c9b78388eb5928aaf11e3d9656fcffe9d241e3d3c152005ba813932457ac79285359e70a118553d9e278002d64deb4f73058691efd92aed79525c936c20c82c48ef8509edfe278efd97c20fab61e52f7d2d04558663163da4535caa53aa8879fa278e7b4e09b3e59a5a28e9d25ee9f559153d2c4de6fe7570022df6efc7d75db1f78c0eaff9254b5b63b365c121b9377f362e18e5427abef8ada275e619184687bbdb9be843d809b455538ced50e50e4a458c6 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 6250 781 0x2dabefde113eccdbf2f7003544741ef98c064c20c40445c051c6d0173b78d47aa66301dd6ed678da6ac43d630122f999589c12c41bc4a83feeadf17c8eecc110bbaf8bcac8b576ff424bdfb5c60d59881ccbd550839f0478c9f3b58d0ecc35f715ef1d9eb22b3271593b0ea602e5d6164a55f059d5b347840f97cec57baa052abd171c23b27b5a22fa1de9c8cfe9bbfdd33d49733aa54a4e6a579eadf51c4ba888c4f9b5c6d311ae112fbbd5f3aa3a3b6256ce439ae09853188b57d27f4b6cd3c6096f8fcdf6a5a8935d903a6d61d4cfc2157fa5e5227c919a7d2443869e86ae69c73ca9c5f0e4a68b1a85a464a0b88a0fb07864734e7b83bc0041e2eca14df73f15405c810b86cdcc979904daa693d793079a2b9b7c58cd8245c9c2ca7a184302e5c3088851795e9e37e78fe1a009bbd473ad11bc7aefeebf6ce73ae5d0 (by decide +kernel))
         (checked 7031 781 0x86a9e7aec71235a4795499c2e7ea87b621f61d2b1223d224afca27cc2a7cf55f0360f4a3bcedf2cff4c407acdefb8753623ce94b12659f4ca7d5aa47f6a28984932ca823676237fe888d9c1e9624680e4f91d2615983a884427263aeff398fcb8c4b27cc13999fe441e9cb094d74a1f8db709f5b5d4178ea67eb28bedb78adc3464f7b8e7828480b5b998f303c824c19ff29c86e6620f6acfa106993168c446e429811437d37a704b5876f81289aa0d4bd53259bf66255479d19db38403c0591b37cc4281835ba836c993c3f83159e960a246ed0bc6ef8550c795df875db49bd8b609da93ab4206c7793905b408200baeac607850457ed0d159e391b78eb0b0bf680d3f88ea84829d683b5d4b5b9cdf5cf539d5c1bbbf3f6771abaacaa783a7f7f51a17da734d1c38a (by decide +kernel)))
        (merge
         (checked 7812 781 0xb218aa30443fdb4d41679a1bfb93869d7596030e37ce1a8c97b292b3cb0d1c870769d6505f3834735a557cc7fc5791b0a395b2518d5c3c1e24cd73ff9675b3b70bb98f2669f6f9dcbca764a51826d2c8b3201dcfd98ce12f702ad897fd917ea618b0da645fe9b98d19e03646dc06db34ec5b7ce45aed1899c0d8c5d3f9d57def99738121c87c88d37f781b40cad14663bb8d58d3ba94632d4c4c8f079026f6f0e49377c88364302e862f16bd9d93948780e9445efa9f43957e82155a162c5587032a1ae91026dbeb6271e1803ca8088cf436d85683461ea0f998a680e2f7c337e626517765a035d2947120c15c92fee6ce29786dc2da37f0e00a2e547c34e6c53d4d2e63909cbb2d441ceb5b1bae5f6e0f9bc070e3b4084c9f0b70eb2be4a1bc81f182e8df8fe5ac3eb772bb600ab3486e3b0872c934869683ae87029973582b67da5 (by decide +kernel))
         (checked 8593 782 0x1e580d7b2782b881d253ca3c936d0f9a684ff93d49323cfead9e3921e71a33f4f376a8af991c0f8da6611620d28de5221b7e427e2d25eb4ecb62b503f2b8c3d1c129c445bb74071edc0e0c004bae29ee516f1bdb90f974e9e27c531c766b11a825388280c4117b9b9e655fc2a0494cfa578f7493669b98340b3daef5924ed6be0e906c610d374bb291f672e8d336576c519ad2bbd306596ed9d69d12ad7270e10d8d7bb886deb6e54ed67aaea77c3684423cbbbb56c060056338ff4a6150f5cb1ea4aec7a0d8246e85031f5a87188b30dd9492c2842c3531f8d04c9ed75944b93120792cb98730667d865dc43502c3d5a24c5d8e7b4e94dd6957463aeadfa10b14ee69c9ad2167cacdadb7da0e74cb84d386579856a8f3434e75fdf819ebc2fa057ba77214280bdf9be2a59577fe84f8010d4ed7dcd16ab97bfb015c926fd22741c7bf915 (by decide +kernel))))
       (merge
        (merge
         (checked 9375 781 0x13d04ccc6ea226da0f63754cfe68ce2c584f7ec5fd47043aece07a4a11caa5e5137a9ebf16cc56ee8436265d7c915b55ab8772d1f1a0bb395f6cc19e08c4d0c2718680075233aaf98ec76208030e488e697ee65d449406f094f6597555cae061b97a979652b9bd0f26d80cee97649a4088834c243ab73f709bed4501aa335e795971d6bdc3baa4b13efe90358ce647e7db089d05e55cbe348836e4530b4aecd5b688f1c5556f14b2332e3114cae83d496c44de89711cad0c2aab0a416093eaceb0ea684d529428079bdceb2e38ca582656ac165e323236a18a995bac053921c2c40ce08a05d30594cf32840dd3df0e7ffb580859bc2c19d1e19fc3f8b68fc95ff1c268a9d1119d9d416bc401bbf9758d99ad6ac365fe8d0773dcd8dc88b2531744ef20891aa53324ff1d25cbc16d81ab6cb2d21cd5c1df65926326b16f696b3970d1df0be76c395885e (by decide +kernel))
         (checked 10156 781 0x1bdb05c4a868fc49ed51e8e946308b974ec764984d309729c0b71d2b6d89b6a3b4010621c62477ee4acf6bcac190ea60cde41f786373fc66cf65daebb344aaa7cc445609acf4c017e4a8c2f575b4bfaa47c2291272a35ba03e61732e8cd50991445a6bb125b25861f3f68a5883d693c783ab6672a8e7c9434529f2f07d2edacb6d80e332a1a83fea7bef3297c57e3d0dfd8d237ee76eab765af1d6931e3b29b3f7698b8ff89391840df8f3de98d71829aeb13eec01c2ee9436d0ac2859629d9cbd5290dd6cd181b87e16421fbcec26c42a60f0f1d532db54a40f926663a52ac3bd29fc87c6803d8402bda01b6a9c2184fca076389b90423581196d8c72ef504090bec1acc9ab04b2748f43443b3e626efedca5aec084e16a97ad35fca161adfb05cf842595facccea74981de10e7574d20d506a785bf589740 (by decide +kernel)))
        (merge
         (checked 10937 781 0x64a3f234eed0343e0c3caa647aec5a84e265e15ac7fbb1b3683416392a323eee55422b94082b918c728026af35fd0ce031be33579092e5cf367073b66217f33d2d4999a53078b4a3ba4b9b2121c7598752b60a9c99e73073083d7c4a5cbec4720bb9aef24e7c3a32cad1555ef1a5144b76bb6045ec93558981755f8f58a7edbea605c080af4575fae6053ce0b286094c7af3b05281e76c0a067cbd199318fca7db361b1fd2294ff645b864fe7c8d5ec760c981ded0c3b3cdd00d9162e7e36183a414ab9a0285d9309b95d8cdfd9e222e64f08b2fac0a6b81615100ed73679338163737ade10b625a5f2c66fe4c6f02e653401de5097360ac422c009f0cb10fc7d5bf7c84baa57190dd63b1c4fe5e61cef73acea94cabd53ebc825f742bf9d03dc96a3638d91300efdb707bbb5225f2e38c1b814b791c4a3a1ad6289add8ee0e3841fbdc (by decide +kernel))
         (checked 11718 782 0x3581e4a7c820a0600fd19b315624b5fbe319a90e4e75ea7a005eadb162d321b1ed52ab39503379dddf98719e634342372360817443fb7892f0abf55343ac7c86ae1add296c591430c741503f9b5c2aab1e4640d8f7161196a68d645dfa045bd25fc695ba7f1db4fa486f96028fee19f2e9d8d5b62c92f46d89e06c0d5bafc64f7322fa155e342e6088832640b36fe4034a51f0eaf0cafbd387f9cf9792090326ae2f2e1d24de593294d2d255984f6c3e76dfc049c1627ec628f747b2c0d6688ca461b8a3ecedfddb3ec2d7d24f2fbeb12ad96c13c71dd24fb31fd2af6263f7246681ce3ed8e16e251a2cbcdbc397639c3b61ffe01c73ba3d539d615fe87581a5adda66c3d42583337dd01f6ec3336dd1664f5bbee259ce629b2f6c0367dce282a928425b32388449a9acc13d46c4ab7a2adbc604bed72b70e8eae2c6ffb21dea8c713b2 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 12500 781 0xdf531ac3f607b18ce9badb162042af9bd90c4d8952180af014171ae7587e917439ec992445e4803a172c40aab2a9d50d943b74d9a6488796b096bee221e23d7cd74a18d538cccea433eecbbbce0e01ba3c42dcad11f0f075fc450ef260c8490dc319a26536659012afa62fdf264b527f9dc5bc684bb417c10dd152ce5ab60ef622eabac21928e1dbc4522b5b584621b9ce245c5447f9edf1ba49ff1f514346aae2eea9a02d87da380cb26f2ab097c7b3974a6b9c32b9083650d1ed46c635b1b47ef6be397de0e37924da75abca0173f6b5bef8dd8688e42768f6f812bbd0575f4c08dfdd14bce4efb2074b4678f2142dfe81b8ef0da23b5ace1ea8ebfbf991b16f9f95ec0db02382c800fb08d0583679ce9a5caea5289ff0255ba346f0417bf82ba9d6b98a9edccf3dbcafacb6652176977f5264b4c610d3290499ffabbc9342abc77a (by decide +kernel))
         (checked 13281 781 0x79da02503000724ae0537074978fbc8dcd0a409350d530864352bc4faf4ae1f8ae137409a5576cba0f226af88e0f111ee738e1520abe2a717b750ecb394a8de5d3f984b3d900fbeeb4d3f057b2419287c0c3c19430dd831a2f15eb17ea1b9c5c5d8f0ae8cf559da2c84ccac6cecde7e1cca5700212e761dde11ecc5233a8b63ff1e71f2e05e3523a0ed7817e95dce0085d88581cf731e4a6e4e1c1816dba2e6fb4c48df4fa0200eabba8775f00507ad398eed723233fed5d74777ea6244293ddffd92b642c5f5df3c76dec069a7c5286abe423999ceff237ca7426cb3c0e5f1908f6f2366fbda9927306535eb102f7d6394eb2f9ab314be1fa592d375ec4d4f44c0f15b2cd3c3752bd658e88519b29e11f1e2882a681728dce23548a2e398dca5763d42c62da5e3f803c9b5c8de76db72f1b8b11590f0720dca1463177cd6fd0d4e4c101de84ada254dd6830123 (by decide +kernel)))
        (merge
         (checked 14062 781 0xee11d3c5c0abd97560f0d49869e31902cd6fd0287ec6cb898e7bd851ad868c892c8a448d5f090c8bdad8a81d4341651fb8378c71ab6b157f0403f5c3ed9989ac8c9628c82f2871e6bcbf1e127622d18a760a96874c3721de74b70b73e3a70d303cec2a90d75052d1a986efdd99902c355ba8864f04085c8ab5095194dd5e935302d3b819884090ce312c889276747960c29e1eed2e4342fca695d6cedf0b7b9537304a3e5d7fe97828c6a612d757766f126e0e462e915695b451782de87f6c86e224b40500c49f1c2a1ea1ce7c345c0ca27feb96f92716473d748934cc6907fed7c6a9f8b82b4276cd8e3c9a7a4932c7b40a0eae3d5792466b3a673128876386d321fd5db4f4265691ebbf547ebfb8002f17de5bb286e5dc3b6d1b262b6f25c7fd2b59fcd864e01b7f11046a0c431860007a4f50aa7c64de1fb03b1185f20dec344659a9c931a6c0bf862ac1c0513b7e9f1d0fe51f718777ea497 (by decide +kernel))
         (checked 14843 782 0x4a361426a027ba79227b98ce247072c4d1682ce0ae9c97298c171117b303adeb300b41c2932f64ff506843ccc20dd131a416e6c2308950d75177c88aa04fa1ccecb423c6045203acfb4531e4d525e583e235aba2ed7ff0b643fbec50cb563b6c7b435a002fb51ae6a1a855e89a927b4b23b26b9579c622cda9aec81e64f8d57b3cedff0a2743c1c237407d562addc43bccb95773a6978e702dde6cdfe948896f467d809cd9d8e19dc2b0cd362cb80ec96c88ce8c87c807a56019aa10b9568168b2d22527b98761301c1894f093fc33ed201837df9e9696bb3c5e28c8552cbe6d63eec91e39aee8400ee0a2a29831881d1d33eaded9e4a5d2abd1fa7e9a3ee20f7d40a05528cfc7a6f4960eb04395815171025458212ca7324a93d2b3a7c51e70078b1d9a4423c0c03a716e4d502d8dbfb1b3d3d1b9cbbd32ade3abbc341d8453a8e2d4c883d87d44114bde0da0fcc095b70428a2fb4501 (by decide +kernel))))
       (merge
        (merge
         (checked 15625 781 0x2e53821d5430be60e27acefcb2497199e4466b0126a16239753a4caf3f2aa922812c355ef39bbef4484e7c07820ca9be204dc4983a89517303732ac6fe81b2db17aadd2d9b14bdb3d046e6ed25eeb68f609788999edb20423241d5da09927c12a75dd24c3aed8543fcb7e0ff743bb74c00317011b3a8f0ef88432e91ed11d5e90ef220737102f1ddfe599a9596c08182b458430ac138a0f14e9b456063ead3cd2792b3b58d55006d5b41e3cd1e28c115240616334617892d87557a53aac09ff606d851fd0f120630e1ecd0c51309f55cd8dfc14e6bb9922e46052f1392139713770d2b62ccf23583921e76daedbe4ae93223e2ffa8705b07a54a40f18bdf1667a0bc5f60c68165f8cb8d1d2096b89347d34c626b4047265c6f542d20717449dd6aed6a53067c39e760865675cf3bb0239f02680c035b7ddfb7c61ff30bea555ae8f5aefb115510188ada17618b1bef36f784f243d8fabc4c911bbd1053e2e6d6b49b99f (by decide +kernel))
         (checked 16406 781 0x226a8b202ba931675258f6eeb20ea8ef5eddeaf7c1cad8a0ba5ec8fe4641c7012642ef7b89e887b8aa25abd7f32bd13fc8f14d282bafdd2459534ca23f59408aa76f8a5a91988cf446e6fe5adb0a20ae0ce52033bc7c8dceee084c502d883efad27467fa30980942961b9c193920e5e94e75e4104285d60b909873e7e509248bda158355420056d44cb4876915f9b0a1da49a11a02eb7f86fd5c4a248785ee0d0e7aab19a93a04cd1de07055141e9b3e55a5caafeca02c710c21bc6f25b6645c755c4b65d35bebfbda701e1c86cd1ea7710123f3b714e4e0459a63421685d7897cf555f442c11ff3d425fb897f50e125a7ea5b356c5da42d35e2a18267a02d8dfcff74fcc4ef9e39afe41ae5e13d3b79b477afa0fec0f428bff250666fe083508bfc152c6728ab636dff2d2acbfac6b13b1966bce0ecf2fbf96f952023e5d4f207227cb9af9520037c90faa78295bfdd2b9bbbe06d20071 (by decide +kernel)))
        (merge
         (checked 17187 781 0x151088d19215839ef68509725f1273409c42fe6ed46aa83c916806b7bc57d936c3d1620664f76500e90d6392546021509b5e42574607557855b745b1a38a68580489cc198a02094d340ac3e304cce21c4cf7fec290e3d53b2490141d993f7320e154da33f0a902d2db081a21388f364e613f1453d59f984edcc4ce7bb0e1abe28204aac01968bcb88d626881e4959f4ce457660cf1b95e8b0df4d0e4d3028973e148e19fe415efee7b7e2963983a9e152dbbc93abd91d6c77f466ad9884e69078b9ce4844d6451b5b5dad5bb7cb8df0bf8be5804dfc0f33480f936be9c902dd89cb3c16762303adac1c00c15ad4844ae2f3e26c69d52b85d34044c774ae2d73e346e331096c40a760bf57b7ac708ee5ffa8af0e7fd9ae681a1f2a15530540ca32909b95352fd0b597a81a3f011e73badd1be15851503b148299f4e68521e3370cdb4fc3b9d537f201e226e606581fe8a238a9ea0c635e1bd6193 (by decide +kernel))
         (checked 17968 782 0xc2bbca25b8f1cd728da4ec181bf473a7e131507f77cac28e6f284f699389cd082ea56f84e72d1fcd642f41f2cb69e17b18060eb499ac10d22cb60723443238ac387f1f183bec24f6a12ba7cbd54656f39a8c766cf56bfff71602b431cc7998ea2e2edecb220cdeda4b8d2690e8dff34c4e5e4db5d5dc80e2a48ac644d3c534ec76687e3d8d95c1b86ea952718b8d18eed7888f86d195453b4d0f16fa4dea28ee64dbabf4cf4a5bca2b9935c6cfdffecc43d56ff75a7cc03489599d581887e507bf0af5f66bdfa648e58bd149dbf4a7b61d147fb7a9bf1be4a9d208fe09eaee8aaea1551f15dd3ddc930016a54d2f3a73aed9301ce882e0af6f02d8177a778435ed855645b0df52304439e20ad14e225ea00c91e0a04da768ced2705585bbad123e91c657b492377e135d5a1ad91edc21536f51ae6738dcdda2e0ef06da2d69034598679293e889b6fe142e32c3bcd4dc9a4fca8f302a4020006148aaa65e8e88818918e91bfd1987f5 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 18750 781 0x11582e75a2e7a77519511828ec479e0ef0a3a22442b69d06420172298656a9ad1fb85e2f1aaf992836f1bb2c3aec5dc8800016522766661d191e5d58e7b3c9ccdc28c16b5bf95fe2f8f874b8a9cc3c5a9e211079c22a3265a505a519bc515d3e1cd89ffea0251b78b787dc266b07dcb4c7555b5e429fe881ea7369c14d7eb5ffd76229d8d66fa2e2e37d112452218bce4b8da5009eb4b0d1b2caa1d2c41b0d385dc119e8bf8a6bef1716af76dfbcb0924850c70b0b28f05d3da79e64e4f04a67e8924fd19ee7dc1bca4ac153eebbb4bf6c62a7ff3b3085724b16bdceeaea14accc305c2c9f7bdbca8621c0b47b7e8c741edded65058a5efc96b89ecdce5f39e370256a143464e0a94b070e3a8c4295e9b0a23958c060b982455b21ff44ba1d4fc72ab07710619e880eacdb9330c8e9c7cdf1d14419e89943ed88ae351416a293350c3d789d3c4ff4042a04c46153aa05ed2c906d60192bf94d9d880c73df97f92a (by decide +kernel))
         (checked 19531 781 0xeaeea06d6948465bff027dbbf5aa38a6305234827b864e818888f0a357d7e9095e20080d42968207b13c40d25d17cf0b5649d7994bb4bc66a1b4df4a2f5afbeca998402436e153e00d80984c17eee7da4ad1a422361896166cb84b08101215a5b8c6475b5d6273f69440b598ced5d2b5851de324c96fc4e07bf5faab7de8ea1a5b54522bdd2abec5e00ca87fc2137f6d501390c45aa3cb688d819c78beb63564d2d246b144d9ecea1860f264573f8197dd8c822892075be94c088935cf9d3b17a0c06b89cbb544f4f5bda65974587ebdedba3aabd7090118635056537b14a41e5661928cff5e44a0e9ac64e5ab106fe531d7d0ab6dbd268ff9fc52b15d4c56d80dfd108eaa4677cb62a9292bca6efdd423db5e2234de9118518e08e14c4b94d03d1cb7ecc2c6d17881777f26e05b70afb0b3e4081921c1734730e57860be4d6571b438b882e362d396ce9e963937c7655886931a9a51d3b873ae1f94636ff5fcced2ea9646d24d0a (by decide +kernel)))
        (merge
         (checked 20312 781 0x1cbd13f7779dfe942a8cf54d19756c54ad3d2ff3337661013980942d09adbf1d84d60b23edbfebd6f6a4e9d2e276b3e99f41055eefa395f461e4d3570d2d094da4251741029d17b7b41ed623a272117054693309e69108ee7d80e495a27850642a880343faa979f0c2f8db3a8902546f91d58a6e0b82097071bebbf1eebe37ea138c717714ee3cd6962860890693eb8240506207d366210f772e367179eafaa0cac96f15908e0eca028fdd928cd09f4266b81ff51116320f03683e401a750a1dbb409264d8ad8fff75942811ff75404e372149459e73e306eda4a5856c45ebecae7f8d3526c32e6bed1ea705dfaa81e1d4c769f87ffc80a4a67039214b5a9df32d706cb0d0c2efc4afbbf93d23666087cb132f5bbca421c8a97a7f39074b435909f8e127d3881ae7b55bd08e41118bdb785c05c881a03da69af35f0548823179933cbed45b4ff1cbe027938237ad00bcd07cb479b150994ec65e9a922ad2435b8 (by decide +kernel))
         (checked 21093 782 0x298459bb574dae856c6625bcbdccddb0b20caee3283c17e676539ca2419336d4ff4ca113678fd9e621cdce37984e205bf1f67f71bf3b1353f3056d0f67c14d1d3022321a1638bd2f8cc90111d916c502e02974626369ca0ec9cde1045028cc27f12ec08b1bd9514fbb5284bf96150bc7aec04659011657d72f9fba9d9eb434af0f90af25f2539defac035bfcbd085e123e9f1802400b7eaae413cbbc19995f3decfe29f2a0d750f77ccd8fa94291283501d78ee75073de86d1ceccd3742201b1f200f6f197e0328df90a8073824a1ef6d984ce2d40fa8dfcecc113435658cf67e4b7e18f359261e05a6adddde6e79ec57752b0a9a34db8a8efb10d43b198f29cb319ba22eb6bcbfa159010cc6ba9294cb52e02a7ab77bedea571aa2039ce707b6e9532946fe398ffd2ca67ad439e1db7fc12577fafad0e3bf72cd65bda8052b2b87ac1294e2cdb86b199197b83f7ea698bc840b60c99fb10ed8b124400f0baaf8632185e65825d0fc44d58b (by decide +kernel))))
       (merge
        (merge
         (checked 21875 781 0x81391dac65ebdb110483e7414be5237d8d9cc3556bde9074e0f0865a46d913ec33576313908e168c54c854e5e0f38181e13c6ec39f9303a2a1bda071593732dce2bc3e0658659e57b246b2e6de9bcb5518e15dd9d90e8445aacb9c04bd926c53024cc629023f5506d40204f26c0a6f93b2447e056f49a2b136cf3ba7d2b34df23416a48586168532aacf441330c75a7e4e6614537eafb3e757a515512fc348fa17665a82d603a5845916d722df147423e11cfaeb88c10be7e007e77a70eb590fa0b093a79a990f9406d22310d23fad34f7d9b6c0554d48450dfeebd45c6ab75247b11bab70482290a4d5767c00246140a862bf1750282a1cce652da70ed05c36e4d2f24e5f01a9a4ff3b2d42d4a94082369f4974bea7955160e20f6701b64a7c8ce8d7ebb12311a92a3f5004703724b44b628b04a368ef09036d714a58ef773fe1db4192be9e6aff52949aa433bb8ea246d628167af8dbd4a9ccd9167c059cf1721c (by decide +kernel))
         (checked 22656 781 0x10d3810a3a77ce108704f17da2857c072cba08274fbbcfb5e16f6cda28abda2a3cecdb6476b515e45df6ece8c0cb65da0159c45ac01581341ff0c3c424fdcd88657a2558fc16452be7fe811e742a06689b685084548b6efe9bc98d2bda5a88ce2969369ece01dc438c4352fed43403a727c92662223cd79507427059d8b3465332b3773ed968dc5395134533248145068b252c8e3d6d259c9861e351464c38f4d237bc9eafda3fe67e5e41a764b53cca396bd2c3b5e30e6007fbf617c3508e09b46c6e10705ff89a1c944ae641beb1ff1bee2c09f3b52d97264779ea265af09c9c9f1777d89d9ff07e6397483abf5b1212597a7f259c6ec938d55165d55f6050622df2b4d9b00fb9f1e91b04b8095001364791765a53bfc51908511e7525cd3340ace04cf5f0d4b650a0be7c447309a9ee81f15600a6664cc1386ebcdab350d29a552e424d36a5af27da286ea13d18534cbfc3415a58f3dfffbb3f7e235b7b8db58a89e4be45ff10c8a (by decide +kernel)))
        (merge
         (checked 23437 781 0x8c69c6879af38ccf685a307617b980b392b53e1a3b87cd5c69ea659e5fe94545420b694b8ce1b81d562b5cb9365be67de5b690d54c7bb1820da5548b91a5da2741eec59f5f43695dfd63afb69e61ef460f20124ffd976e2d1166ef32475cc1cab49c3836ad801a3d2db4958cabead0358a56c703b9690f511af609f9170ad76210dc8f73b7bd37d74433092bf0e2769dee396f53f61e166c23109a5839ca8de7a62c3baa7d728ffd4a4fa9d683deb78120c974ef0fea8d40622ea2eb138f6c2e3536fe2877115304a9de4c31473289fda3d328a420222eb8d1afef0607b66143c7fd1acf10fa378af69c9b3bb4cb2e4a78ba9f5c660fbd73d4df705eccb31d9243ca22ab7849c80bed2a0c8f3239ba923cd90136e14025eef7f609813f223e1525fc1e75b4f573818bdfdaccfb92b725a97a64c3db18e99325cda69e7941b4faf400219634191e8937ce35d0097472d8055dbc73dd128f28d570a22bd68c2ff88173c2122adc76c4b0aef2f192f98 (by decide +kernel))
         (checked 24218 782 0x76eb4667d2a9775e9eb61cd14c4b11788148e113f188f51056e769b59e6cac4f9e9fc2485d5c82d70b82e359e673735f813a0448e6cd688061a1f4efbb6ceddbf30226ae9bbffc792bd7b973b394745fe50ac3fe4bba11572c35c1c93a33267ddfc7408465d1a4dc8805b9485ee92ae9afb8c9c880cdf71e5b2bfe0bae6319901d6fa134919128e81a82717654bc27bc12b892931a60b911410fb9e28e77c219034a9bb5e3d84808dcd497e2dfc59b89dbec2583ff135a6d06451c645887c11c9d98de708944e74fee6098e7269cd6b23e14f9d448bd5193853056108906aae33b59a78120abc540ed383e665c707543aa4e99c4a2b5d58a9a74551d2c428c1990e43c44f6a51678d5583ae66a5e5c84c7ccd18856cdd24b99b8141c333fa22bda5c0aed79bc03f8d4f864d18033734d5120c4c4ed7457740f00ccdb12b20b4f502917665ad499a54e7b9368247d59777f83e5de5035239856ed720a764ff2fd3ee441bc324d310f18c8a0c23371f19b90ab1373b9 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 25000 781 0x31f67e87e3c9797ed023d90e135cda567c1a6ed1bb72adb0ee198a2f2ac75510405d47c1536d33a8c97f88d14f017b2854cedc77d686702f4990e67590580f4fe2a64752a07f40b7da0bd9f55643c30649609a68e2f30e99b256b1f4fb8abb9e65311783afde4d8a8b1eedf232b5e83bb139ad031b7d683ad18748cf91df2f4c676f369cf6428cabd7e83a563064eef8adebdf983b09f12b77bb1d3fb6bddf3e09cb2da56c899f79f85ea5f558662de599f8a985aef8242f27d5a91707cece067b11997d86903f0fa058ed67ecc8a0790e014c871de1232575a6fd6e0f47c72ac2aa92fa3c24fb3b176a19524217a1cb5554324e4653933fb7a5887511dcda2c8c617821098df575ebe17ac982ad3353ba9528e1e977b1bed0a8b7b2477f5ec957f2a912e6ea6c32ca65d9a24d78a1f63a4e24d6cb9f66874bdda67e311da63f8f28848187485b063f0059b7da8e9fc6bc7c17c4ede09457ea99d4f62e63d419840f5c0002c05ffad4520445f17f7928a11265f4 (by decide +kernel))
         (checked 25781 781 0x12640a58f007baa34e2b84ef28232de67f3df56d633e6e5abf450577fcc41f42fbb4691f3b8f9ac5130f1c90ecbcf93981757fefead0c17f4606286df5cbe0a115e56e49214f219269bfc75e129f9cffddb7c9cc16cfc54302c5dae4aa6ba640ae6c3e99fb7a7692eccdfa51249a849e1076a59d07cb8f3365cb5362d1d0af54e429e85e670a837a3d3401f1a01ddad933ed3c0f66f42f6798bcc6aa235ac7751d5c7ed28c3584fa5f5e962a57f536a98e08250939b634f2237188771bf586097e5e33e1abb0cd931c11be0d24ebcb6764bc99145c6aa35414b2059327181d4170b6aab976be182bc3345c561eefddad036a31296cf6fd99dde2ac11bd12e89dfb7531736454f6bae553a07350ac20636e5cfc074c580bdbd240c4057b23f84beab641f698c05ae227197b4b99fbdb154185c96cf8ce3eb5907b2fbc5ceff63e22bca0cdfb55c2279934b8a26fa39728306c12ce834827aa10c9f161cec68a75ff6952a1236da05e (by decide +kernel)))
        (merge
         (checked 26562 781 0x371ee697c9112bc0c89bece2b79370b784273b7ba84147685d9409a54ed4800c0b18d6c21239eaa2beae12ab4a56936feb11736c89ae6afaab2ad925f5f0ae5d0517f2eaed9d998c705c0b70755d74058fd966db1922af2b39b2ac8b4fa98ae2e84512dbaacd6a3fb82e82cd6330b494be5050b7b1798e4352e2a4c2855949466d5cd93751686d181ed52e53da9f1339da9958b81615013f56c1c03584ab07f156357768ba731086acb6d21b1e6bb5574d86cd798833ef20f83a9cf7f88b33aa995bca6055f1420a106818abf0feb988be29210ba3e1db6c4b9625d3cd552f5e22983808a49caa8245e2ee705a2b7698502d24568c18d94453cb373e3d7052ea11a6e9533ffc6088e7a6bebd3b26b0557ed23a8d232905d4069d2ff3f0bcd4f233316ece229c12d981e6dec284b86a6f92285ef8abe1779ccb5df29622bc3322a62d24bf6ba1815a6c843ea22e19aa8a09b61a922e9dc52c38603262cc60eae242510a47e2d493f2d846cae15f0f (by decide +kernel))
         (checked 27343 782 0x1f8ce815996d94c03bd6f6d145dbf04f07828b3e7fc30d818d93300099f015b602ade2174a212e12e92f0a4a294db55bd6b1addd57cc5ae6cab656afb09c7a53a3c1de4a49d91426914d53c40c3c8e9fca4e5a61ba30f18e18ae0e7d18735a2f9947e0581aa325658695d2c20e52c14b7feb289ac7e72dafc003d7b3726c9cb8db9713b5a2d501e641328a7689fb6e4be249f5b97b7d083b32d4767c506e5743b1f3bedd1da91ad809c2390560f0daac116e218f070914dd40b6f1401ae065f72f9c14f7495a1d07b2d3069218a4346ff285f02f7d7eb38dcfa9bc8db0e9932f584a8e32d4ddb44b55665dd345c09ac7fed350c4bc691c7132fb6df40cdf4dbb6cff49fe471eacae65ab4dbbb1ea099d51b60175d9ffa74d0b1a2b4c9e7019bcf11b35803f57ac3ab1f3c3f6084a1d00d03218eb1021db07da42e0a4e924ce36f101162efa0d6703829916f4c9b1d074ea9bbc6da3fa4efd502df51d01fc1c6846ca0d01d94e100d7a5c30d8335f4074a14ce612db772be (by decide +kernel))))
       (merge
        (merge
         (checked 28125 781 0x33a560573863d9c00c042c5f4e00ceceb159d8a3caa725c994a2d5492d5c2d7849cf22ff7bb4f3aa98962dc10422334a32f9f260fcbe992b9943318345dd3cc6d900b2f2716f988af7c96e09f6da13f8f81fa68c811579269f7dea05399d48233eef259f229f2d5966dcea48e24eef2f664c31133f55cd898ab345f664de78782daaa48bdbacbad2e063fdd698c306b2b520d8ee87a44822eba5a652c892a54bd057bdf50141aaf64d310d7581ddc0ead487d9ae2a8ad81f029f1da47e1776693353f4f372f5730eb0ac13232034985f393c388afe928febd337c465782b6427de4cfc509f7c9139d77690e60b9f86dd7fa754e714b63b0a1b4703a6fa471398ebd10ce746af948f006c16b8c6fbcfd80775852de11bca32cabeacefb3c9b9456565cbac4d5a2fe80c87eb8f77801a725ed983c92d5f92a7ea56d26b738091d91fac0c5467b1f64ba96e2534e881882f718d9d5b1287f6ab626b9cdbaee982c152c8130d5a8a39ea0d75be93586c4c35e20bd4c5b3cf9a29e5da3737ea306b20 (by decide +kernel))
         (checked 28906 781 0x8240113056163598a824001f27d7dd739cb07dcb157e6faed9dc7652ce72611ed916c3caabb6644174a955252b8f12803f6e9589110211a3755d277db3a37ca6a845fcc7ef3420fa9ef81bb6a05198837a0cdc61654e9f35f9a1699459583fa4ca34012a713cdb3b48a1ea43c400c2bd208c52dc489231f026ccccd2950be4e6bec79adfd04e4d5dd61442e412629d59429dd89926f5eb9d834fa96bc83b89e07ed9f5fd19a0ba4827cc60310de46ac13354e66542488080595b33569593ed59ce7d5ce7cc908c6e11c9c361d15502d418f51bbf4beea5f8fa3312778a74f4d8641a3864e5521dcfca0015609a1e5fd0ce19c39e6fb2cb165bbfef66f4e6ec0f45c2c54cbd1f81eee325f5a306482e878e58ceddee0f2eba9627e5c91379edd1b2b97b39537ce69fb04b97de68b6debeab469547f4bc98189f4a62cce56a1f708359a43d6efaa00cebf731ae804f4d5f14181b86f935340c91f6bfafc52e7a882d3c409ddcf89742aedb21a2ee6893 (by decide +kernel)))
        (merge
         (checked 29687 781 0xe103205f10e988772be7efc9558618151fdfc57397d9f3a9754a77820adff941c273af1c9db89001c3fe2d001479cc7b1ee869b097f34a00352415ac4bf7bddd314a09f9232b9ef1b9a7e8209956ceb9a96444dfa6f7eb3e9cff39e8b51f4b778040b0c56333489ea14a0019cf84f43d5dece9f0e0c79a8e6eabc6bbc87c50f7cac83f16f0e1452d29a6aedda15263d12c8af98e08a595216752fb34bfcdfe3c224ffaf699f5a5fb0cee603b3b4f5cbbfd6a1dc6fe523b386df0a852a32a51ec56da5a86d1e389192fa7b25ebc6cbbbd6b8b64dd386c00947ea91ad57889b4006293533ec1997b4064e7c77d34cb1abb37c4d6d46a13399eebe6705293dd849c0041654499076bd98482fb5dbf42326c57b6209869f6cfd60c64856a716926cfc70ef872c35b7d9ffb4237baf966f11e12e7c49d4c34170c7876dfce61b1cf06163c5a871ab0843e3f28425b39613a4303bdf7704c2c8b1cbb13f204149e6d54f2bdc0923671d81e632c0f0f8e27f9bd55dd5fda3e07c5a7cdacf6d496c71 (by decide +kernel))
         (checked 30468 782 0x379b22baed241980ec60afb769bbf5682e6b615e825f2a1cbb3c54bf7d27a97c3233d2e9bb68a22d499dc7fe7c3e8df489aa0d2fdf12349528a9117964447869cc1d3124c8c897b57151452b5dc95dc022d58839d2bf31b9fb39c4463b17bed10775de83f3f43da958caf27753787b3dd7ce289c0375de8d53663d3b45cea9dcf3124c994961c6da008fda9c77505392fc44fe0c753a8f16982724bc68913a9ed6fd15f29ba0fbe5ff7c052e1ed16d6f2febcabc33dbc71c56a8735c0dca3a41227399e38a747290943483db20bb0211023434eee11640ec47396c7e97383e40595dffa6095868f93ebc1c22c4d50f7372e37da1f58dfc47eed5b2bd258017e26c7cd6b7c167349cde9909d924841137eb11fe3030394bc2b60c64ac37b14bb0abcdd572bba402e99adb31b19f53df2ad85bd570a0507dd70dd75f7a7ae3e79d62ff882dcfb7619b35f8d882bad66b7728b3a1ca97963298267fb19812698ff47fcccaae65406fbbdb9f8bc67ba80f3a00e36fd0b56285e5f000e4575ac226efe9a2 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 31250 781 0x323a7f53dd1c7c54fc135708066eedbf7f5a02fa69f46c77a9c4c49cd828f713ce3688afba5fe2c29449422376078e97e9548ecdb5df2da21d657dbd0553990b2aea434a015d6982fd17b8cee22d56263eaa4ae8aa4c371f5d866ca750f4476c85b5ac09971f426ad0f7d199f73c606c79959b9749065d9588a903949a8f4fc85cbaa9382063a2b0386f52fa5e7659e3249651a7232fe98015eb7ea89bedc65cdcc445f8bc271d30d6799e74afe2416bfa8ea61d077acaf0bee67df83a62220d9bab8b26cbcb0302f94ecc23590e5cf4af744ccaf9941ee19652e91ccb27024219f55ac43d46c39af29bfedf0bb8df8c501ea1c28bfe20ca80443eb9bf08139d38ad0e58ab439164edfc9cf3b278a0e858586a0d81bc0e293d16f3a0860f4fa6ae0bea401a896141eff884039b04113c021fc71c7602bee066a8d422ed1b2c8e631db03080dfa674479ba63da5185133de9fe080c329d8c47745e04988ef5dcab1bf951f1878b18ae429d45d112d7536c80636a03b6cb460fa1d995038e4 (by decide +kernel))
         (checked 32031 781 0xbdc678272936a077bf10ee5b7c2beacc60661a71d9d3f28b77411292c52af21e4d1256b2ca8276e755edc900e4c4437f6191b5037423cc293cefcae6e06db466bea96fb7b6913a8ece39240371e092c9823fab87b61a66dd0e945324668e7fe03c7d5e8861d571ad866125603ea7b59ef7d2ee015bde0f699023d9363dbaeb5fcb48bbef2785d88f47302b5eac6107601ec7228d6d22f48b28a59d7753a7343d7ce1cda0e0ae83c276f748248a1690cc9e9d66606fa7fc7f22baa593dddd585fc45f547d03e0f304390e29422ce0fc729a8a2b90cae40769a1ce405b8359716131d1db7d9b8bc7ab5296999cd050becd5015f30ee8b93428a3e749b613eeafd10299695e2f82e24a3a27c5ed1aa04b35cf846d3f542c95ee9b8b1841bd7589f8001b43a2d3afb612d028b45783da9d31485a6ee300bab395bcf408ff251c4a21d763fafd33ad6836b165f19e01cbeb1309acdec30622c8ec7029e645a174aa04d43c75152173e (by decide +kernel)))
        (merge
         (checked 32812 781 0x451aa4e0d72e86786ec5037a7db60143b56e20cc9a17af39d1b747f643312a762774aa6740cd55f2cb4fe68aa70a9da840ce14782e65af1ca12d9cafd2c37b28f392cc787616d94d5285e1c24531e0af7f4466c6e567219c37b26e048cfe1d580153ed7b6814e28cf5e45b55f96717f28126722a320bf3793ae245c0c8b62adbe80ad47d7e0b65d532824d40dbb8c89c9966f06102ea294775e03ae24e89d49684a74cba0eb95857ec87ca2612ffcf3ac9d82386721364cba38606448b1747d16aac5c97fead9cbe71845e82c73c284cad2a08d3495f56d8d67bca8656f607465a521f8248c033aa06001fead44ad3f96e280b1d9a7782101ccf1ab0c1629cbffaa5a50b1a1acb2428b5200471bdd5742dfcc1d9d2b3d1f599618d880a29619babf0587b951133bbf64ef3b83dc4a1aa9aad3cc59d80fcd7f643070b8eb00ab5e73064f5323d1432107efb36d5e1da86effba2c6fa7474310c0a543c3ef33fd43127bb0130281336de1f0bf0cbcac0ca9dd5d9f0e0e4c170f372dcf9bcee3f252a8fb16 (by decide +kernel))
         (checked 33593 782 0x105d894fc509892fea4634f9971831f3c571ed6cbbf78195de089cadd439b4ac8948c217b78591d643ea6639e9d9c4f248a140a25fdeb536090776fa521e95d093d3598b592e370984c62c92010e5e0a49c18bcfc8135984aeae1d0d522e6821e4eb81e3accf1a5f3c249979b6d665864460250dce3329a75091f7ad605bbf25a587a038e0e17bb8b6180388c7f93f0ded23ef86236a3bf907512b8d15256d96b9d5ec09125a00bc147eb1539c6075252fb9238d616cd78f4b7443b1bf918dae5fb72761c9e9daf77379fe65784cfaef4279f2b203444dec3d390235c591a299b7da172d611c1010c4016756c817296410daf7fa57212e36ab0ff53a3bd113c20122c0c34c349eaed8ee35c05a625ed87d73e57535e88ed4fc465faf87d6fb413ca29b021c8bcce6d1593b1786238769a1575911e90dcbfad6558f81e1b5836b258f462c688bc46a4258344993aa2a53b7f725ac854b7e9329746fa217f4a56faf0c88a62564b101973b719f69ac7d6b493fd0f3bca9e0365f3af448a8328a4 (by decide +kernel))))
       (merge
        (merge
         (checked 34375 781 0x6cebd634259912f09d288185444bc91375669c0cc467c2b1b1350bec7a66721aa5526ed43c234bb058a5298a49555e9dc81df1506beac03e71fbc112779f5c8eaf345b351e7769b41fbb058d5cb5b1dec6d56352c2e438a57436347e70c42b18641a61bb0d429e0b1ce9e43ddf3ec090ace3d7d577a5960e7389e10656fd501c228651e8d6b156d231720c2bc0e45546620ef435ddc7690a9a48a455f356d0071125d56bd18200ffe2ac8692fb95993fd648c44793fbc9ff46b6714763c9e1cb0730e9fc1c4543d2ad19977ca007315a863602f4f991c97edaaabdbddceeb3c6a6ac8f90909f9dc30099a8af2a1e5e6f76a23ffcfeb47dcc52c06ae7350c4d3b248d83d4f582261eaf9ce0d2af64b754df376e9e9df716683acce58390149705c54ebdf8fe3ec62db787909a8633ec81f4e3aa733a90ea3da5c2b576ef8c860e3cdb26a0dcc4e982a3a0887e4db036ec3382e116f8a748a57e9fdd14a6f118551b318af99a8ba30bd12f1bb94bd277782689c5de239a7e5321a5a9d80224ac0d7f44a7f (by decide +kernel))
         (checked 35156 781 0x3f67906c411ad37987497c9120b1deba428d53050585163b88e093735af747c143a99c303f444eeb3bcfa19b66e050a4a857c5a0a5c92b0502e711899ee21a0542ec2be474b7152cb05ef1741486296d2a05b1880d63f954025870e606c7b6cdea4f7589e566b4e9f89e645d2b57ba95212b2310e4d03155f7b26b2779983e71f029a423423c76346c8e37effb780b35477ec53cd2cdb5a58ba36b339e07b7538cc09992b331614351cf982c47a100f7aff8800a8af85c758daf09ca9af972638eed6ab744c20802ce12f09dec2a2f1e5c49761a9a44faeccbc2e6187ed76bef4a5b628b53f885bcbda770cc69ae7edaec0d594bb1bfbd21af52e6cc36469c0ca272a063dff26de9599ed1640bc8caa8b5448fa53b14857a63d877b05d4d356965cfb0962bd46ff27f709bebf6f3896277175397e734909d5fecd5d92d204532fe8f0abbe6dd90bedbf85b9ac4fbc40bbf8f36c87f50aaf3a99705146d68aaf4594fd2ddccc5c5c40080a6efb2ae346211e106807a0aa9f30936cd46671943d1500 (by decide +kernel)))
        (merge
         (checked 35937 781 0x11eeb6a06792b92238134055e0c8a3fb0d1790a64d05658a7ac3722d52a899e304e419e45efdc4dc8ae19e524f61747ae1fc087c3ffefdc09d3d97fd2635f04a08f27b622028e3ac98e8b01392dd088c981080b5916ac5988053934351a15a830014cbd9706d7a94644e7fb10a179b524dfe63302cde59dd3c1794693c97caf7eac7f732613e51570e93d9fff98c934270d1af6c0e6377a9d7f416ea6ad8af979ad070db13f352396c9de69151af2c68cf7dedcdaad14772c125d6de56c569f3d13dd866f9b4d5ce46d5060156f95d963527268488d4c2cde5bb1957a1bded860f5c4006a7bb2160f81329d105f11a4e5ecc6d0cc59be9addc7882d9c72ef9a2d1091fd134abd46175da6596fbfa17ca47abf57124a56a1780a0cf074eb65ae680dfdd1ce7e02ee4035a678ae231fc9a57d7ff39de56b7bc6a8bd10ebc8abf72ebf5a81393037f40fbfab2b0281d4b432bb7ac35ad2ba8771d5ebe4c41370a351cc6d68e970a6fc6ec6bbfaa5c634071fbd54ea56ce51e543cfb6e (by decide +kernel))
         (checked 36718 782 0xe0b5bf05fc25cb89508a3f63b07243dd6548d7bb136719857b39719065b3302c1f59e0273ceae6a57c678d6777db9e3db38e738b947733bf24477dbdee7468031da5f11417f3ff3d640698c2f755c35eedfac8318fec488253eeb70731bbf60816efe4238aa579612c5c3f63f53ae4e730ed99ff57df2be0624d9b437fc060f01556fc5d0bd4ecfd5b7adbcfdd361d72b316eab8efbdaea2f41541d1e449ea7c9ab3dadbcdd63f6323b21d14275dee3558fd394464b2b2266c93ca0d194410af19f1c513f0ee5b3d3967f01e0a58cc02f2354e715f00ecadf7c29b982caa981d11eabc072a6f37a1fc4f2fa2cfbfbd84116ea85edc41a5c8e735abd3db6b96cf73a66a7c6c19a980ddb4837d967ca3773407bacd9f3a22016139ed2d98268d81b1144d236969b898f935375267319d7c650d8a1a459d50401790e459238decac93300ffd68db1d795e09a16ac2924f948c82ab1f46105cbf3358fe40b0f96c7a823922bd87c3909af47714c251bbe90c7b572f8e49318e881907855530c7a2c2b1f8 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 37500 781 0xeb678ccab984eea8f629839ea97de784ffbf9ee955bebe5c8b40712fe91f61e2f8d342532ec23d7c753b42e1319185acdabd3a064dac99fce478d2a1b56aa00e41a6b415308a0b48b5ffabd833b07839661760675133c7e13c08780d38bab32a7c6826eed8ea574802bbf401e6e89f6c09ca3147d72fcdbaa6089bdfbc65b668ccba2b107def5073751b45f460660e050ae1b19e985bc6699a8063ee22ea42e7fb1bd5782074db2a5a3ae7bd19515053c90aec2317a96f7db91914f0277770fc40f2dee417b11f63f005de066e84053c6eb0d431a22aceed74d4224d391fd9de4b3807e9cf51e077dceb00ce81ed2495798e147a23f87589208c3dbc9b441194f6a3680feecd2eeade878540ae496c338c925315055fe4465f9d73f407258dbdbf2aa3d316d77fbfdfd597894ad27f09ffdff1476257093780e959ee05ed0d32ec8d0a90b833554b2aefe88bcae516ee81404e6c084f8bc1933a743f1febcd453a631ef497529defb8cd302cba6df085c52717997741bbb018ab929919 (by decide +kernel))
         (checked 38281 781 0x8a636cc08f245d2ba735c26e94969c5dfb576ea4023148b05614f90be94336364d90da172c14e8f6d0295b60d8d1e817910a37058766d1d31683dc1f617c684b7d5ccad3f752f77d2b2258702ef19cfe55d260c9c2e44eb27b3f5f26088055ba344979ebffe3cc7c3f7364f52bc6c25ce92a7399f6fc1a8bb75e6b4dc10d1ec680e7ac404b05975eea15a967e9b9bd9c1cbcf95f85deca21749ce1e5c95072cae104def714aa6d88452256407c3a1cb92f7381256fe5c7ae27f292c7b96933fbba4e73e2a67aff2b68a604ed115ffbb6eb96c6218e5c51df4a5b756aa9a6e7a256729b675a9496ae338e45d46e2470d6a53a2e3511539f7f7a07a757ac67ec6632b0a751609bad333a7821dcff42ffa61325e10acd0683f65a59490a84e2dcd6895c5e29a800693b8be4ac7059bf634336147aaef73d8cf9b1c4d7e81c8fe5b14443293edfe0642ce23b1cb4a923f0fdd843a7cc840ff9dcc59153b179b79d1f61c22b772e6c629bffe60dde2be1f50 (by decide +kernel)))
        (merge
         (checked 39062 781 0x2bec1acc60723b4f718ee2e494bc6c1752a3f27a07c1a0f66faea848b194b259bea6b066673782bcc8b1e10d82df51be101aceae88caae813f56bdec4333817e66bac841e043c222d63f0cd2920ee697ab3e9ba9e67ca7521f55d29b4cec83a98af65f26bb57d2730adc39947bb0173c3b5f5b03f35e3d82bd89f8557db0b76114475407052ae3a38c96cd44ec2e0ed077b8b63219f1625feee805fe2c302827cbc73d727392e55e818021c2b68fac893968242ff2d63030ca46cd9f48d707c73ead38db9298feebfc39d9993bf8daf270b32a6060d4475db668e421dc84ab76b3ecfc837c3e29a5d7c6518e8369b7bf90b73186319896dc4f7b7de723554398626351037ec3548462b09c847bbd63784d220d889b3b5492b6c764f2d3a6ce06ba3bc325eeea911e41ea5dad8f4379ede368f7739c3ba31dc0e82e8fc300f1f8253e9aad0d5b023b435311af6be0f70a0ee7799a903b11497399bbc28b10b78ebf5ad81b695c614a623a8cd10def454d0d999012bd163ebfb388a4af1ad77527365b0c8e6ca47804df (by decide +kernel))
         (checked 39843 782 0xc39f316ec6739a1262cc4ccde9fef22fbdd39410015610a1cf199a51813b78b6c1403e68ab5a86fd7e026bb8af34ad7ae84e8848370e1b5813eacc8887712c7fa1b4b4712bb5355f06d9d1dd29b5a0c16c1b347ec99c82ece5a3eca9ac9495fd6aeeb563593bd40676f234509ad1eda64cbb999f09347868925164357fafdab1787ae6a261de148612f1960f4b5ede1c27bf59ccaa7516c9da3cacbe3ad2aec8a48b72ead34daf9aa674970c4890978dd68a158b11ca755fe06f62482b06dc61ee07a09e0feba8dd8b4ae3f21b2fed7a2e0dcf295bfeb4cf500a40c6358fe8f902541313eb978b67bb44c6b248104ea331c5e213127fe2f37083cd3886585391b5005ec5b36394e1daa1706df9adcb161cabbbb8a84251839605a5a1d390356753e53efdf1b8a1841defec3831885a361e30e98ce133b426d12f398c15d26ebc9ec0d305ad8f3472e983646e040097bbad90165487dd89c9964bb17f52c53db419b16586fd544a4b1396d036e4433e4cd03b377eb9244edc10b53cf6d57c12e8e55a456 (by decide +kernel))))
       (merge
        (merge
         (checked 40625 781 0x1262ba13a204ccf28904bbc28ad0821ff88e3715a0463e3bd427f3cbc5200867148bc5528f51e1abd1d6ab7011faefe27f422b805b9ab18a73aa94d5121cbdfb3145c682755d05a3a90903256b53ccf010577c13b496e5050a706652bf7da5412dc8d471f967dfa38ff62e0ca467c164ac079b121e9d4c625a92dc8113427fff3baf741ae4af0c0492acc68fad8282b28294e26fa6c308829407f2ab6442d3375c811b9a780b27bd2bebaf87cb4ef0039971b6252749b677d1380b2daa7ca848f83c49a99bd5f9745de5ddb6477184760be9537912940051d489bd67e1c88497015c3db8f071e2f269feed9820a3150839aa97392aac80ea147e5e7475b74bce9ff7745989197ae2d49dc6975cab33676fb63871eb6bce1f5193fc838b21ce01f7227ff1ea3815717a3d0e60f5b36283ec6da32a37580b856ee1d1009f7ee10b60aec4e06076a963b98f03733d3b6ac88c91d85a36e75e8c9927c06e571cfaead530a8b4d9e6fafca5809b1245f7458e8ac26f823102a1aa933f896d7656ef6244f5f32c49 (by decide +kernel))
         (checked 41406 781 0x9169d85420740a22c42ea4138c9f89948824cac5d91fe87a03fbbd757572de66522e6bcd28ec73e340ec0b885fdafb88d9743b3623b8ed25cee119de1a76c651ec889568f020bca3430da7eb9640eacc10c9e65a3cb2c3d41eda523885f0d04dbb26e63646ada9577b9afc8f4a6d8c2c358eb5ba22fd19b59c2756d342adda5acec0d68b37eb0f7b8bf63ae906f25d025ef1febe17c45b6239a42f6a1a56f92c2b3d9367267b6bf9e694357939a8209e23309f761e3990d53761770fbb14936e955f54919879cf4cdc2872a0fa948cdfaca8dc1e91e44ccaf603810ef9b60a5519bce9f3e6d090655088b262a28520c1c49a7803f5c01984fb6e8cfd950efa9bb257125bbadb7f605ecfef5c587a1952ba587977ae865ced8b5cccc03979179d9688a15c25921b259761de42228dfd7ca9056a82bd49e2f63847f29caa06aab48cf4e0052c8aca48d20ffbd11babff78c90d2b4c969837e1094ca93ab509fce2f36d88d4d5b85ee53525b8a65274100123aaabca8e096023f3bbdc29e9649e475c655300dd643de (by decide +kernel)))
        (merge
         (checked 42187 781 0xcd24aae910203b42aaeeb5981be7a9f2791683b6a9cd9748ec17b943abf3fb85a041d7994519cbf8b8a9ef4181104495a9fa1fb9d8e4951021ef6eebcaf7109dbf36cfa0a13f4f42713e1156cc66edec0bb3e56faa4f7cf79781d218953fd6327b4cfab391282f8c8d667c247ea8378803995d2871e7c0d370c4509e8bce273eff06b7aadecf53fd3242ce71338e4a92498b8da1d7eabeba3650df10d2226ed1f4e2e198f08f6aa9764c6ef4d8227f47af4e2633a5ca535b7c62de77446f088845da7fcac334ef18c36a86670d1b29ad86b74f5819bf238296dea00fdc533ac236baf01cf1fb63546b0c9782880113902c6145a5557a2669ef3f0ea5e84d6acf117d59afa9b37219e3f160ae451a20769043cf5e73da2ac6c08e0edba407ad75878ab2b37168ba3b914952fd0fe94406f93d03003271514fe76787cf9821577d449acd8027d6a70c74fcf83b3f0d628c6ee6310caae1f034cbf6f8f8b6157277316e48b2e450867e7588a9dae24259a84e15e6c822deb7a9911883360a25a93ca35a9a110af19c2eec92e442fbaaf3201 (by decide +kernel))
         (checked 42968 782 0x404131b111521e38becf397c7f3bc46ca7faca8f79d7235e18929e2546e548827afbe5a164f43c5f32f4cb81ff9ac33e0f153a338a10c87eecdd6d68950e49f00d026a70491715fce034a783d85bbf68d1d94a013b001b68c909742e424e51e1d5841daf9873faf7b871eef20a8dcfa44be495f208a06bf47d36e40fd109f571ff6b8666d8b329f497d483b10d88f17da83935f670650923643e7cf9e52671757d1fdbd75b95b47d3a98d1a54208bad8fc7401f5c72ea9aaed9bd4a081b82c50cb3496ee2696715dcb67c652fd124f154a7f372d3c8f1da5dea2e0f04335b9b35e44417426fc3dbc139adb8f7f9318b46990888e18684d9381ac3225e277ee4815f07842c08f0e314ae5f13de49d4c5a052ae728a0aeb09bcdbfa39ba292357babae3f11e432bf60b99e5867e008f6f25caa12b44a0a268ce54dd6b89459d75185d2ed8abd4d1cc42537bc8ae51a2b32d334fef0b72d283158c51d3c82391a4f2e2614f66d896827664145c753510e0f8997542cab1737c2995961f9221ccd946335692284ab6eac978b36c635287f7590c421cb5fb3e (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 43750 781 0x10339d4e421edefbbd9d1bb14dd6e877aa26b201ecb280685917e76d1b9228eb7fa21f9e5ee4e1361ae79c5f57c10b6ce2804cb313b1a326bfa57f4fddd36fe014a0e84b1a8fc5de5e1dba600207daad00d27aa18955b9172a40ac32b6f9dc12c40c9541ee9d8c487f9412b8d3646de64924a25cb263a1fbcb110d53cd21e95d0cec99f00e19298450955103423261bb6020f57f879a2cd3dce2450df5ae9c56368547863e1e0f4df10ab76f82d4fdbf55334abb183d778f0305866b8d15f419717fb99c5eacadf5ddc03fb41a41e8e74271b03e5540062c87d170660f4cc8f1f06ee0f8bcbb1bf0f5f1ac91692d04eec77dc8280a402f249501ce6162599c7063570de80cd1bd67e7d8ad6d7dd724374340103ff3298a607f256c3d39816da152e774af51dc88ae348d606c387b278fffeaadcfd0d22f88a9f0fa5d408d91d3d46d8ff1ed2a41646b38df1f0541341012ff59e0b255a3b3276ab6e6621140d7417b99a7579a96abe5ca8656a7bf58f09eb8585eb57998dd1653dd0ab2e48e527012e7208e24878257abb2924ebf857abcd03af3a79 (by decide +kernel))
         (checked 44531 781 0x208dbb8b516b9e2066866160c5c2b72c8c9004b101e9e60f798e69d75c92166eed160ba296204b83fefc39966dd48b7f15560e931b4ff15b8bd048b6b07e89bf3aa8de60db2fd94f9e1f015cc221733432204dde5e4454c95cd6e949880121c2a2f10931c8e2c14b9d535098ae7e223ce65118d22009bd2353f95a1edadbc917b50180d6d22d7aa9863c05a0d13f23af71f44a4a6615110ffd1a3f782ae178cd0cc7b3561fc61b589fe6f055d46b973c808b0c743ab3cecccc70571cacdce90aa966b6f7b994708819e0fd70b4cfd5f7c616d5f63c8f4965ebfa829e980a8cd0598c3c4064561eaf9c9a9d372039d553c21e8bd90350e8951e273f5954019866dd55d81cb983bb85554f6191db3e0741ed70de296130cd7a47d3bc06dc4d90cf540622ca9a637ff453850ad6c2322fd8c4964c7f7b090a45513d5567c485f621bcdd760405d8b095c5d3b300b52a246ecbc943de37b335b8a8e98a6b29c954a0897244573188e4b4b579ff2c409b4851ff6ef78fd51f2cf114ee07be1 (by decide +kernel)))
        (merge
         (checked 45312 781 0x6c9b0d49cad919a9b6f4aab345142a7522e345b8190171a58a1fcf1427974d0dc49faf1bddd05b18e771cc1a08cd24ac1c38c1888c056a0bbd8b1a595da95f071b5e3ff2f066f55fbb2edc865141be5cdd89ff5fcd0d478e839bba2fb1f9e187d7cebc85ac0e99f3e098615a01a171ac1a6c178d23380b3bf588ba025882f29bd524332960f3798b2f5dfcdfdcaa95158de06b41035ce6051ad38e58772caf4f965b3f663a841c7dc40eeeb3ba7b09222df672b848c96d15daa5d7aff2d7be8ad8277bc3feab93a98354d5cc14c15593790c168189d5e2ea8ba1573287e194325b5307743086b3a6414312b63a3211102c8ffbbcf79ebb5e5f840c7fd34d808f0e533cab9b1d9440b34f6f2082e47fa0c8df0a899a101df254f9df2694c41316e8bd5dc75966d8be90eb69e25199298b0d4e72bad73383b87f235caac5b4b23ae5c344da725606f94dfb1a4fee76f7a48e82b78bf8596e4f024e8442953a1a47928e81f6e365d7e1937ebd053bbe5a8338f23e7e0ced05b1 (by decide +kernel))
         (checked 46093 782 0x4e30444b263faec806bdbcb2f059e420552137ad210f4c04a8a59476be2fd35329597508e5de566df8829b5df949401b060995f7adadfa555e85c7d7b94589e14311188d1125c62da60b61bc8439f8bca3d9ce436d39b0c5dfac39d2d09b22ddd3b81e412dcf709f01fe97da385d1ec6d2a6871ec216872c45273b123c8465719a54658ad468bf8357e0ca2986f04a3485b14f95e1cfa91214aceff7842d4832283c1a17d4ab48597e1f1a551a8df8a647f459891e6dbbd0374b3821811c8ce26e570dfc950d264dcfe02b473c5c14c59cfd79cc9faa3f4a6f90838c402c6a09a0106b9bc2975be18104a0d427854d7c769b035e5f6c3f22eb600bc8f10acb6cfef10fe2769b97ce14352c0ce894f44620abbee50bbb770eb68acf1051dbe005bfce713aad4ac5942c15faff6a10b14bbe3e65376d927731a7f8508136ff776062bcafb8f8f379f4b7f41f7507b68a3b3da92dd6ac6d000818ab64a46f631299da54c2eda6d9a37d5e86fe2e570477e503cdd2f264453a1c5de21825a9189b4db92a5b71c1e96358ae7a387cc8b04c647994446b5a86d5b97bbc (by decide +kernel))))
       (merge
        (merge
         (checked 46875 781 0xd9aee983c5e0c107a859209ad21b4320eee5f0a1f18047e0c982e126e7e54a6d2f48f5453655b0948cd1aa0046ddd6055de96ed5e5cdd358175df3c94385562bbf9bd1030d389a1123fd04ace79c8fb910294d4c02380c4839d08553e465547632aca6901b3423d500afd1c1267e048604cc2ad9a03734298cff1d5adbf723a688b69a4acb68770b6fc7fb0e2cd6b865758312cdc21d63fae3496d5d113ef1e365a9db79a408ef5068aa94c45dc0b1c707bf4185554ebfc2d30512e0dbb24b75405f9a44607902f87b46453fc4c1bb01a0866c4c31af3c6114e26f9afcd779f8cab9f3e79afaeb5468b21c2a40e230d20b0efd7342d117920dc5a5dc6783842f4627aa0f0f1a6a807973146db66c74a94376379428167e0815b386e432746d42c4f2110d001acafd39c062d4d05d0ed43309e6839d2e63d9c5f7b098d6da00fd12802d1ff0a76e1939bfd4dd1d5764150c0719d96a9c035e6773913d5449672f163b3bdd22eaae179537a0570496e0f889384323754d75d9848a3cffba7dcba4597de3d9e5164348d4d294b4fe236be29f645bc (by decide +kernel))
         (checked 47656 781 0x3da878637e4dbc560a70940feea4bed8e4884fbe69d7ed8fb850259492ac63b06c071a886a2a9b9e444fda30649bf6dc314fb45d93e038d887145156e0b5ac5a6452f6ba28704b7ecff5cf12ea33fa615cb1ce9293f52a56eb0dbb67702e3d36d1a962a4e7ca011d66002de7bfe316d2fced5e21777e4b7b55f770bb744397810d98f4002434d8c653d89a3428ec8c4586bab85d9a1971eeb44b85177acabcc6a0c66c0e73288e9033a97df53646455f50453150b68d14fb443253a2bfa92ffa1f5325d193f1e5c7836912b823bb5694cc6fde76e7cb3585717402afad8275d343fef056562abc795d1d478280d07f7f8feb2b0e794331f91b75b2e04f349cef78d092bc2636701dfb8d94ab01ed5b347376d2c26471529bada7aacff17628289dd996a720a91e51f6e8a7ece27bb76033725197509b73f93f5a83ffcf8a9a7ac0a26a0955713848874a2b7dd7aa374931b916d1660182ae3b148406e9d9cb091d1dd068084d6d8fe11deebbb1906d2fe47b5e6e840a96d55fe01e80e409537b845d6643d705d49fa44c96c90a2a2fab6119 (by decide +kernel)))
        (merge
         (checked 48437 781 0xc050b26023cc41ec29146b770f0a9f7efac79c49041c1bcce356a8c5d0679f57497977d900ae0dbf610a11b3650da0713664f8903b046bc02c123decaf73e49788bdcf3eaa0593b82fce880df7f9ce437f02f1b664b34b3e0fad764b768262d11c1fc5c93c56357a4f258c517c3efec55ba38adf1591608abde2aef288dc8dd5e8488296cb436a5b8fdaa4c86b1a29e2f99f7936d685eac096297aa615d777c60ed18ffc5b90320797fec53898d467040fb9b72b16c91e11491790836a3fe0ce599d4a480231bdaac882e6efb45a9587ba2d13996213261453371896c056d6de7bcb22e2f02d080e449cf7a41bcf084e7dc2cdaebdea1c89c74320bcae4fe1f49602c285d5e42e736545f2611fcc5ab392ddc1696bb1341f3e85634fa337e7a50d11591ae330cab417a2318cd3f8d1d103c35bc32ab4696552b02295cd68c8e88ed1fa467d10ec07be8a376d5e23fe223befaa8ebe5410fb45a8da49e5a4b1322555cf0cd1cdc33f1c8335e3a9f6d9c4270fe55686cdb2bb40dfe4231a51760e8337272b8262d580b8dde04c94a57 (by decide +kernel))
         (checked 49218 782 0x56e5848b89a1a75b21dc86f3573aa5260a26fadeb4be3aef48be6779ee00a12b44691f948ac08638a0b8a00772ff34b7e6c20a3cd04bd31aa6bd019ea86ea69a0521aa0d286bd641ea76b9af0b1f99ee58fdf7171ec31b87e50fb14c5355532b72962ca41d76f74591e375bb02e1da0a5cd0acf7b5a2fb0019847a1c44a1b22a2122008c0786c218c1bdcab0ab913d1ede21fd5d92e2c428824a84017d84062c162e0458a556683c94ff123592431caf3c5470528fdfd521cd91aea809206a5a169b5c0bd5c057a360aff39c76bfdb9fc829b4a3a84039d46dffb7c9dbfa1eb4428a037507de1ae26abde699ecf34fefa7aef874f53a66a231611475cf76f1177b971dfe381d15d1a501e40e0e111154e84e7b83d454197215a678bf057d4ddc2afd2a0558c9f5fd827b9f324cfc5ee7966e7a55541ec09c8ee1b94c821dc9204f5dcc48e14148530a80bce89455a918d225ba5fcc93dced2d90fd7d6971dea65d110bfdc50ac71efff199732212b92c90b964bd21efa073661e74b3479b151625160a92ff15 (by decide +kernel))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 50000 781 0x5d3238eec93f64e2d52ca85a48f4c353d197c8820d72f37813fcab355d9812435b55a189f03835a82231559d4f2cffb4fe8d311669389cf5374a5bd7f9df09f4636b8c485ad7776972774ccd23128056f456b138515f3301d27ef48fdf02684a9b84a5b20d4535592b2efe6a35c54c1d5a0b49c80b36622ac947d95691d0153b273f3517eeced4b372f442dbc4044cc126fc8dcea4ffa56b289103ae498ff59d6601cf6de06da690731e22fcb512a99fdd64b5974846a9fc01e5e502d449d77f6ea6316c3c603245725f33b3b3c01d84531ad7a02808cc4379b4b48b1b200e6384ab00d251d1308cbf4a3e6e919d3af752b86a3dd783f7aaaf9ec7918fcaf5ba9ae69bb07ad3649eb8a654d0316778ed459b574208995d47b5504b3f7a902b8b31959941188ca5848d067d227e0d592798adb324967cb25b7450aac00624bffb5750a4139ef9e22d49e1aa3a0d39f7d19eaad7a10dc85b7948a7fbc0f1d759b44a61b7cb7290ca7fd30644e1038d4f965662a219b96a19a69116aebffdb2b4e50acc33ef5f1af8d1f (by decide +kernel))
         (checked 50781 781 0x79d9c8037e218bb6f4fc078235ad9e11fc29d96a7a07f9c6605c329dc4f99af376793a43942c1994e026f9f581b2e2b39a99b4d791854583b212cc81bf99b953016ff4d427c31f30be56bc6507e193584c8656e5ec645bcdbba4a15d8faeda7cb12579e079e9fda267d125062ceaef70fcd07e4d9ca48f3e59bb6888beabdb28560f671766d37972d7100909d4102a23b5bae8e85a6a81694ae826daeced2fab6910076d1ffbee88d5bd2e41cf6ed3167184bcb1ac16df3601a1961a821fee8128aa915be5aa053280301aa6399fdb384aa35244ef42cb853801f097eb781d1a93254afac9070bf90970a5b7f9c61a1a2c406e971fec01d4ddf8c684afc059ea4429ef51203568435d2e11e974e9623ac57208f3e963a95cf05f5c177bc62dd7b429cd50ca0e6c5846a568a7178e4451403cb40b51fd10acd614789c10d2ab7c9ffa86c18c5a17915f5d0ae215751f64a7f8eaca3d6f8f202a3cdd73b01054db581299583dc306a6afdccf1ab316dab06f5815808825882cd4663b56c7ca796a51e340d21ce77377fd9a8849094533072d3d9adf5eee2b9f5d1624cf33bc0d78f8ca (by decide +kernel)))
        (merge
         (checked 51562 781 0x360ebf5f8fad970ec9848e725380020994dae8183662983e822d103d9778387c177fbd525a5724811b22deeb16c41fcd5bdeb982da8514f9d7f23c761dc46af43d5743ec26710a56b37b4dd0b5e8facd7c2d7731143750533a3e86db5a3058293af795004864375e6785bb9a926dd7a8d94c9994b9779951e90a55baec376d01a12be570f0020ff1fdff2b075330c1bbe2e2481953c5abbe415a91b4b50423c8d07f8b55a5352a3640af0546f341f9d2714f29b14aa82c3b174b5beaafcc7effa1cd98a5e1d16027b64fa399dc6bac1168e12f54a702ceec110aceb49e026a9b5b3b1fb7a52619528e8183f3993241f5480dd2b1f0791202a7d88789bec478708ad25beab54ac1548ab9e9e18c1e21d368dc005bc1b0a5aebc310859e6ceceba6059a1b9fa4aec8bc14654609b92350c198e6947d690f5e1b20ea9bfda356d812ce9804ef64441371b571088406440d85239ce0ed3a11d4e761ff36ba64067e04f348a48deda75fa224cd763fd0bb499fb5604a997f0780fd442b5493699ebe79a4543701a5cf82446943b6b94580979ab65d24f247bb33 (by decide +kernel))
         (checked 52343 782 0x4badb666ed43ff5333e72fe447e5603c48d240b26376e9fe18be3846154b70c586cbc4bc2e6e83b6b15f762bb5ac49c60325dce6f02b347daae5f5c0e1feff75b68dc24a1b0f0186d5b804f1b16c03f7430387c99a6912292b9dd6280874e2e52e6175c4de74c17f6030d96acf0a3d41f2d7aa07aef1693d87541c4b3f0f6bbed02d9015b39d16f30c31878d648df319a5689eac4776a6634a0172b4932c5b9e54752eb8d7f48cc6cd12c4b22fd71250fc22692903320d8744ab5ebce55734c8bcca21e79d4cef07f836b0991262d56bacb3f22705ad8188031aff2163e0a85e46cd0199ba1c7819474f8608e4a88c5a1f921394748364b079d8c2ce6db00e9524ea8d72a0844609b5eb126bc970e752d6f17a6743654b6703d290223b3ee07883fd2fbf2fa7967e5725f06dae7bfffec2f905f5485f8fa7adc7b81e5604a9f54938acbd64c2b2b4f9b99de8d7041a8016455a32147950fa4578552f05a3a0a638ad7e331b9edde81345970d83fdfc969fc846cc45a943570d18f455ea8d49140b56c81b9c33c26bb15b97caf7b67b179959a055431695a5747947db1 (by decide +kernel))))
       (merge
        (merge
         (checked 53125 781 0x16e13cc40405c524709cf5b0ebbb6c78c4da596cbf18245f8f7f4ef5f5ffa5a7a492d67a4174f77bfa6b845b15f7e0fb57aad6f35c92c41366f9d72a9c96a42053053e9da8e56a2652666c4d8a2b41df4460f2bd01417f16c6eaa96d0072816ece397b9ccb849272883870743c8453e1fcc012b0e7eded3efdb9b5470bd4c594a35dfb194db00d843746745f5fd29c4da7a0fc56bff89f30abbb9520bdc65a1b29ec5db32802f7bc81521c8da0afcfac9dcfbb6c0cbfdffaa1b457ab1de11fd91df3b369bf9eb743492c5163605edd8d3b8652423de974b7f00392f335a0bd2997310b760de81adc5eb73fb41e177187cd0ced9dd353ad6284ed6d698c7efa0c1a136e13916a112a046d9bf799118565742d324c748ba52149bd731709b66a8da7db44b6d5f813e33f2b90c8657998c2017a767d8eae0dd503c622015f6b8fe1c31cb5d3138692c9ea5d43d035843e7d56e538ba1ca06615385e3a31479ebdd00066fa15442bfa10039f7502ee6e8d9f8cee951b51a3025e069981c4790298b14e111bb4bad6989d0bb02d71c5f9b1d2f9a0715ea2c8b16a8 (by decide +kernel))
         (checked 53906 781 0x6188f68bbc5bebfa228ef721fb4d2bd6ced1d3f201a5c9288e34cfe560e4d06d411f4957fa08001a5c458b0b7af276cd5f73d351fa836a2a6abba985cd0ee15a70f7c4de7e42771f6732d2f889104856bd9c0c00a5e5cd5acb9da48bd7b030752a60fa88ef6a56d1f0863711c76ec4762f35947012289fe5a8380b8e666180a39875b78d90e3f54a902790e46dda590c71d67078eaf2f2a4e3105d2aef62da2c0ae6ca8f93c22a41a8446d0c6a74464223d13ef9c0f7ba72f1bce3444212092dd3b5df3ae141f7122024978a08337f1d3c35cf3da8369a8f56bef85b5853e6d413b9d76ea1450331dda78a3a58b3af604168d382e84df22afd258e79e0efd1165858017594accf0eee32ec2c364ebd33416b1c182174824b3291af664167ee18de493069c8119a4e4f35170e9d31509ee580a7b6d1c843a2a15e72462ef178327f5a11165018afacc5b6c2a04ac9ce90838ff80ed43bbd20b837e807060cb07a7133f26ce0011222974a1d0ac2bba9094af29373b8db7b375222e3d53a97b5b1b896653b63864cf500075e366c7b9fc8c22eb20d0e3b2f695 (by decide +kernel)))
        (merge
         (checked 54687 781 0x1c341b421fcd3164b48823dd322e0dc9e35a88159c9e712bb27ef3fe015718823a1282f79124b75221327dab130d04f6d2c15031ffd980fbc1368230bdd20d511a5de3246ba15f0c8d1a57fa832e9e788d2199021ab134430a93bb20b406ab9e973be82df3381ecce0e0dbb7523b624fa107c96c53c60cffa0821e8aa9cc8f2f4ddaffc8f49348be1a9ac4ba7956c76b6ee97b334e7e6d28883c393c60c8c8e37ff399c1a92ee2584c09e70d9677d65159f5fc85c13b5edc04a7f49c76f4757ede11c7df78b9ecd173fd7bcc7122b6d33cee38b1fb9763b80d6295ce3f67912c908fb25addbc8599124584ff5c6ebbcf436d791f938377da41bdad9fbeed81918686bfb8beedb1b3b6587d6cbab158ada541d12c2aca32f820c7fec086d30e76643a6a318db99093131278fee4e18b5898ad2ce777f45083277cd526f1d4f0e8720dc91e79dcdb18e433effe1f23575139c36cb9dcf484ab32d92654272410dd13b694846b4c59376ac9b4f3d777f9791e1820d718c7c6cfb4ba5737ef2ff01deb0a860b308979b9c1341e827204b3cc94d7a77755f1c4086b366bdd8f5 (by decide +kernel))
         (checked 55468 782 0x1c7fcd2ef020d59975db37fbb0a6c61c54113f73573a3738f80fe7f5a8b4e537bcbbf6181548b156551a270b8714ba0c802da943a7a9c3e522f5aaa8e40ea314cb7fc98380d488cfe6e1253144abecb592ae53a2da62ec77f14346d3624ebcea8fd340478c27af680b9c161c015f35231242293e150f1f021692d6fab7f1f5cf3b220b0337ec2f09e02f41b2eb63ef33c5d24cdfc0fe121bfe4cc85220211cd94a15e7dded48c1c98131b2090faa270b2ec421a358956db2f5ed4c0d05dd40f63ed9cb1cedac60cf4bfd811bd9e2013560613998439e78c7cf0a4a11dd6c3f592179d542b2f75d7a23956330cc26aa820977d4c36aab6790ce560f8da15dc2a3b4554082a11375ca6f60d2eafd3adfb976d3c11db87cf85791537b4798421cd3ab3aaab02a044fc773f20d53645472921fb0dd549727c3e11edb1780c2d9f67719adba541dc20a546e1d9540a9937172e7763b8c621c4acc18edd1eb383edc5efc9439f9043167f1a70c49e1821f89743ab005e81a59a5e712d938a3c0f3f767a247c5a06fb8cf962d5d767a5f19c537a99ceeaf829 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 56250 781 0x2c2fe1a55557b8f7ccbae7674f75148f10ba5bde74455bfccaaf98c3950f7f6e4e4382664df7f42f99ab8514b0def68e600e5e4e9b5fcd545ac4d9860a3fd4cda58f09d1938c16735f8ebba4db21d7ea31ecd5c0d5b37f304c6aa06330d5b75df4a8831b03af99eefaa9bb5b68d114a6e74e5feb40dd2347afae5f8072923ef9604d2382afa4298a830613e0ddb1b38bb53a60bb7ebbc48c98819f98d7eca635ac15edd0e64eced52c5f1deeadba7215dddbd776e83d760bfee20b6b5b633f1365ecf12dc0606218e9b64178f9e95cea90edf9c4d104151bb9527874948916c1be436f0a63332d219279d78dabfc62c080491eeabba1680d747cbb87dece99583be148e1eb22ce9a6541903683be110e4ace6d4990106240611ae97dd8105b224a50ba85234e74aac394abeb546494923eced5dbacadd005bda1a9d77206e5d2d273452ca842a172779d149b1898a84e963b5c5262458532ee40a1f0828ca71563f8f1251f1cc557fe52966cacdfb1005f78076d19584d4e700fe2de1692a6bb56c5ce140c425f71720ff3aa673ce563e6f78a9daa2bf96d35d73cbc2bcb0856d (by decide +kernel))
         (checked 57031 781 0x592f28d943f9ebca41cf257596c50c1bf3c58f3aa079794d6a5e54de0beba583845879f12e581803e058fcf76e4ff93b1c2c803ef79061d6e76beed51917529313fb693d02d6a253161bef546a9aec130372488d92d36f67a874996b4846307560f38eebef1e7960d4ab3d6866acd3516028e094a44291251bd3049dd67d148d16fd10cc9f0d256713ef7a255ae498621159069149566c6e157567dc66182c279f8610b3070eeb22d2c8dcac7b045e206b0f1e3b59e4a154e27770786a7db99fb24d0f64cefc51a91c98c272be95a16ac7779762489d90dc80635e3ed83eb59e8fb735655f9323667bdb0102b61fa783e2b4fd7b7033746f5e86e300428033a9a051aab2d16447bb1d7ec4e94017a589bdd01652ac46c1a2dbd0ea1db8d70fd0cc2fc7e9a8d52f7e41ef4eb469f001db9cf97fe625986a54682fd39e20ed557abf3e1ed947aeeb0384e4cd2c0fdc920e69a88cafc35665d45894da3f5be9926d2c919e10bd797dda36dba68dd4a5757f0aa2682d99ddece07f091a1a03e85eed9763a360bfeda (by decide +kernel)))
        (merge
         (checked 57812 781 0x96639838c36b72d9a7a892b7845a0af864e5e2d54db184c635d82fcae085817c30f8b26ce9705ac4ca0c84e310ab63b4a68be98f0895e5b460be0f4176fab7cb961ddc24cfbd94af8b7e37dbe94420555962e16ed45271510050146f638145be7f3d142d76e551679d2fdbc239bb0ec58534347e78b807bcecd271b02f5a1f10af1d2b959e8bdd68f94e0e49e7d674a2b263f1ea092ce1970e68dc68ae092986c95d775cc3f497ce4fa659f661a44d889bbf499f03b2e0f1529b72ffaa43635d50183f912aa49f34d37e7924a6e55f3970398262e0ebe8c15bd745e49863372111593fcfd41954185a8078004a5f05f890ac927b28069bc813e14f2c69768c3cf32dbaa6295d6bdec8d8ac1bf85167377e21cfb04abd94ff490b42ff7eaf43d35d1b54f317a21354bff1dac4f22eadacb8eeca2eb4f8b568107b21d2201f7dbe9a15c7d157c1610782d1b3d27a81a6b065d807f125e779ed20eec6feec8c24fc1b1756a1bd7eb62d8c3be5b9d7f807fda755971a4cda5f0a0df0293e56a49e90fcc14648187cf530a8711a5f03aeb6f92edcb26561f8a78bf761f30c5de63781 (by decide +kernel))
         (checked 58593 782 0x759537f55a14e48191a890763fcd1011bc6399ef9e490fe9fb093de2627e70bd27ec02973b64ffcce47258ed055a0eaec3a3469482de7edf4f13ec369576ada6f0adb6ec7d6691acb3d0ea09c6b4afa4ee951e25b30ea621b3db3e35d9172d7d547dc63ac4f059a39722c2142a635db98ba2969e474aaf983421bdd8ff5954639c4feeee82676e69b50a348e26196546f0eb237c19cacbe057e9438b53e8da92a0176013a961ac52fb63c46987c317640534f04b0ab9bc621698019d74183e8a59772da71dbeb28bc1ca929c42211610f18767654033b6b0ab4aaad5195ab0c788491e38c030cdabc48339b5f96597ff04f06f6ca3ddc4a7cbc4f39810f7a9a1067dbd207b1008ae15c445d19289c12d7d2c8826a05b38db4cc3afa1a2a774b41dc251523f657fd8aa8e57c4423a91a85f30fc1d073f599272ca6d1e4184439c7872c58799ca7a0f8556ed4faeb88c14fc3e192b241cbddd5395f536de577a962b5bb655be8b6243c88b25b6b3d2a00d410ad147567e19f63f3152a9167f297c1171fa60947e3ed635bb996c2dac3d07a05f93e3959716690698 (by decide +kernel))))
       (merge
        (merge
         (checked 59375 781 0x2e46c8806a168e2ab9e3a17cb9bc983b893a5c4a3f5cc16cd99d5448d05fbfb43b9c873c11298d75496218442da882f3eccdd3a36097fb5ffdaab0ff4efb66c038d5b0a97f653bccd59b556a2328357f7aed32425142eb97a28de1e304e79a6ac4f25d3ce2b64757040efe43921e07b95a418ed2457461f81984e7c404e715479fbd2ff313ae1e6515c1db85a6bc873927edea48dce2295b92f149c116d5ae80f0f0c80a2988a7d2f56b9b7f4f909568c36c316911fcbef431454160bb6bb3072153791f3377416fe281ed2367a9fff48810627e2bf9a2f9abc556a9a0c1f2bcf5a1ad2853d9848f99d075e91620588b25b5d5100680593405243e64bb3601e5cf508b77f0a28e5c37d5e47ff93a4e73d55b9921e38e4556448c98bc77b93a6767478d16fb02043609e6951b14198f08484ab88bdac7d18360451928e4dce8f023c3c87cf006f501c0fa0fb81796c54c9846e09b44d80a4c381866827eebc0ae5a03c140c5a3ec5780d16ef139fc0e9d86116614aa8205c4805249f5affc3f06e925b0a1ee5841f8e7f04ba62fdd5713375c9ad832a9c0df9804b6dc3c6e0603756b63f0e5d7488fa (by decide +kernel))
         (checked 60156 781 0x41f0e8233d05e4d0b442a8798b414a41b820a9c2afbb69121ed16ad846d83caee22a1efeabddde5786eab89acae950f2212b343f7b163f6592525854ac262e653fdf3b341f38e0eedc7c3c652ec3463c7e51c11df4d3c69f5f8ee4495d52cd5d6751d5582879d4e9247ffd38e1b3fa2df1187c93ce6ed59425569c13f07b5ee8281eb97cd0a3831384f9d0a52bc7a6d9444af022a560456ca49f6c45014c6aa5eba272c0a007a2a0d3913f6618cc4a8e83f8af221367b140c77b107c64d123f785d46a2f9a808f2315dae2ad818757756043b6eb55ad690545071e9bf57b65717950574e71c4e791b671cd56f9b7f620694483b51e3baedcd44929ce38255ab0a694da76e293a687fe18fb7bc84f09e34cdce46776719d5167acaeb8b7f2d64ca40341c92c9ab07db662dccd30c2e05bbe8c11bb3c4856e88ac1445615dc44bd5fbe16b0fc6873796f9beca40d60e67bf7deb1c935aeb609d5ce53d8e2c62c1fc76a5a5c9274c76bb8f5d25cef284258df6587e054b4c8abc9f7175cc361d722151ae4ec8280f600aa40ef8af7062f1202adb33aad72ab (by decide +kernel)))
        (merge
         (checked 60937 781 0x22e64fed74324b0dece8031b57f10ef648735c98ed67964987d11302f4f3ce6af4be9a294c255ef2486e0b8d6fb17f5b11a4a2690d16f7959a7216dcde9bf625913c8e264ae1864798d44075fba86d44853de40d90785e34f02dea1b75b9d5ae3c76379ba1021fcb49c066e5e754e8611e6ab3dde875e0d94bb5d8cf072b848a68086deb59b48cf43d5182564189819194b2b9736a4be7fbe6c9c3d1baa17834a9cdf8568c0ab863104e76a5b9aa6ecab786ef9ef518affc84a6ee4b3f9823b7f155a099e96aa19eaef61893d8b25d97f666153f0ec45fcf42474b3fe1dd9168e6eec158de6d43a1ac8024933ca9e3b436e7523624ae5238a655915595f17b2d558ebf498b5c9d592884d6c03f353526df7f5cddd40d5995eccbaebc3df2ffca2a2165358c5856a0150ec298851d181a85480bdebdc7a6f41e14de306b59435dd9deb786ae62ad82e60ccfc31a825514961575b4fee18a219f07ed574b292d6f48fa862d32a63528774d6c94ca57331ab178fc349300a4ea761520fcca39e9aed6d6ecbba99ffd6f12a5cee376eb3f30b85f8dd8ac5b36e7324f9532bad9a54a65b35e30 (by decide +kernel))
         (checked 61718 782 0x5d5b841e60969a850df3d1c432f6faedd198e503d2236254de64caacb702a150889ba97c8655838fc2725e1f5ecebf847ce618cd677321a3c7b3ce118d24e7c7f80e0f1b96a5e350457e883e8328465936c080b308024aa7fb4679be55e509e4f035c4341aaa838fa68da9ef042c82ac0488ce6c110e4429522665aeab6dc7243776d943b235afdbb8194de05b9e8855c305652ced7dce7861a58019da9a08aa732857fb5f181fc9ede3f9eddae21c16609d6c8796c57703c0c5dcfe391461ab866a87c38ece7a053245390333d6e22c1a905a31cf64dab848f13dab790d8afbe6b4f8f4c0e9d5b52ba4ebfe19612a40380cc35cb4aac17a8221d025e97c8d059e2892c8586786bd346b9527cd96878a996071931041c336cfa29d9eaaa291f98c7fb69ea55b178e14f6ed49e216e2265e33a9115a431271067822deb3941291dc63a0caf568b8dbf5e7cde8c96b3367ddfa809a2ef68e70a1c8f18a4efdadf9960bf52c24596e2955c333614b4a544f34442142c335aa17e52fa273217caf2f8199b7565c01e353ddf39ebe25a3c597ddefacad0d134 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 62500 781 0xdbb2085adc08124620de30accfb82748b13ebb899d5e429d8f1a73f1eee9b2d5fb15026a243ef537f18ad7dd8e42247a26f31bf4c24771df1033ea8f1cf2368c20e778e5c4e28810fc536765847305db04af62fc2d001de7e7ae7ca3731fc918f0876e2f715345215906f2a3e9bfa0bbe2db96d667c2bc18edbc0e2f4e340007f1adfca1724ed39f0baeb8d28607e77b7b6fa67e1c76a9b5d41572ab5ea2e2010d8822dc44e68679d3502508545d09976666d29cbeafa328d18d391fe8caeed7daa28c0224b76591502e904df2641839219833b8126916697048fb929fd82127340d9b7ec4652e3a33b67b7968b723a2c1df1d7973efb6c43e75063d2bf901977fa65cd9572aa2b18be5921413a784846629ffcb2231bae59d58502222f6da29a6c013e9b2a8645f4460483fea4b95571b1a07a681677adeaa35ad306fc67f384a6bccd0790aa053dc2ed4aa713518cfa15ad77f2760959d8bd4a37e4e71aad5f839883d6f72cbc2187cfa18139ac5a5e75fc3adf98aeb4a154d27af67675ed0348d1c05a39d581ecf5984a62d410184fb436 (by decide +kernel))
         (checked 63281 781 0x36c5899dd267882528a0fae183210db5fb0fb66a78648060651f730930c08541fec5687c5cd14ac0f26d9cf562424dcb02e20f6fac3c4b5a60576d048037afb41b2e19116f9d7a186a5aa8f938840cc81d3ce1f046521502a702715d6f68111ce492cd5081235d77c79c0d263697f1122cb321f632e817357bbbfe186da13493335f0cb6badf1b7d2fa099426b10ae121b6b03dd9bc9dcab2007207f3597160254a0f49f581195f1980f899c437793921a18efa1e398b26dfbc0048d9fe2fe75db1aeceb34c3b69462726c97c519761430f06707db099a7526162b9c79c05e7ae6ddf94abd82438bb80f070076921354ed417a8d996f8fec0f7e867977479e9111c4d332e701fc3ae7f62f3ba79c6dbb17bf3262831006e344eef0a500fcfed9f6c65583f8314201ccf89d9ce69137acb21f7d19a79b543fd03420e8d038d74716dd5cda4175d416c54edc5446e2f53ca9e49d733be6fbf3c08d6011eba1b796a4f6f04070ec5a465e4a973cb713e908d9a2c313c44a74792bd7ad46629c4efeed8251a4137e6c66db32d0785c19bfd3b9 (by decide +kernel)))
        (merge
         (checked 64062 781 0x188c85b0ac102a4f93f19a17120db718312f0b21d3a9819d99ccada4d0abe570344a74880b74cc7f4e9ecc8da2a958c386d623b67dfb6221e9154cbc0bb7d9e8406011fb3bdc5c7c66c7af8226ea9c64fd76c04c65d833062ef4958c1d1b0d652bd87cd01f9c1a1d669ff253a1a765d371884007f756b4dc629f0331c59dafe40e6a86dca6f7966d2bb2dc87c80b83925019efebd06edd619ef5c825e2eee31f40a5af993fbeb5640608cf06ee1f3b51e4d276dae672f4c4e384eb7632a2235a175a505858ddfb460942c83e4c690efed382305c9e031fc0e8f4a059cc08c62ae8d87ce32a70cffa8dfe112cced842a84385d7497669ae4cacd68f37e714e987421f1ec0cc0a0e2e4cfed3a8223164e4673e09e62980e6c42442310a501270026128b65cc34283c19ffa0439d1f3010e901f2a895c5338be7b63b7acf94f34277084319bfee3c5023de0286d97df4b6f37b995c463ea350717952998db7f29462d4c4a76dcecaf02d4bc54a7c5eb1847cc4e07eef57f118bec27b4164a11667f13aed2d7f9759b18d378f3a (by decide +kernel))
         (checked 64843 782 0x1c5264b55df871512a557f74c24c3679f7f95cf087673158ec24ee15983d7032c1068c0d1293d5d1d99cd83b142a23828d2e326abfbcdc8df9f21ea80e08a8bdaccea304c5011a1dc316412975e93fe8eb06d3a12ae04562380365bc9b390da7892d50574f81c85568b53bf1880f47bbca843b3d21ed0ebfba62205560518403504b9eabd686962b87caffd2aae25d9a79dc4acda69db10ba97a27469d13c8dacfe0cda6a9b722205cd70c42792ae1a36d504ba295241d6750c4c6e99c681cf140ab396a678a29e68d4342b6d6a9424fc61ab645724ea6a3ab2fe5bcdd9dceeaf28468c6f3368890a1d4084363134714c3606b33bc3e2d0f81bad3489c6bf3c7f6c81300e3e7a6dee0e8e65ae3a9fa32fd08a08b28604012141f2b4f2c00d6171a7e465e797070cf3b15a2a6831b811a7b7f7ae117b5694c2507275437dae03ec9e9ae8260f550b41d1032dfdf998e245d0b83d26aafa92d5d9162b67ff8059650491d234ae48cd2e5635c24a03e510b4a788b6aa65d4117c082d86915a3501b9091bd2901284068edfdd532305fad430e35bf292e3aa3414d1e02ea12e1fb7214ef6bfa035b30 (by decide +kernel))))
       (merge
        (merge
         (checked 65625 781 0x1b438e9faa2637321d161c13174ccbf164f9f02a84ff898e835b48dfb097a3ca05d7387fd9ea3b3e5089bfa9788afbefcbd0e1a61bd1daaa050a94faad7beed3cab573069220d7fa1fe2ab002e4549759cc4876aaa0cceeae70ab313c1422afcfb0abdb312e5ed13cad951c093e62a4615ed01fcd7a98e1438646d6c4150d2bd98169a457eea4b1bbdc9f54b470604ecc64d82a37be04240d448452e04d28d3deb5786532d217ab556817d8b7d0de7389a3dac5226eaa31626e5a45110eb66f1b2e17618a2eef28361d0c004aec291b234e6aadc594d20f446cb28a217f4d23200b638dc0c846a7e8a136ca077d17aed5928247ef2b44303888456b9e569c5ea765680406bce69fae9eca83fc950404fe31a6cc28f6d152d6ff385c71de0d8858664e6cbd1a800af79a99f909bf5c2b46ed5e03fb904ee27974a7bb891a02069fa6ee15853e0304b101b558734a4b611b62d5f0709dc96d9c18037b17e5945194b32b6f084ef928a9025f2133789133105b0cb501a84a5b5980eca511aa58851fec34108f5ffea5aa4e84042ab5f7065132654e45fc01557c7544db79874d935db2e9d21e (by decide +kernel))
         (checked 66406 781 0x1d607cccafc6a6ba61ad49b117e6107a622f8fadd8bfb8ac36df7710a44f7af040d860c22d8ec94843533cb89c5d5c7190dc966bdac7e17af77d2c43c2d4dd36c737ba7049ab145ed6f74c88edc0c04acdc8af6aa2b4789326c28cac38afb36942fd4995ce98fd6c6f37453afa9b50191f61816e70f551a7d674ba85204bf77222473ace3719e2b40bf6616ce290621c6b7e410d42e0913b6c51c9a2538a60168e96d39a794701b8f2840ac97d7c69abbd9da975adc52a65322d7d7717542bd8734bab6b74daa251bb57de066918db080f09d63930d3d503e8e5c5cf4dfb9306ee75d29dd077d26694350d64795cfb9578b5c70dd5095a0680e2cf2612bca3af385cc1e5e029913fac6e0c10d9c4258ba1555d081cf704712eb1c35522122a6efb29f88f643ea2c51f44d176a302081736bc19231ecaf03c65a0b25bb80235fa3f50fa62fce8c9f11e6fa18bc834ea08bef3558248a3d741628c13f843dfcd5ea63729e42fa92c965af7fd04b7cee826cdd8a41c99a0a674bf7c68f24b89a374d99c3471ce9cb23ade50aaac7c182dd0ca1b0cbfb6a7de7ef392aae (by decide +kernel)))
        (merge
         (checked 67187 781 0x5c0d83863b4370507a996e4595bb00f33e6cab3f1a85d1a259707ca618116ff531fdefaf7906e365b3c1d1a1f0292977b3a6ec75655472edd4575ec625d6d170eac710012124656bee4eb460125903a4e8cc7d987c012ae9cd7e81fd0973fdd780a52c4e24b6dee84961ea7e24e32f7689b1db0ac240d9c67e6097e4f0cfefe500edf7e6168ceb23605c74f1dd1db812b5d96f42e803a03d15fdee5ee011c785a33087c575fb7fb5c75d52004ffa0dbc57369a6819f69c517c0d84c7c6064c18460b8d0547f420694345eae8a327aff9f3d1e455d2c14ef9f0b5cb969adde4a862894e9262363063c1acbbbd035c74775d27a993b7e09bd834daf89e1f8c611e8487127ee96fec7e168f693d6c96aa1ecbb284b99e59903eaa4450c11780c769ff95b567a3d3025258c2f45eafa4ad5bcf1978703b287a35eab7ad085c1d61d109f09a7eb42199f64fce8f1613120fcaf061167dcdd3d50d4012742d21d90c2de602704f692035623c36e7d538acf40371cdcd536e13e6845f471ab731611a2a796f510a05782c3c86cafa5336119e03a1b30f17e16b976b564685483203a86b984f66 (by decide +kernel))
         (checked 67968 782 0x45a37f61453649ae4b328c7219f8183c5df89b06162bc6756bf0390cc987be34194dfd17fb0079963c220f54c9006aa4cc62ebcdd0d9375072d9c247b2a92ef2797bc91020ca4792bb91ccd981658619da010d9ec0d33098789f091f0d8ea6f0b06048a37ce24e9932f7812c5ef2a1db06e9db6964b877f84532ad795a87f83439c533d8b75d4233be44b74423bd99ddd0a4bd7f8fa31dac8bd33035322cfdf368176e11d9725484d1097f15da3306d6941db49e40cc73a0dfaa974add8c7c54ef7e3a01ea50c1365cd27d05034dfe9b36690a25f2b3aabcf7bc07c8c6360828475b10591cc82e492e13b53f192c4267c2470ecb517d7434529374bbc3af68f9f0cbd888c830d12ace8bdb5280ccc10ec9d277c44433c8c71aecdeb6d8c7f7f5d391de601bb188ee50bca54126cd28165e96f0725a6e5db88f42e1865bbeadf37b9d20f3250d1850f6eacbb2d495f060438156cb24ddb452fa2ddff81ac12d44f3cd4cf4ae4fdec788a38c19dc22fb2345b8bf5d93ea3b541aae3e41835078e857d3dbf4e4b16cc112f010c0e7d17c76fe71c5bbaa3a8331ea03bc (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 68750 781 0x7f4a4592bbbe68cee639bff97ba408b6d5e6338af2dd55cab71033c953886e6fdc4dde4e47831ab6db4e163e0d1f0736b10d44c5cb6daff051a7dfc4848735ef650f5a227adfcab74dd7fb4aabcc7c9d38aec1fca047771a0b0ec93c994772b08405b19cd6912f3d7bfd58942b7454f609d9dec1400e53af691ae2ea2ac1df0098827a7f86d975bf18323ebeb39f384cbf0c886e808409e30659719af382d067f6df4f27dcc113b3090fdae7d92ae836c315cd931545416aaaa856b90f14a2f2d56f6f582909dfb629508ea7856b212144381d410265fca248d65887200502dd2f374ff49bb5bb82d6c4ef6d4c3108f27864dc73a3e248a1b94ccde9e3036847775f148aa3601ae1268b3570dba50088010a8a2d13cedf78cf9572dba9c66d0f8cf5b2f2cf0874194f56e7bb09e1f18c6b8e5ab167b0c0ba8322bc17cb51b09aa15f9153a72822817c93e508604eeae479c6554c297684f5be0df6286d36a9f108e7428960304e44b781c2ee41d98c0295ed2a6b3ab73a070e40872d5e259392b2d84a424b85b6cc94783f0890c68b9b76794bd27b605cf803a04a2f62bf99d19056128 (by decide +kernel))
         (checked 69531 781 0xa52b3dd9f0174da844174d8d49d5208a536fd5842cbd8c608352d83d8b7f00ee53cdf912039d6ebc4eeccce98901e283fcb96f3cf0cbf48db749ca2967eefa9a8e6805e1561b477ae3d7a33fb491459e073b9d482acbfa6a744cd2b407d166ec40b8e2d73c68a88484698edbed8b3658e22d85af152c6b7a0b9e96919e0ef60f18d8cc82aaac1c838ffbd082c6585464ea2a52c9424325a356c631054b93887936c7d5fa1fffe15c21315bef9c956bad402f9665114f24d9115062428a49d17276cb56257c5cea102dad5ab68a13ea999f1899d2c2fd156af3fda303543e701708c9cdf6536f4598e6dcd7b282cfe7f6b4c8c08dec695f1d3dc546e43a92447d9f03a36786a50030e1706ba1cda2fb7d0c0e653234e7686dd1e70efe23780b63468cab6278b0075e2975c1993957e2ee83446430d4f5884d54b9cbe645abe53a1770bb5ea211953348768be1b416e4f10907353f1de5ea3b43dd48e085fb98e8db7dd5cabb9964af191a54a7f193504c1a61932f8d633fbeb025fdff895eb9068b9ab397f92d5a19884ad6a03b6efca64275caf35311ea4554a82d02682fa597228d2bfa6f7a55ea024052bc4524e443 (by decide +kernel)))
        (merge
         (checked 70312 781 0x39632ae521ebcc7926e95e6ef328d2845269a65c534e364137b41dcbc18c3f674b105975b0563a2a48c08f0830b4dc54f44d01c6f51f820ca2c175df7adc4c71bec065b37412e073773b0bac65bcc9f8d054c40617926fc57b06ccf9a21ac3a49e8345d68340b4671ba701e17247c53d48c714a1a6127c976aa7c65a6e4d91127144d6fd19b6d654cc95f839b0d9da86dbbfdb820932bb5089403ecfe0676117ae151accf2439a9cecb72683b5fcebb970a2ca326d19c8a91e4cf89a7c4295b04051b01a096c43828bc416f29502e86f52413cb0582c4ddb9b0c2dbba6e2d7829c65981fac0b8d2e5bb590237f3087bfe0adfb680be31b8caa2b314ad23e2a7f67a93479299ffffac83ffb31a6499aee19e4d6fdd7c5324680efe52b143d73c65d770ccc8620c01fa5e7fbe6fc8ddb144c9570d979d500c922745bed40bce57186c4e55aa8b1d13421cd542d27403990d4180429dc36fcfa9fadac5e60abe726af969b2955a0cd7579b8c065c182ea7f93507aed793162e127c6946591e9f5b78e85ea8a59ad7fb0b71ac852d876db0bc942ad04bd746efacab2dd6cc (by decide +kernel))
         (checked 71093 782 0x1dc7632468eb89a465f3bdb4f089206023e808c8334477ab415f142a9d333d8507aacc4d9724d041ad3a68dd755588c2968907f4e14ea61e18c5eecdf143570dd5cbd802edcd6245df9ecf697cb12f52a0c1f52b19e64e69cdc145c2de28966b70f7a459380e920c63afc1ce62725b0e9ad618e6780abe8e380a13594015ae4c0311fa2de97775928c38560ddddc36904f9b3c15f9fe782ed5461a0786bdb3fbb053b7c01a5e148e272737b7332954cb0e17e61bfc2d60913611ba0740e7e44843c62b4da6ccfe5ddc495f0bdeb8a4a225ea9d67cc0835a44a98e937e07430ccb7631f207802496d56be35fd7bba5b69ed8faaa697dedffa4f585fc7a01284a495074b7f2b457612e8bc422124b77e2ec44dd6d2370842673d0934dffb9b9d9b348e2b037ad7df4294312d76fd9cac8730943d3a56943f9fc6435c4ea4a21bc8f0bedd13f96f3f83fa931cc846a4d27bdb8072c498accaa0556454404b69ce75ab9281c6c2a6d57181b1b5ccbfd77bcf25f209488646f8c8b9abccb72dcc5d21aeb2970a3be2487158825a70af80c645bf9054450176c082180f1c0a5a8c1d19271c06c6678c75b28f0172b61af38ea289a3469 (by decide +kernel))))
       (merge
        (merge
         (checked 71875 781 0x322ae3662428855266f46072a34d8608802bd43f71344c4399ebc02b93d7b789c4fcaa8bfc0240089f24821132c58089f1f505398b4ae759a19a18ade38d65f0767fda0bb2e001ce67594e6f68477ea6c71cd5cd1116285f4611b9910f710fc2c7b3528e128264a66389032fdf998266b54b9c5e0be5aa35e139f2a55159a981456b0071c132a60e72ee9d64cdd775b870c83080d8ab2a9c8dd8b14d6e098de460bded9769607891b07eb4bbbb43781155d72e3001fd7e45c88b30cc520ba96df7a782bce3b49426b6eb54b561f3294e7bf1361614aea06109d068c15bd891e96efa3da8a34cb84c47ce1e289882b4b2b6276e66f630fda1a0a4001f8428010f8838c8c4294c53daabd1967ae605515f8fb912636034438ff2f4fb2626e9741f061c888d75eb8409d96d9eae0845da4d28040ce55daef1bead12e3245a25a675e66da8b3948d11c68031f0ddf96b7b0f26650cbc6fd05a5ac785ebb72a5cb973a5ce669029a514f011d0d43185426740cc10839a63d32593f0157b01e65fc1f4cf8833424867ae3f820535fdcc89791ddf658c40e47acfb636a517d7e478a9598 (by decide +kernel))
         (checked 72656 781 0x22f8e83fa96a123dc1a885761d9396817ac4b21af11ef455866f8299ed4e4e749dbf027473fb4acde285c7acf0def04c2a7696ffd906c97d5e2aa7dd3fe2f8f1619f264fc559b7794c9bd3f3378126c07173b8f23d65da2bec914d67b18863de5138fd1d423c95136c7188d698bc725c187ebd09153301a6015e597cedc70a1abf83c58fd109f48bf171e6d2b64d89eb8e1fef66f7b26a0e06203fcb83be4bc386f772cbc4681532906bbbf73fefd70ade6b539c6f15414f0fdce0c2036af240c290e75fd15a8cd32aacfa21b5e5d11911a6230317e85a0daeb785709980bfd85fa0bcf709999272303df439e1ac7c33aae77ab69323c1f64dd2ad48ea74cc56381c26279f209b58ffc79f991e2d0a5ce071ef38010525788057ed406c858ce0b4b4f28043a13de6b204d9fa888e9e4c3ab611abad935a0e860026d7a85ec8dcae6b71738bed859cf792f776e917722f5515cbed6124384216408f999c41a93c3da2de48c0d7682480af28eaa551cbe11231ec55ef3a41e8c974d1df83a2461a88bd0e4af8cf5fa4f52a388bf14024a6a56f3049e6adda0a6cd7c3452b4876f46f7c458 (by decide +kernel)))
        (merge
         (checked 73437 781 0x37080f34d7ffa86e7f2a6fa9c51891cbf9a512aaa61d7c34b2d4607c01310bdaf7df2cce797f6e9ac09b2ee6e6b4292d160f7a8a897e8d5aca23417e984097ab3f907466d9589aa8e8bbef67b73aa2c68658f0993a40eda0ca207e97cb1f085ac481b5b9240921a4f4b5989f9d7e70f42058b10042d266c29d1a4cbf45f0eb263bcd20faf618066fdd390f39ea67885080a7860eeca3db590245f6bb9320d9bf492e36c152ba4f03f7adf39f63313d62d5c65e4c513270eef9f3eb39d4b5c21a25b435c97d97332802dfdadf0357102169fae341ab7f0a9c1d535e7dd9f1c3022fb68ad45fc6942e6d675ef0f08d307936c9a732c4e7371e934bc3f396cae354cf159ac1232ee3e86d2f5439f85a6d95eba9729c2c70022036cea2a90284832c76bb86ace984b3efb5bbaee6eb5d3187c9130a3837771e4108c74b359414cc1558ea199cfb35db922deca2d4e14cf6b5dd830b9eb99f9b4aad34afa289c91e9187f81916ffb004a0b43a2c447c35b64c18e78846903c962170665e7ebacd3ead2a4a9279593186144d3e9bc95b93a0339e2c084b73 (by decide +kernel))
         (checked 74218 782 0x21859b519306645cd1a72a9dc11c4daef2063bd27b48d195cbe232fcee33d5f692e23a4e78f6c077e0ed39625dd6e211b565d5f89885cf481826ea9215571766bfc25729e7a43e6dffb4558a0aae9ad015f833b1ca424ba7fba4b6894392a3be333f8a3dfd17790b8159da6fd7d510d235d139db1dd91b700fa4685267ce3c0a87667ab0ca32d3f6c3ed5eda1d01259fe2e8334bf725fc2dd8e1d2b9adc7b864494712f8a8bf13135533a0f33eadc50e52bfa365025bc134f4e142546152866b2364ae56ccd7fd175f3aee90dc3fcd577b8ab9d0a34127b0dbad4ccd72e3677f7dec29a69fea66e46c87424402012d1a038fd18d5b629db7c889eedce0fefa3dc97dcc95002efbe9ab9b71c4ab5b3ae36b62337f46e00232a9b1a7d4c91426b1d3ff25780d3ea0d2aaa393065dcb93c673b299725cac0d936c9e26d8d91ab01bb1870589361c7463d91ae9ddadec431ec1c09f16ba487d5c5b022bfa89ddd24c042df7558b288a8f0e1f8c5b4e7587af2ca89efbe4dbab0b3237a0f2582d6f60fae9a76a3c07da12f9a1f9e8bf5506db2694216b3f65cdfd521751c3ad (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 75000 781 0x1906a08de20cc8fc51c674e192615d763a014c100fcfea93fa73d766f9dc0fbc64facfc4eb8f6fc8b1e90a8bbca5424c066d143913c718469c11cbcd702e741058e4b4091e96df38ac823201450675f0d075352ece2466f72d4f7db0f3609e2b4d6496d7d4350913ff243927adb5aacb01fedc6c0f8d54dba18612f650bc1cf45af0d0dbed585f533849bde7e8d72d52bed622488529300240fe9a3931f43573317de7a6fd5e84c7ec5a707d3822ba8d2c5e2d1d14f72ab0ef1adfb68695f31761e6f8af328fb2c66e475fd3326c355920a37fd080fae80d3af71e77a2631c31259d6a96f361a14344c37bf281417bfaebdbfe4ab0ef272a2ed5eb5b5f87f3ef29ad0951763c666fe9425330ba289f6d6cf6d472fda2be674153dc3a528ca5b2d3beb3c7bf8d13ea13d8abfabdbb16eb0ff973a790dfd92b00adf4d9b36164d2fcf980720b5093d68b6b7e9b1239eafea7de5b3ef23ca72858da0da93c9032f69abd807c49784639b31aab66351673c60e1ba9f2f2e4e09c6a9982b2fd72a87360b283097c01fe1c9a61d54ecbcc6d290c004325f3afd19631ae7c0b (by decide +kernel))
         (checked 75781 781 0x2280aa80ded7b192177347bbc8e32af9ce8bf8ee9545070637f9369509e6d540a9bcdf12e8cba5e0b73c6bffa41e75e047da649cca451cf856b4fae3ac0f9f5cdade6e5ea0d668777d301a777c96efa60ece59d005ab6f01ce62a635d6687faab34ae803f3230528b889a81fd88def9d4169e90a9f8e9027df5f3c664b54d8fe271677fbf7380edda61af330a3a8741672bba273f6cf62ce2adbdcb89a215d443ca739d3045ca68e9f507f357886af621e016463c1db48d701d9b97609ea813e44c0447e9f201e293432f516610025a905cd437964b3530c952da8f869b898237e27c641ebfe2b00949233f8e6cc266680454185f043ab153d0f0ddb238c8d278b5c5b133ace2b79b2d6211a701b11a506f1f4b27174ffbe77cfb8fc7cabe7b32915746f427815c4c2f98ee6c0a6362e27a91b63c25aa3df1b45d85c8ab5438a0083d2c0b07abb51f8b871a0250208f75a5b3b9f97028f9085d85edd749f1d58c480c266d7b06be19346371b0206b0aa32beddd0593343fe87572a8865375b8f25de9ab4c9996809c4c9d9fe045b490bb93c220936070e5c626aead50440bbd7e8e8b9df9080c7d3bfdf4c13f9cc7986224a29 (by decide +kernel)))
        (merge
         (checked 76562 781 0x10fa42a33218790bc453bc83b8b60ea4df0c86623f946076317aa74d5fd552f9241e1af00e43c1f67aceb205c7219f24bdfa7f82b9e4ed85c6e9ea93156c01183e8f0c79ea54ddc9f6caf8cab393d5bef48d44b7b94cc09f1940c276369874262d29f933a72091b97769a52679f35a5fc451cac697f5cbeebb70d47879c9338b2457d0bdc45ca047380b78473e617a4a6e6d70641a8d0a767e7530509b6697c5a4615a3cf4a8d056db6b712d55821acaf06497bb89a67c9e73ae802c743e6ffd5a4886ac667e4018530ef731f0dd0b2ac15db700a80eaf89993a865d1d44674ce1c479d8fbd34257550133c0ccd833c48c10c7dbafc79ad4e486d65526729a4856f6358ef118f756b0ba6043f8f91069aa0bd5a00b1a27883db311a3c2241052a14ca74f920d0903560cf9d97a2a817fb0224ea0f9250572fa072e50540d53fe0c1c8847d691c8fdea8d0e16e529c6f454598f901acc16601a02fa5c8a49f4d2d4c0bfef2126b41c3e95a9dd12a7cbe1fc9e977b729fc9a22ca868535116f5a3bebfa04d3356efd7dafd84fd792c4ef6ac73e374ca738e93932c59d8b252b22c88c86e13c2302bd4ea7dd5c6fb2501 (by decide +kernel))
         (checked 77343 782 0x6df1bf6f863cc6f4acb38ce179a88fcfad8cb3c59d6a3d68c661c8fc6c0c94c3284047213641e93273cb6208e6326d38054e12c2449d755fcc2506f130e16cb9cd2d797409f417188b82adbc5b1c8f5e0a79368f00a99dbb6c9c59f26057135b29dc79afd85a2f1ac32b7345445f4bdc3ee7bed0ffdd3fd48c9938a639bdf79d0e1f3663491a43e524c46335fc21ae89d608fc834f9f2e3ff01383616cb48c2dcbba857b439aa4a11a5d8f84f17a510daa986cb1efc402a346ba91824f2d52e090a127ea6169a4b7cdc0c460670e6b0b4595a81dcb6de0f603eb2cd19cebbc36b709b51adc6c4bd779cac394bd151feacb5344a079007bf327cc5a4b1304cb98c24ec74518428ffe79a41848f80270b21a05d0773fd93eadc066eeca9cc2258279ce0de093105edac40e51686956042d782943ab8ffec19b6d950c420d4bada7debf1261be969c5ed86da1262e00fd4daf4cfd5ffe5f1df5b25cbb9245826aa6124384c9270215b8e74278f0b9c5e30a545433abf2031e95ba20a275f92762c596b273b8981272335bb43fc111d452e10b923d1b17e8f1e079240cd4b4f58354af476ba5f837e1d837fc4369c1 (by decide +kernel))))
       (merge
        (merge
         (checked 78125 781 0x2a6d9a9cbd4234d8b7802304562b36e9e12df4a5bea5c7f1dd887a3f51028cff23c1c180c28b151b0e7a4d6c349c73568e571d7faca627412fa4a17ed099bdbc60810936b29b08860387380c1c3c07916767875b4273c30b280e4bad561457b5afd7bcdbba34654c9d616eb27ff823f54c1ad3832d2b97ccf7e3a15f8d37535a233191762653f11afbac15a480a5c2df1ee94a0ccb0018f549b72c0f4ab3b2bb224edf6583621d69d37d1e2c8a6fe5df180ea976d2275cf493ffd45f5ecc727642e0ae0371345d1c497c6944002ca44d3b418e427bf385a969a7699666241947443bc138818b1b3cfc2ab9a150058cbadac214a183ce0dfb996e4c23ca3e4071d2accf2beb898e03ccb1a71e813c17e9236b64dcff1ac89cc3d9499087c81398e142686a486470b68477b419a37a00347f1f0ba2fe54c4d1358ec80af5f11c4805e38cd055490735ddfce924b1c09af0e57a20a1bcd2aa307a5f2eabc991198fcf473e26c0e9ceece835ca1fe72bec094df759728985a7445c1eebe29b6937ba88b2a6631ffd5d2ab43d2ac02953252c76f310f9f3bed01bbfdddc407c4061d68701a5c9e851ab05ef (by decide +kernel))
         (checked 78906 781 0x4e2987444f582d4905041f49a492803581a6306853310872af0d4f4a7b18091b8e2b7d7d35aa761ecb5b7b98dec9bf14f8a4358e78620bb1804ff553614187eec4d86fd39d71ccd8e8223354976fa84dc5199c04739c75755e64cc903812463b25257b450746c13640e79c79d5691e257a4a06a3940a0dd2bdc277457b2437f95c733a35199e30bc05b7eb1db2da29c64a3a61c1a840836001672fa8465f2a3c049ac62ad1a86f58db59a14e39f58b2d5d7c221e00af687db1773a618981679c160f90d78b53f633acfa3ba71ac202f4df0ebf7109c5ee0fa656360cb630868b2f320d99d5c1b77e2b9bac4bf4ed28d777db08e5690d2b134c3bd4bb416e06b9af4ddb6733995bbf3686cf03a7ebaa1a86787e2cb74ba44aaff253fe82e7dceda9cf16d1ba70f2e66416230e71492063d27f462d493689dcb8610a3970f441a1d3e1159a19ca5e41ce59069d72a05bc3af122f1e42d7400478a63c5ad875effc5fe56e6892058d46c0316de3615fc16877bfc72b6f9bf9ea0f10d31bf5e28a20c6b2df27d977f0fe3cf6cdc560e7ad678476549d4be845250f53c4a7f2bce (by decide +kernel)))
        (merge
         (checked 79687 781 0x295edd7ae00b6a13d5e93f37240b17ee2b2afe786bb15f73c0d67f95c466e4777369ba6af789363194ff8f2c685f4af9a88239a16ae504bac71b7752b775c0e0cf34b27da89f724c50c7d30f08350be36d5e5b6415079e931d0d0733a3d742fa36a2febdf0085456f96ff1f8ca5d809b4cbd449617dd355afd56e8b2d2e93b639299b8b973b8201a83bb69b6c24b5f6716af7b89eaad19157615b57ebd4571a3a3918cdd0f52dcd03be683b8f0807bb1998adf9f6dadf24c08072c4d4b516b159d5d9ec82f93fcd029cf4f5cbb2b355e275962d1d4e9488d8b8a9a9194d1d5a7eea5ef10364a06a71ec750e9f7f2d7dca0b699b60571a8b0e1325d76b52be7136f9b96e515d4cd84809db85a9675f41ec8a296d7cf09f8c402b9f141a2940786b85d74d6439e77a785092b8be964bf277706a62cf5a32530aceea9105f226378d8ac1890b1f55f6e25abbf6f5cd605b2231f141cb46bb17a90947c5cb4dcaa353ea6182c7162e70868c6d35b47dfd73aaacd1554f780ea170ed5e063749a7b6292d90f7f2c6fa20e7dec97a6287a8d65cb834f25eefbcdb4681dd060a548c8bad2f1f6050 (by decide +kernel))
         (checked 80468 782 0x180782256eaebcfab70a067f1eac00d1847ff9f0904b899d5915d3fb0f5c0c14e333ba23b9af1a2b67db8a78af6d2e99123efd4301920fd2ba3aec5fd1b3b0b21f3cd1ed5761a79b31de3ed923b762b8c5caa2535a63b10b85dd5eecc0b2b92742c8d6ee299c5541cd3bffba7ca5789f83bd72a3719a009c9ca6bcb03db731fa4302371503e80685f175bfbb8363db94a2f24396d42fe8fd175e8270f80e325b6d94386c3fa4ad215e18e8a53a8cf622100a42a5d9086a1a7ba89a533648a27eda5b4ad7c606a6e73ddeb5cbc82f3e32eefd17a7bc2ba665d22c20bfcdaf0fa1f60f679816f7659e35f5fabd30f9bab46f1c83b0830cdbac06c77edea51c1b541bb7b81f38297be99dd66ee16f12df1929a993d11101b2a0b1f225188617c20035bd5765f68ff4ccb95ac8a57c64bfe0fa421610ba39ae16106ff7b40688bf2a19d9e86abd3c5dcc35c9afc569f6e32763c401fbdedc8a6f0305691dfeb38224ef0c8f44a2498c72594eb9e4b118d96b8a28e64a4dd7f6f8d1a49d8fc67918b72c9b04022123ea866ab3ea9db31db46c9f6b40f12537e74b57aef0e6201e25 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 81250 781 0x650f7747d5a4ca0677d295b14f7f3559549eb6dc2e4d68eef5aa6987dca788062248acf104beb53a16798c08b04a40f46d3acd48ab173513da435683bc423d0fa57aa43c7df4ff25bcad76efea09d3dcade32630cc81569f803187a93435f8d1c8c361883dea5ee1606ba55c7d2979a5b1c67d1c0e1b9a8bd65fd31ae80259ccf4a0e59ddd9599c4d3faef9e21d339229ddd2f67060f24a2877c2668559f97c1966d8f387cb0947d356522a681db363276ddb91cc1e608c6c1eaa0b54c4b975535f31cd07dc4b005bae0d70099c34ab101795324e5b423c6bbe3a27a7ad1228480c5efc85ca6cb320a3e1bc36ca98bb385b6a5ad05cda6be13032d7b19bccd73bf488260681214d01e0f99cc630ba56942d4a73ac9b9729f7f0dccf74545c6862858bb0cd1bfe92c84905a153f7816d177e66e8d538fe8f569e31f37167397e32a7e7ff014a2312636540136c235ae8875fe6528938c2d512b0aed4cc7f2a04b88bf0e30ec0158d0d7879085f6e1b2f655366efce79568cb824af3ec1d33a6c0f19042392d6647750a703ec2c573b17efd83c9f0aa20f69b4e8f748800f109dbad33aed074bc1d11d1628de1deb4e3fa440444fac (by decide +kernel))
         (checked 82031 781 0x239d47c84022e40e6d2d0e54ce9431f05a7325fa6abd457bd9bdad572a9ad5005e5b751466647ce6f6a9d744d15b9018300c958378703141b3d2143cfb007c35491ec8d7a171605d10d32278e43eeb2d1894465fa5b2973257f3c6396f96b255b974de4456b124d6038f8f6a2925d427c4f274c504d8f82ed76d5c1a6d0514d455cb80edb5d785d5fb03a4111135945a05af71300755c2179506885f42181b35c16637acc7d10e318d16509ff5ecc86c360f7cbff6326c92799649338230a93f566ad60e07fc7dd38dc7d3ebf7b78d9426fcf6cb8dfa2b0d761966e592b825eaad6ec7e65eaf6cd768c67fecd5c37725c1d9c2c694f7566ff220c6f6850e9980dc07cf15d8f5ff0ac22317f9b9ca560876e948ba1add9561a9abb1a407c5dbd2cb53725f804600334a948201034a4a14f5a0cd869302f0ae41072575c806811015db4882aff56f1b3fff1a9005bce17097042a47e925083430a840361475ee65375f5d641f4cedd04cc974a53c761e0a8f99f7c11960c76154f0827b612e9d15712afd6e09b96aec1db26cd0d06db85f9b0572f23da26592285f94bd0519d59232053ea6bec4ebf (by decide +kernel)))
        (merge
         (checked 82812 781 0x62fe0f1d5e46cee5eb1f6c4f5865033e9e011c6e44ec73e06c8c270cc4644d4e37d0bf83c06101e60600842f756b028970079574e3e21e99dbc44f11ae194207aa6cdeaf39d04d9f109f68eb3fa20167517129d904071de877b680da76996ffe417bf7046a74eafe61dd9386e7c6c40740a3cc424ea59b4a40ea505601bfe2151ad46d12a80b6d88a574ac9e6c1624f2132ade524e9c406bdb1c1bdd321d5df29614e5058816cea612013c7cfe6114a3985dfdb7f995becb136e931adb7b36b52d58cf59d52041fa5cd9ef60c3b7d8502df55d56f2ed1018d9941fcdf293eed91fadf43c242d7fbd441083f0c78fbad53dab744f02e37bdf571b452e8b4d22184d7c3fd9a31710512122c1821eb346785d57f3d16a0ed983951edc086e8538cb1006ce7af051b8701ed5d1deaa685eeb59ab50be8fd52d6032e819802a9c3cb05656e818740c5bd103345b833b46f12290a53c2166a11bb0e107546e2bf5abe7423f1aa60fd057d3b79216ae7a97df3d9a9e7489e7e64afdc045a962855fff2363c7506dd91e68f39542dc414c79be0d7a358d357c20aa70f0806a28a1b0fc97c7d6e59fbafd7 (by decide +kernel))
         (checked 83593 782 0x3aac145d4f7fa1fe2707ec793bf1eb2c0a96682cb975d10f4c9dd290c4ca29a675b580aff24da4b95b574350131382e05d37f529402bd4c17239e9957e82712eac8b6e93cccfe3883955160417cbf5ebb11bcd408d3e22ef9ae76b41b8307fa20b1667d230cef403958e3d1124e5b79cc764d4d0c12a1ca38a00272e812685eae629007cc852766e6c355f32c9e240b3dd53e3cb2afd4bfebb6fbe618c82d3bdddab80b290bd6309d4fd04d76b7a0349d3e837a7bfb7e2b3b1877527fa306513932fcc9956e31907b51bc6e85ebae0db48378857c81374ea2f14525dee0468beb90deee86ac3e50950545be4d5dddd9c3ccd90cc00658a6038afaebdfbd518b11e7c1d5949d0849f4e7946db342c80bfb353b9100cd2319343eef271bada05b389dc3bd598f3c7f43923f884fc128c7c59491981d31b1c8bf1c43d4616a72db4e58cbf22195fd20d4c170aaa624167a8401371ec19915f6e4b6da913d27be47e68eece9333d1945e6ee22124275034e7826a85d228e811516ad949cd387bdb9fce1789bf553d35c41971a973af3a6760a4ab1d40ce832f5408f2d3a8bb02991a93602f36834b43f066cfdd7ed7f0509f17c8f2f9d (by decide +kernel))))
       (merge
        (merge
         (checked 84375 781 0x163777e25508798d6b7492cf028dbec3823da78934522d14d83c78498216988065d3c1478821f56a98f54762437123bd2701d55faa275af106ef2ac659ce7b4ac7e9d5293f48474c3882b2dca10adcccff83bd9b3af1bc50a096c78f0dff8fc8ecacc0430c8d65cba0c2e96de20a8e813c8435bce69d0f294aff116a920ab03c876c6ae302276e8ef6c8577bd8b080b89c9b76d22207990fe1739f11c430ce05e8a50bf0233b0a57007aabc608ef1856483ca38301a34adace87c521bc12b160e8aee25322d9cc76e73095a44ea2193f490947a650d25e4fc31208e41b441c1358c6fe1c363f424b1b2944087255860e424b8713e1adeab5b297acddb500e09b58c00270b6a8199bd07b13590ad356fce4d313cec1b88cc174335f005b6f00020a490cab908770628ab3b37f012a6db34c89c94b2f9592965f39c6e951e13a26cd0c05c0ced35fdc36e45727f9db7902201c4bc6ff8e69f37f8fcecf855e0ef2eaaf497929e6c0d78f5b9a39a92f0e8a4c5b0b685c8e3aa86c67ec0c79dc61f62e8e5971050417165962d7d74c42d1c2e2d248690ed894fa7f291088745b0b5ad39203da613d98ba45e99ffff8b251fcc77aa92ac8d5c4eb295c (by decide +kernel))
         (checked 85156 781 0x1894ba6346a11ee879db32f0f86b0314334e54181bfd2ab43740d1d3e208d668350c21549d5466e10c9d11bfd0f344b63d47ae1681b197aa7d9b62b3a944782d6b6f1a8e3a279483ed9e3b86d1050fe1e740363096e871845c0c9eac592e27b923fbbe91b50edd66d3499fa906fb75c003fd728a00cc8274e2ef74f120907b167365e3d661049d85c6a4618e580ef189c5b9bc08a26447149b7c0055a9a84fee9398e8aaf38fbe3a1b8855a4e5107caa646fe9d3bb5f6f925cfdf6f55529d4e25807ab53300a3e5e6ee8e2c16e7a7a5dac6707e04cbac4faa3e9e931127c54c050062a40b94c0c7770dc31960487882cb277ced98cb148c07f543cb91b9a7edac6a90d307d9a66806ac3511845826d6a20b32544e9951269b11e7537f7ecaf94c610b6eb5775b9a7d154198160ad427ad40c487946b119dc3ece0414901b95dafe155a137d2015a7b0188a366c2cbe1ccf65195889c9f12d6a47c95d017392ac6eb946b7aa5d3ca25c4d502816f5a255341f1623fa040ebceb66a2436004489cbd78103d84aead5359bd24eef8bec18e435d0b51bb7129826accbc7fa603a2efd9ab3f44c05d4bec5f066842944e2c3e48af (by decide +kernel)))
        (merge
         (checked 85937 781 0x220c50406ca1f087078ab39e00e0c0782e51f709f365daf264863efb917fa888edd8e6bf351bec1d2bb3c80cc2cac6df06ffef7f33dfe792a3daa02757044f974a0bd5bf14f97c84c90efd8b30f3c83176f13cd3b9c1b2245637e65694e35738d1253c5041d5991ba56673bf7ac239064fccafc3a7728c08d1215bb1bbe10feca1a8ecfb4f3a09615ddbfda9debcd04b95b563afe936823c7b75066f37a884d76c6fd90234d951e881e2e64ab8a8f65813aade2555973e7f76a668788de0f2d4312d012071678eff8dd9c470d9560c52a55260bb37fd6b0b8c15225517bf454fd7756e81fd6ef44f3507b78ad02b8ae0554ed765cec418bdcf1886115f51fd8ec4b35be68d3aac32b0b6633ae5a56e7acad3cfe867da72b1bff214c139fb5d8712d6cf186fbb242c9d0c8b88b691a9e067f23c6f412088c8faa23351397556dd6eb23b35ae5abca5f6bca17d959728cf75d2fa7cc1a1b90d3a2dfe76d2655397c26646eb3c106f4882e241bb19e1d55e380293380d3433ded31ec04e96dcd35df3ceae4ed64ae1cef2e4d7d46fdef9989c6d71ef022ff90e9dd285417cfb41d1b4866d4dddcd21557f7d39731658cee59 (by decide +kernel))
         (checked 86718 782 0xda10d3d6d7e236812e132f07bedb0fbf959d48a7f59aaa6161e09b1edce36efb5f0d4846f403894ff092e8de9abf0be17977de421c9d84b9677273994ce833c13e525ecc3c86fa9203cc9b0976bc4d6d09369a7fd76c5fec4a189c607df4bd921690a2ba035a40ab43e689e9f2eaa40a6531cd55a96c7c8dc4b9ecfd271c9c25c0a86654019f08033577733ceaf994dae8ab1b045da40d7d97a6ad16336e5715731a18d62a0f46c873bf405738edca940f2791d24ae9e3f6dab25300f593c9de4d447e1e45b563a641259e1cd833db404d0073d1435213a85205388eef036c4d9aa7be4a7d4d7b5bb4cc08dc4ee550b2fc1774f27e267539caa44d2dee6b5854acd55f60b614c5099688231b66ec0aac0a0bb12cfe95e4117483c629134a0a4ea9e294cfee752eb3b97cf37dba710bfd27018ec76aa9443503ba8ac85b281ab5e0da91867b1ec8fe42c8ec7d39671f2d7b20b0d9098bbb178c072e468d018312a9123daf63a7ecb330335127e9825213b46f421722848b51fc871a20fd832bccbd43b4c82ece79d36145b3907af387369db8261fd24b92715d6718b7abe139e2aeaf3cf57b13159e03b8ad33879 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 87500 781 0x399029dd1ed438ff1bd8cf932aaa3e0ed858ed7eadb1ce55d431450079f271b9710760073ddda67bfa01a21b772087804bec24725bc79c9f04ba427497aef636f773ad6b1cdb06a986e74eacbc10c8c1b17e03dfcad470d34cb5bd2b21ecb58af52f00a0c1c10707096e0607467fee398242183b96da44c66bf5db978dbe9fbb87bce630c364e375b8fcfc09e484a8a53a4d1ebb329097b0d528186d72ec85fce3b89a7bde1e60fdfa1231dd3694878f8510e3442fc1eab187dd0f8ae0543e27a691d0eb3b86711171f5222855924c17c241aa80bb5a79713d99438fed2534432cc6ad0d54b34d64e187b87edf2d355e311357a31daf3dee2e7ae8cd161ddea5269f3fafdbc3741c0eef13faec29b84b10dc4311d9f2a52e93a6416ea661401b4bd9869d6f285e2e6dbbf2489931605c34fd0847dc1c426405de68fb369bcf28caada26b41e4756745ff542e246623e8d06377334444da6c3f16bbd33d17ac14463369a6dd7ef4d8e927a66fe7c48b717d80ebb3c10cd8bf4836b6f28cb1e43eab32d0a8baea9ddb9a10179b8dda5e733c30b8afa6b9d30c40ff97b02749671fe3f75c4b4db47e4f47e6a73e920b6d5e8d045530a (by decide +kernel))
         (checked 88281 781 0x71b8e81d7c52b3cbe5deb668c4e35692aa5cda01e9b716d2b58f7326bb76d7b4977fe89092625904d4f7a8549bab552f5624fb7eaa1cc2d18845ce714733f4d8959dd8b81bc7310559fc3c66160909beb314c16f1525ca5ae4eae7f9fb471c831e8ecaf241edad9d5a6eadce0b35094c4ef668465fbb6d4e00dcfe873c32dd63cf7b599e3b48db8f836bcd5724e9d2e98e652616dbca6babbc29bd1a24390b90b71a032331b42d4d3a794993a3cbb388944555259356b49dc4f100e3766d7341cfc144fd9c5972a0c6cb314450f27490728b986c7561b3a54066cf0df1be2fb2de595c570681b5802c85aa98e9fc016900db9eef6c331d0d76521e7837286fff820eb4c7c4daca0a6068b08af49bd80dad8e3bf29f9c4a50859ff79b832b75c0a241412ed6c90473857d4c1c9b3faee29fa82bcc18ea097fc4547e07acd724b31bb18dce1548e480bd5c2413b77f61ffb84abb8a2cf43abae4b715003bf0a838f1df4eea7c98f3458f18f45dd0486a235f99680b7fc585029ab7293cac1357c7c41fc7f4c42ed159af74069ecd6ad19c7858c506f96cf0556854b1afc20722a66f4251672a03f2df53ec2dcd75199c7e894 (by decide +kernel)))
        (merge
         (checked 89062 781 0x15f215e340ee96c0e67fc50ea8f67666abf13f850d05ef15388c20ad2eb6befbfe46e3d884d473005a3a5b7d4a14b927fa4a6001e2b6d63816da3c717a8a5b01ac6eeb0660b6905cff89338bd03eff66beb38846365e2a916cbe0737930d829913da2cbadc381db9f9da72b97dd625a64364bfee1718e079c99895a94e0ed2566703ac73115ff1a5c885d6256d39e7370218f5f5e1caf4f7658ee107ebed5de6508bc427cfa2efef86aec47f212adeb6f715dffac7ed91b266ac5aaf4a5a5f3c3ed2b22849c210dd0dc5c153f788a95e8647262e1594ab1c8c42c0b040ebe986cd5270fb804edb2c6b944173be05b85559f8d56cbf3f685512cec5b12a22b5ac837c7faf2e8e29095d417bc87adc8f671687ac20b4c45b8f66728edb47d4f39657b17374aa313ce92b1e3c4532eb0b201b34e0dd9c0692d9e91b545e734985f89df0d510657a35559b2c0cf6ae2fb6dcba6a85a77663c0ab55895946d5c9cd6899db9ceb01ef33d6aaaf8ce8b9aecc7493d873e2fdb9038fd4c29f7fefc1e2ce1d1b12fdba300613e74da7dbb1d795010849ff1487eebe2480df004ddccb2e269bb74 (by decide +kernel))
         (checked 89843 782 0x1bd4c6e9bfaceafeb38dcd9958a4370aded261c6e7e8a973a32c25435b4a5dca332ad56ae8082df56d05a856a3c8fc02fc6b6f61f956e17f1d70c23975b401a0b711b53f2045cde294203f1268ae87cffba82b3b776cc546bf821048fb36e969ace76cfb7c0b02ad20265b0742e6c95c14d048fb023e41697a87f00b6ee90f89eb4b0326c9ab9f32c38d7c0a3cb43dd9a37f78735b67a5d2df31171f37b6ccd00a5e66201e5aac6ce3d6176a42941712dbe168296cbc87e8a1a6dc772bfd0a2fd807a314d8d249aedba593c5664b54ed1bdcfbcd5d4265a580cde45b5a930f453762dde76b4ef44166f46c00599b111d8a16c6e343b31467c750d4df41cc4dafa0abbb362a9b3dd1421a83aa1f815eb1edbf35c73adc918655cb650498b86af1ad544e5b813bcf17265d82902373ec47067a50a84155f0de5fb2e246b874ea827a21df1dd392541eb3b6c94fd1dd5f4ece14ff0b9ff6e09455a5bc9279f1cb396dfa1bf8c6ae1ca93bc1954d87ad21f2411a4c987b8a8a13f71cc01490cf2328c61195a6fcdd51f98ca5fbbaea2daeaf1ce99024735cb67fb36cb4dc0d314504be9ca80e1916e17c7516f714ef00cc75689697deeaca430 (by decide +kernel))))
       (merge
        (merge
         (checked 90625 781 0x17e7773c0eea06d966d49c2475c1a51b1475ae9bcd3460287c06f08853ffff9bdcb8eae914e351db0c314f0a9bbbd4ef313d8eb648b781624c5b5a2de11c2cbbfb1a07ec0c1d4ee6604747f8623f6a510b016be187b02b28180afd31b192ad1d92ff69a896406b8247d764033aa51bf1d60574500445f82809b361049de79d6267cf52a9768c550a0b22924fa39d96c46f66f7ac77f5829f6dca5e0047c775d8c5839c463dde687bc8b23dc0e963451640b5b83defd3ae4dd9174b911fdb0d4afed801fe514b9507d9a12f5cf9264f9bf4a95536038c29092ea43007e986c3e072e370ec4aed104c577d0515ea5b4cabfbbfd7c79597892a5684342a987d1ba60f6d5b53724b7e59e05ac1f9c5fa3737a9e33a91aed4045436cbceb22a0a88c6d644abd7b53fc88b98a690f91a089de74a7583eefdf919aa1fd1f9b41cad65f64513be3934bb2b2634ffa94651cb34f5fb4bad674bf02b531950211c50921c76d9a009a1ae915569181d25565443196c2bc4b4996c3e058532b9d9f39f16c3701868954d6e887efdf83a56ce8f7cea53a0bd60d0349acb5e26c9ced8aa190708a94fe89e6dc47a2890 (by decide +kernel))
         (checked 91406 781 0x580ccfa8fb683d6a474098d535840832d1bca0ec9288c25da87edb9d9df042214218be68fd8465c63c5b43951d1ea369d45d50a3d82f06dd7146ed3bf7573d097e7684035776468bcf1c822c1ae50054212df22cf6bdfd5a5260971c511e2827c60e02f3f49e2ffd32b038aed5174cffe31eb8aa3394b3627b11c0315e8a2a07647b38e756eaa9af514ecfac1320f4f27bc8e29657baca3cd4c72a12665cfa08c0d2aca4c97302175b2de91d22318c72cd3dc0e33dd692597a6ea00cbda6acae2158e74d0e61dfda6261e851c0b8e3c03bf90f11200da817fa7ee01bb173f7eea9232ad663ff2f0df3b1c2fe49d0434003f429b84e715771aa7e9c1b0ac05fc332546d61826dd326e3494f3c8f72806617ccf0d7df5a69bb1251aca66e374b77440978df78526f8646a2654473dca777ae04c7efac0bee1cf272a3aea269b9c5fd98b8bf59de238800a0c00208776f218099b1362d9955fe129f17829b0c29ff7c36f8be5ccaf121128ed601960909c41dc3bc98dec559aa5776f8ccab9bbee959a1385bef867743ec06d049b092da3ece6e4d274613af4c2731561308f49aa9b415ceffbae77d182f (by decide +kernel)))
        (merge
         (checked 92187 781 0x3a4095ef111f6df0fa689492ca4654e50ea2a7a7b639aa889e6150f1d643fd8753ffff9678691e4d3aab44690bb21d83271edb43dced223b28889bb097c088634c479190e8cf98cebad1fa518eb2621e538bf0816f58233e90f26e317338773bed2126e99c57adbd10292c4ccd8ffed451a930caf65f79da7d6e9afcb2c5e7e83f402c30e41321de611652bd4aec781b49df08fd9f39981e1eaa293fa921a121be897c987646edf9adba064faa6a713b38f3706bf51eb4198357db5b730ff31698c7d6fe46e3326a39d5978c179bf172c1eb5a39d42565e6e64d0ff49424985a14b5f1244821ff6da1b99cff9f29103215ef6cdcd1e4303f822d943c4113ff8c2ba818d2b2af5d311e7439304d6505c15d2fd532ad278356596d9d4c160c69774361fc6fd9fccc89f05edeb6b452467351c4adcb18de461d65c7b6e1a68778cf054437071a9a6c926ce03baf1bc191672d6be60e5d12fd750804d9a2e46dd7f9a3dfa11d9e1f4b50901bd07f136dd975af909bcf0a7b223a9404f61e197f89c62953cca97a2143cbb9f88563389cc1a9a9c2b8dd4ba23a512292f7ff2843c11d035706e279cb71183d441149ba24c793bfda8edf2 (by decide +kernel))
         (checked 92968 782 0xba86030328ab0f2f9a969df2b15e47389eace1bac6198744c5bef3763500a338e9129b20cf05b5f68b951fd89d8b0a6a6de5a39a689d0988c860ef71ea37be92295b7152cce0dca358e15f01626c89bd45554fc316c80cebb03368b4a36f5cf02ba2d24c310d2d9049a674f558a0c89b846644c4a114b885aa766a3c6f8b23209bfe429d16adc94b68d768ab6ebc5ffbe7b515bf890fce05cbab4be8df2c34340141d65690e975ec737701e51211cc04a119352606f54dabb7dd7c8a71ca688f7cd63390e6331476894ab599f807cfe3065ae1b6e7003bd80fe17f645c50d20d42158531f45897d588e668d8c28e950de7556164b413f850b1d2f78c8830b0cde8455508873ff6176878f48416c6bc300c08edc87a24fb485d4c4d82e7fb17572be3a04e75b2fe849d6c094b32f24ba045febedcdcd2f6aae5e7577059a24a76aab297ebfc257798e8385f9e6bfec60c2e7ea147fa4ed59b88ab6cbc90da5f5d922dde5d0df9e9459bf9ace970f19da2619d0c34c82375673a0bb4c97ff9526a96d4e4c84a593024cadd11d4508c27184ed8ab1de08df42f07bafd5fc5649eec0d7b3fd2ec94c13f9298d6b0a2f30f241ee4 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 93750 781 0x495244645bb26afaefee406d4a0fdbad31d21bb8f22fd256da9733eafddae7d959b512af5c20696a6422740bca61440db43beac075280378ff2ffc262b500d852143ae5871873b0add80c93a09dcf5903c4135eae824ae7ab1963e0c460abe55878911070c3f7ca5143704cba964acd9d4ae6f82932549ba75546f25df37652535e815507e8037ea1a864c81adbaa39159be87421f6b98c4e4e52449c607be782e413115ea0997d43b89d8fe05af3f09f7e6f1fc9e9c178dce10e13710c2258bd1b2b801fc3f84e5d9c2d07c01999ca84a907b37f8e855ca6ef9173497794f63f3c24373ed48b5f9b215ccaab7de0136454afdafdcf9cc1a33c5e8c92d441b68ab850fe375d6b0e69eebe8f23f995d8a21f63bdd35dbfab2cfd8d15c73632c3baff4a03ff4295e1c5db8288247705770717df59d21ba1992f6499ab1a0dfe35aa172b5017c47bd6c1fa0acc1e46669b41d80ca6343b217217e7d55c2cad993220f729542c155ba8ec6e6b384bbf1af917d222e828095febe13c435c779ecf96d6ee4b44e44d36d3cef1c2160dfb71b42d7abf4043a33a65c29f4cc94c425e6af9c22544d0dd6be61910f6f60c4fd2c7348acf9a7aff401772ee2 (by decide +kernel))
         (checked 94531 781 0x8ae144184c4f8757b3314e8ad3a2921dd9c46f5aa870d29821ec41f928c73eec363f761f39b21e6f327d9b1dcf3916918628807bd7d90f5ccf22d7bfa008de855e6702d141cee329d0a7bf18937c6bd2dab1c904f44cded86b06cc0e83785b2829bddca61712fe7ffb072c6d08ad23cebe6c6699b7bdb79de2ae97bbe30afab36f8e1d3818dcace9ccef839eaa3c8aa6d0c58e5b24e8c592508d1c21890bdc8bcd29366d8cef6f313f8b7a94827c54b8b4b23546a908c62ad18acfcf3400080a5b48a7af79b25c43e02b1349c37c523fb1e92f51dda83b5899fb8c3d3b5f00e39ca8cccd0f2057d62ea899e4bcc8824bf160ba08876165f6525bf50d49de135fd2f0fb5da8ef42ebb03ded316881173f122eadd574df6da4b48d782797df8adf77d1ba36b82800cc3444354e6db06f4749b5082ef2c1c3bb5904a91918c32c4621d76005c3b1d9e6cc75442790fd0a905fb6bdde1531508b144014e3e4cdb8b3be24cbf6b60b68add307f4b87bf55d80e5eea4efcba28c85bafcedd29053bf255b566fab1c673a5dc5bdaba44d2a49be419055b4a053ff0ef897df962b2b71d752984339 (by decide +kernel)))
        (merge
         (checked 95312 781 0x13f29bfd0dcef3889f7b719b3788c3db054c7839ce121ab70920363128e3a5c86e9b6b4bb7b91c9997d3481ba094a6552b1f6f42986e5ab4a8994cffdc42c4c959d17852c89762ab1a83885c025c1298a20fd287e7d3e2f1a50f1cefd89b7cf9959e3083f91b5425f70192f4582d374e6c195478f171d00c70b474fde7615acb30ef162756b29fa42121b2ece54d23286f65bb17c00eea6b233d7fc94ca4d8d8e001b1447901023073c44a048578fd52c52cff1e00a1dd5ed9cbc196ed4413157099a07c4a401acb5775cdf2d44225f90605c846e6a492273afcb963816e2c16146434aac4c6d754c3aad29b0476e87850db3a6a273e6cb3da8ee5a5c619709b8207d90b149f75ab5ca5e2d551c109cf557d025ad5feadbf567b3a23f86f81131a97ea927cf9d64d644d23d8fc6c4005d8272201ce2016f8b723aadee5c45c37a0ecaa172b2f0e46e8e0c301011f64e7cbc656a2e871ccd391054472fe7cf0f6c60e3cc039c9d31a1bdb129ed7267253a45f325eacf8a5b032051ebe3096244332a4a2fbf53cc60a481a357df4136693ed036a302b58dc3425443d94ef57966bd64d9e5a951af36259391f84e638280abfb4d6c814813b49 (by decide +kernel))
         (checked 96093 782 0xd67467b02e7b0d749f7889d226b5cb46ad51b10da7a63547f6bb3cd4588f2005cf74eae5effd959d5feb9e55e44b8728d05ad72fe93e7620b947de20cbd551a84fb3d14c59ef97f5d1783dcf3dcbfb6e70798cba1d52d08e01bca01a2a98de628e2316f2b4742461f25e8a716c9b72ca4a7206cfee73789c9365def6dea586135ae29ee444265726bc4cb027fe6df9aebc2ad71aeccf63e0e23f626baf516150b8d98a29bf2d91992630106aab5f47d11e11edc9d81d7977d61a08303597f586bdc00c67f798153444f9d65ac3eb943e0292f0403d57eec26a9f735a67e3d18f5123cc1aed67678a22624a92a287754d3952409017fa101fba577728005e76897a85db078e1ff00f8a35df1db86d35ae0eee4efa7af7f176c42b36b90ab4de3e97fcbeb3636f9142d479c912709e7d1afedb35f57aa0153c5d72f01c230d8dedd158b757d1f84000acea4f715c9433a6dab0df2ddf84b1e9002de17b0addd7cdd26e3a1e7dbc70de7718f5b3f2f49d3d53b0fb6a7000ec98cc58c062efcb60bee9f4fa14014998959f5b12215453cb203a17e5c06b7eadcf21105037ae1ff9b88e52e83b456d716ff3f8442e26e9794e5857dc7c0e580d60f7a5 (by decide +kernel))))
       (merge
        (merge
         (checked 96875 781 0x10cb1bb03ed652b168c4932830f42256c610ac3a75dc86e499d501704bb1c193cefb26bd8793906a99992d09a5f2b630569eb1374ffb2c1c921c1066b7b57a1de15b0815554f3586e507b0e085d2cb04fb6c88cb4e1ee16ad83184801ed5193c8065670522ab6555ffdf3756b7a5938e788057015b163c6b015a2461d591eaebdf9bfc6e232626928a39ef41cb83750e2f5d063fac139de442991511a37304cf9194dd46ea8916f840d99727ecafc98ffe141d097b45d78a3b8b5686f1c8bf4bde6d6056fd8120bee56013fab64f43a4af94e1fdd58ed305dd7fe303b1c8d57db91847662baeef6c13e78512282decd27287dd39d9b05865a9517088808b6b123bcacfc134a395693c100d93791cd7b908fa50384fd2c2857356c102f673c9c79e9b4e98daaca2726b30fa14bd6b2aeef9bef277d484b8ddcd66202dd35143d1f100d0c4f938446b74466106b86f9ed905513b44ad1d0e3bff50b366bfadab9c7cfe2e49809a31a55de7467eed58c75d3070197a9921f7831ea10afa5f13418cbb08059c2b3fd8ca0dc1d2ea2d17b27ae30469333780b36ed6a5df606a4e5157e38cb2eb8861af90ae2affb5a78a8bc (by decide +kernel))
         (checked 97656 781 0xb1c188fd99563c6b53cdeebf94c7d464ea39b85a7a7eee35270d5e813500c79254b595334ba50d67caa2ff6f9c6264fdd80d0b13436338a6ae759316ca163e7710afb7c88047a51fa77594720f938b8840a26e72f08759a78af0a3c855ed36b2ea02f79645df57dd1b2ba9eaa7d7b001addf13aaf135ebf3d3d36bfaba531514b33b3db8c23330a1bb5f613b4e59a798f9ab13752f5d0aebc0c947e64bba45a44063a1b2ff01806d514e5301b25aeca2d30a0fac65c36bbbf1168db9f807e5a9b8dfbf7518bcea0a037f2e360112ddf391181f55503410fe9e074d1073d2f378d3d17e806fcd1d445272f1e1845e2d589ec36028364497a6940a317875339b8f44525a6087cadcfa3800deaadf421c42d663cba28dccd54c8e483caeb9ff03877fcf420cb485419e8d25222b5cc461f6cfef3753a5aebcc6d8f1ab1542713660099b0abd3417cee0a67de0c65c07feb07f3ac4e5a7b2840a367523506f877763c5e63426bca6767e6541a1adcfa354a025c7fa25c2811d4fe8a1f74873f7eb90026f47e8de34b270c1d64d3e4a5428e2c80fb1d88666e05f5e4c6083f5b7357103c29700e95df2648ac59d3a35 (by decide +kernel)))
        (merge
         (checked 98437 781 0x611f7b28879b866b76542c2c689028fba0e57d369623be8eec52b45ebb5d0106fc21a159dea2db28ec92d9bba210abe98e16774aa2c34612283e2083a80c7eee1ba3f35baa388f4ce3259f1db008bd5665b2b3561817243c3bbf3ed5fec8578a11ddfd1bf0c501da62fae8c62283de12d3e0452b2f72f3ad23a3cb96d21e91eba7e0e3f8245ea68c0674bbcdc14f3548b9c79a28ea7341a2e8cb88d552eff70e606c3f39edf833bc8354d408860559e9d98432057368e6b4ddae2a3f379e87c1aa15b88813a1b97e1423ee4da06b50636de38e28b8117f3f0c670aefedb260c3d5c0b426a4ba1a9543e68c814ebbf76ad1db4e7865429d049aa46529671b6ba0c3768dbf59e0ba75e00299c0aaeead873438a1f9b0e67e0237e585524951cd7ec5d30c5412680719db891655638ada19119c9eb311cd2453b45259f94c4c4d9cbcf38abcf812455819afc055443d3d1aff88f27d3f197705bc0e23f8cb607f60cd35c182ca3f1369a73c98106e86b4fc7876b3dbb4704bca4bbd49b1d81b15fb49da7e18eb75e945a64c458a495eb16069fc6f4c698d08c8eaef0d3749367ce5b257e4f2586f2e2b61594230d858fde21d3aee02c330c677c089f892e2245b288a (by decide +kernel))
         (checked 99218 782 0x18ae2abf507e444cc36fbd2a2b2043fc5723adc26859bf97361ea5894b2b326dae36650ebcaf5950e41f833527455da759b23f2994824302320622f1e98dbf9b9db9a851f03aa551e0f4b3642a1c9e84197592620edaea7a536a24798f52d92a6db7253f87b97249d13eabc3bd12980de0683adb87a5c2265e72ff2ac6786618db354682a68ab9d49b0c6fdb0dd9df4ca4c7f4ba465eb5cc852c569096cb819b9b160be9c65543f50f5ba23a7c26c3f19a2816ce0ef597925d25ff4e0ce06d7beb35a68899adc8d2650c28408a203123c0e75e78d240375472695ecce4920a508980fb6083152543d7ff5078d804d9c7718f6979516c0e17f45a27cc51a5602a821f586d862c9c54380a158505b99c1e2c753671956c7300eb83162bbb1d994fd5e6bda4344938e6127833565a877d21d46097a2035dd6ecf8c4cdd01e033a56b88f98bb3fb10f2d1d8931d8184429ddfbb08ba65bbd72772243eb323dfdefc9337d0f4a2e76ee3dea1ceb2edf450e91eb135c81c3d0f23bbbda5348cad82657f00fd715d8978719438f0ef7523bb36d6f23ec29456c2dae307d2c99696d4f1703fb106cca87c6822e700 (by decide +kernel)))))))))
  (merge
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 100000 781 0x49870f78789ad95694a81a634ab29a31a6886ded404a7415eb9f371d12ed68880b2a09d94328fbef8ff895ece8e06ac83b9ee9053016d2abd25d261768fb26dc63f5d26d058d9d4d71b0bbcbd02aacebd2555191d25176875ca871ece166c04952733dea40faaf3792cbf44bf12a4f0f9edfe905e24499044cddb22d6a273db8e5deb7477ef094723d182f50d3d78dfa93c814b8882ec96be5665d4d3f53a68f85bc89eca8ee9614bbd1607dd08ea4666799d6bd712592cc0bba3e1e8da021716fd574467f8e42f8b4713f495b04f7e382c7bc91b6f7637bb88317068a47f4a89d411b863d3679b628c3ee53ee8f5c86239767dd8631937a4dfcdf88478a689a0c5707a8173d49805d4a7b1310c4baeb1a3bf77aa1a2bbc14e0d15bbb8b4fce711bdfb56f88c7b0b44f8fe03917b1273e6f2263cc2f6b5a39d30b3fcd80303d81fa8c8d81e67a4f378ea256819e4f6c679de479d0affcd0cbfe8a7ea943bd017d107ca7137289261c7c40ccae27a6cb44fa4ec28e8f550bc2709fab17a8d6c7a8d0f7c633c0dbb3aa59f24cd39cef05ac3682332abfde6fa6302130d65b3172c60132adcc4ddb75c89776e3911818b4772b786ecd6ae (by decide +kernel))
         (checked 100781 781 0x80a928a983293201454d97f38662a91905cca167b064d576404c69cd9ad41c264dd941e2581aa3f12e1af6e7d1848e80e0d733f97eccc4e964066abe2eb179bca293cdb9079e0acf06e9b18e6334b1a6d03a296f2d7c20b2c5cda0b38a50fb95e2868a451c66b130cecfe7dcb7b2851635d739df1f38f8daeed978db4bc192cafa5386af218ef573aa52f75be5904d1077c96ba92a055dbbe67df3a3e59bce9a66df13a5002d7d6f76fde08fcca66e95c43ea4e5c4c94131d98e8b588563fac32defb94986875b985ca7ae241c6aff7cdfbc3e404d3543e963667de20f35e003692bfb71b6c1efaf2777931092e6c10226b7f6a62d3870fffc4129cb4295262eb5a0fb83f87fed784c1787d881b67ab433ca4237f5c43b3fbed5e6d6194675f28ee7e2e3d05cf9ba9d323ce5cebee936e393766ba3b0238b78f438afb27bd5b8e5f16c86fe6876eb58cf5dd1bfe95752fd08777d6d46adfd9aabf5005ed74c44d885826edc13501bd81e6ba73344b40fc0ac9e75f10d7a3918147d06c8fe0615dad49c771ce0ee5c30883ac64c4b68a7b1c2702773934b477831bcd63cd95971119ae119d672d690db4430113f121b26927e (by decide +kernel)))
        (merge
         (checked 101562 781 0x2b9196dd69474c322e7d1b214428123bf66d26c190554466643db0c52fac78dd056b8401a47daaed63403b90cff02a0f6e9b87a103ab11c116ba62d48b5a265249a4d8d3af58e84595ecbc5415e940540cb306dbd8dd3ebdc5ac24b9036965582697ea9e44f194d419e6a6c0ae64f954d151b6b484daaa97300b827cc9a2a591ba1f33af731384cb1511acb1714a6af9699764b6a0a6e794e54cbbd49c47a087d6057cf9be7744a3f800359b09ae7d2a099846d6aba253a6f534684c3daaf28d7db48e0a4b47b539f016a97deb9a850b7cfe19691838be57c004a224a24b6d17d0d576a72b115d1b230e028292b6796d9e6b6c30945ac9941924110011863281f270fd0bc1e15b541931b6d9db22bd72f4053c43f157ac083c0f9a6dd32e687fcf3b305fb3bf58845a88a2d3d82f9a728a607372e19d15e176ee071083f1dedc3b35dd0173407cb217945a85983291f70e9f1b8b38ac289f6a801860b14218162ffd8fee92b56e2f3bcd8efbcfb48e60dbc6d7caa75913ca7fcec71c45fdcd40571d2ad82d58cf67e3d74b0022d6c50953dea4d690790fd7653a8261cde2cef4b9839b46078f641506592f24d921fe5319ee31 (by decide +kernel))
         (checked 102343 782 0x414977c70c37af27d7650a90a34e85ee80091cac2982278c8f32ac87607e6e68b1647d33de7454ed02aeb6cb783fe3afcec47eff0181a57c1b6a1ea033d226e81993fa462827f93470098bd180f90ab16adea10dfaaaff9d168b92d4ba5036b8810cc9715d4eb3541d0384631fd7a5a5ccb9d0948ce9646f7e7ab92e61acc868926128a2b65465d132105176dfa93b9e57cdaef4ec9a5a248676261c13d49ff0d1374f38ab8b940dc317be17ff77ff81f8a00bd225889467d98401716e428b30e689be97389ca62b404897861d15e0797ccac51aeb944bf5b335cd17c300ccfea10d003784f7095f6e6a11331aed737f161598d23b3ac0aaca1540b2ace51b0fd3eb20460a6569ad9d6a4762ec8cdcc7e5f78c4a251b389096ca9cdc9f5cd6d635ee74522171775051751df8043041783d077bf9f3caa7388218f7ea8150973975344764a38cbdc6cbfd9303c640cc18075fb6ba2a265ec847fe99803c38126e29bf38ce2022f613fd542f15bbb6ee3532bb991f821cadb32957711ee074bfba02fa1aa8f182f3a854c2ac25bfbd3d94d9ba46ad3e9e10ada4a0691a0c8e218004415f521b120ed4f7fe560821e0bbc41d918c4b3896492570e7c898c65783599 (by decide +kernel))))
       (merge
        (merge
         (checked 103125 781 0x4be186aa0733c1ff6fd9d1dfe3b1ddc4a6f1252b4786fb4951b9aa847a94780f7a4bb993ca56c2a110d0b69d594ba212edbbea17342a9c2aefc01338c1cd5b6163269e574687a8e7d8e888cb71801009baf76cff7cb638ced6bf4f18fe0488487cee0bbabfb31a121659f347c0742b1e9ddff0cf6484b56d471e40fcae5e1cf0f8d674d1fd6061dfcb89fa4653db48f2211b3c53d87c7c396052f7e6ddcb88dd0343fede4527ce98b0adafe8c42a3b16ebd3f7c492be619dc1044e2c0b411efe2306a155d64d9e584d8e1257ca9df87736b97233ec1e94a9b3a198b88d80b21068065612627b88bc4425fe8502fc3c04645398dfbc7d7d65813b291a16523d135d90c2610695b5338c462bc77da02cfef05dd6d6cbb8d14daa264e6682e9f5f77b5e3bc57db774dbbed24d79dbdaa1875e337879723c8f726e7a5f422e7cb0f1a70d507c6c284ebf51550be4eced03f86ea3ea914ba5d4453543f93dd17f009046f5fd68ca9e5a266bf98efb0c3bf7a1452c5c1233fc3540faa67b3fbfce3815c378a20eaa2c01555f9413ba3248d2b2b1bd2741d55fad6c579c2d7f03402aad06eb4764f636e2005b3b9d902fc82e6efbe982ed2175fdc9283 (by decide +kernel))
         (checked 103906 781 0x822140bc977a44ddaea3488445c18d7816d5ee10456ba04135ad64a70b48723c388eaf0df710e838ad78c37c895a2920169c19b169630e887589c0e0daf30c375f0cb5a612d4757300cf18ef2330bee1c66ae206e0f86c7a399e76cf1ba7dea62f407ade6c2f0771aea6dc38aff89cf53091bb13d3f3ba18a2a77c5441561052664596fe6de6ffd78d0035454926cf1b27e9800024109587cf9a93f0ae55b360de9177001281c97206a4b55292b640e3b1101c734fae537798034ec97a713d35322499a6ad9e3667116e5cbdc3fe9156a0aa8f7720581089700d9e2653b9f188dad752dc7a2466c2bda2ec465a0830cf2453bd8889040e3684481dc485efa11641be5d9f65f58fbbfaf49ccdd5d042f2a7325b448c82a2db86ffef1c6f08c054ea4653282d28e8166643d488563b7944743f303a51a37e93838fe846b0dae338e0e22c430d7b2290263441bb7ed56ac5b79fcab5d6997a306dbf50322c4145bef8ae997790ffd577176ce538de033a8c47a923b2ecbec70ebbbfa1152979d8c0387d08ec45af7eeb1d71e136a98f0c821a911457d1ef9f523c3306f9702743026a3254cf701f4002b6738766d47dcab (by decide +kernel)))
        (merge
         (checked 104687 781 0x44cbd79dc8ec114423b8d6332374fcdbce0d8d8ea716261c85ec57bd9082fbf5119944fef481461d2a33ba0b6d0108ff50e3310d9b2e2a51e2f87724243bb9a5f8da32171c2822afab6a8d4ef151dac0e3e3243718cfb939510911c555304bf4d09d8aa175a6640c3f958a45c07d8a7d7caa12ac3ffc349832a5fac5f17b9cfd75239b0315e888fdfc0c09c899ebbd50a266c8f9d6a2245b6366ff034f4df440f8b24002778ea74e794950a911c44f93c19c2ccd2b9ac4608e44bd94128e8d95cb6399dffc481c03a1250a863bab0207a4210c4d3ee497e5b0b416f6a4838d3a9423e002282016ffaab2c33ff1db61b998378718dade71415ae53c332757f24ada3f5c8ad9c95e3b57f048729165eee2d4cad934f7b796483fbba63e1ecbe92c67877b099e201322677f1c68aefbb46aedcb2c44a5162becc17d1028b8bd990916c04bba153bd432be15c7db6ff07899553c02d5d048b69a4195c80f2d325eb117603aedf78b5b46e576a2b1835404afb59553f3e4eebe7392d15f98dfd45f2b661930a97eb760f1ddba18f0ea85db255316f3c43fa35bdd54883566c0e74b663fc7c5414f0e6922a92efb677d1a857e62d0 (by decide +kernel))
         (checked 105468 782 0x7f981453df58ae47d263a4de530411a0444b4a33cf4b1322b3da60c1dac7e38a50d7a04fc3e3fc24b9e7ccb950a0cb5a552c80ad6a661f7cb86d91bf5d69d1a980ed1fea124674eaf64b09f7cd4106b5ef65885978a2ed122cedbcf3df082d79673d1cb675cb5fca48854d7d4ff91a396891ed468f4f2b653b767169e411f309ed01f57a037e56031fa6e96c674f98dbab93ae80c954afa5603b22f4499195c709c31b417689842754e77e144bba76ed5221530e31a7c5e1b0b8e9997e8704c26db4fb8095f4c4c59011e771640147768970cba69256db7e532d46fe1820a7215935240e6d4c9987a20e2d1ce98411bf0223030397c3356c4e74e793130561a131a4692b61487a4f8f0229d4ea210892f7eb667e34b4edb03c5836c5d524741d57aa3680bfe587dacdf49e55ddb5da92799a18a9d6e20702d29fd73e173c5faa16c7cdda9fd0427115b3ba077dd2cea1a41f70deb622d8e77450610db8781cab94c162b4738c3063a41b70cd5aa20d73d1d55855b5905fcd25944782f83a47ceb94784e2f7b8936d581537e1870d84ce704735a8718f316c3dbfe3fed73f70410618519bc8f1399 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 106250 781 0x358143b81cb8b4c91cc7eb23bd49b82e689c9e1dc4cea278e7615470156ecf80e6d43a21f49a062e0a2794d5589ba8e335fb5b0af51e64080e9533b159aee7d09e0fc596c0c606eb9411f335c7af8b0c6ce6cbe3f5e03760c62087eed84d3316e33a5e54a85c67f9ce1dc295335bb8f978e00dda68a2682977234965e65f167b366258c918394d11aa59e94e4575c48926ae75cf401d30db7d7153a0bc0df93c8d70d4b26c503e07cdb214cea73c6309dc09f2649711b14d0b709ef4f0e8f4ecf8326b85cf608e4a480283211e172298f62d4eb1af1924eeb400e17292891c572d7eb71c01e5efd26e1687b1f71298e7697eace5b0842857b66883047a760b67419a11b3eaf5ecfe4729a6c863e55ed8aa8ef4fa821be99b7e2954388cc35bccfa279e0a89b23962f6124080b485a8ffbd48d03b23ddf01e51603ed41c8f3b84acb2520ac5a727e1b44c65dce2292512d89ea6bf7cbe92b01c585366f86891a7e009b37dd8f6522d0babbdf7e810d0734e46999efcf0a7cb062d88f4b898fa93de2c63574c27e02428d04b60e227cb6f1ec61f2fb27b46032e6b9243fd3742782c2c10c1f11ea10a5bc7a15aeee1928a474867020bf0521017506dcabd70f7e4b40fd62c78 (by decide +kernel))
         (checked 107031 781 0x661463a58221b44dbf23d2aba7fa36c6000549d826a0659c09978790e12855a23cdb2fe331c83da0e141b6c2c358326343b159b38900e36bffb12a685764498875c1d0db5a9d9af5ef555d1361c91f9b388cd96fcfbec12d93f9ba67d27597f57662ab048bc230bb43c32be4645312f52af1f1b5f7396a25bd237b1a339a470f4d5b7d40d694b16cb6fb71359f1a74a2b80e9c23f9829f7039d1e71767f1fdc8111469833260ad55f217d2dcb558c26574160504bf3b1367c7fffb6387ac3e94b51de0c707e6f741927c8fab2d6027f3b570a3c433b2df0703a49397c4efc8bb24b48e4a15ea5aa10856d00130192b39047e4a1aaf1b6c8364fa0c0fe830ace7316abd9dd52683b1a47d8110e031876c7dbf911efed89e4e5e287c1005278a287bc7d48f1d817d19064717da16e85b6f621ea7a382bfd2f563d0d062fd0ec0a3d08d15a88b354bd4701d14240de0379bc94365c29a61f38e634e0b0d7c8198d6b0f3963595fbfecf3fe3006c5b8a2137e281040b58cdc89f14750163170a92c87f74d641a94f84a0aa83367f154e36ceedc12344cfaee0066b23ee96c59fbd79a846e6858f9249f91d0fa8b508d0be519463fb03c55100802a8d475d12beb (by decide +kernel)))
        (merge
         (checked 107812 781 0x53002517abfe0a91d43f5c4363458cc08397af91bdca8118df21dfbc3f2a95185215497eccfd08a701d03f7b0ee15c83680b25696e8b137468e49b700dc2506fbbd91e9920541734bf8307ef8290ef67876c07d9b6ec352070ef2daada653d71dc93effe1411107410a74357a58f02a9e4bb6d0f96abd6947becc162047574a8cc80dffbeb1f4a98edb62893ce4187a8ef6e3fa449ab2d80600d2a83fdce3755bd6ab36e5b0f48cc05714e85ead35b52990d9ac98620fa5d75f3ddf7d6887cd83a19f397ba3666adbf9b07a8309cec7273b16b5f86cf29290f1b4416ec22ca15a06dfb4b00d38738aeca1751ee2941aa39fd76cd376cffd9c004599040b9c521ce4f0875bfc414be8c4698b73305de197c9311a4558b99993f8cc64cca1639f3bb88ff665defc910b846ebb59047ee93e34ca271af693800697d50e0dfd8feedf83386dc46a1fbce77eb4d156eec06adb00febb45d715ed2c5b484c491dd281022da06ec24aa1bc27206cb7466c87fdb8c9b532b362efd5be9b5588c3ebc669615e34c800221ab8d45958933318379fc4ad682eef93bba96336022d3a68e08c95a378e8abfa9daa7e09453242b32254cd79527093fb2abd4b88ecb94bcefd4e (by decide +kernel))
         (checked 108593 782 0xac737d9b802a0aec16a2eb911396c6cf4ca0420840e53e256eeaf79d0dd5b8dffc0bdd6bfa0aa71dac32f24e4f27644f13d3b268be54fd245e5cf7dc8eaaa9e2675565e8b98349d64cbcb2707ef6ee13d31585f97b1f365f2a3b1ab63c2376df287a7e44ffed06f7abffe9dac0f13d0b13b2a2aefcbbc27db9030374a4237493b94850268e3e8866cd6661ba3a7e0bd1834a60bd5a8ca96781740a735a464dd658b6db0a889703f19377ed0916512bfb706cf52a2f0bd8eaac60e6e626c0a9631aedb436bef89652e4f17b29597d61d78049700798729f946edd71751fc1241c12401cc9c942582df86e2d58c03dd1f6ba59dad2b3edebc72821ca113e9a118a84503ab8912dd2697e3b66ad16d2abed8542c827d8715f9196fa81f305f2dde4bd3be9e10a6bedc21fabd011d2dc439329105a3c388dfc9e7349d6884d0a5cbdbdb04486ae53e5ab5fb49fbb271dff1d1dd70e208067fd71a4875d80adaf3298f10536873f7e17704dfd3a78d02894287ee13e77c017b322311d79367b3617708960b46c2949df6f3239e364c0512e5541d383f14c9e26c27c99a923dda6e5e8a9658e41b1f797cb3b62b9e4a10 (by decide +kernel))))
       (merge
        (merge
         (checked 109375 781 0x5b3bb5ba8f9be8580ab17f8f3b5491c070506709f7c3ebf25c622d0030279c57bd59697dc7e73fbe7b65a3e5c6d9033e815767296d0ed7d9cd7ba82bd096beca58869253818597490264337a866e88351b7bdf5bf92e9da69f0f211716165974e949a43c59ebaafabc3a21ecaaf5d52f2faf3212ee46172349561576f2549f23b027a4520438c58dac866e0335c314ebf83dbaf225cc109080302a42cc60f015af13c0f5260ea1f01523f7457c229a4435271fc136057ccc84bbbc093bfa566bd09991d2209bedc3e3847a7f1c6b29d3baf8932ed65701e17d6336fe04e321980bf4d000be25f1ed9a137a62036351cba4647b99e695c104a6017f5444e0bd4e008c9b2433e2f0a06b8a6ce49b438b55a1dbca0c46124837b52e116b7e7c709704a32fcabd38fd721a64ab0b5df2936c71413bf5365ecece132a915c1ece60a3c46c79dbfb9929c98392dacf769fcca7db8b141cc047745e498fa01a610ff16ffe8eec5b6632e39beb816ec009b8cab8388b9007b0f885c1e039892443dff630438bbb520d864df83c19c332e358e28c40f73cd669ac865e132091afea9c10eb86f82f04f45f2f6e935f25f2fc7b555f6b3771 (by decide +kernel))
         (checked 110156 781 0x25caaf5e761878c126c861496103c18d78c768744558531f96315207dc5a825cc0f010f2d43b9d0978d1965012e74ccd79cbca2195b59aa63c3e2ddbb2f16700c2039e4c32206167ff4e9f193f3f3b1421244aaad71320b84eb37761ec0da723256ba68c9d048dcce64126886a8399b8097b87a582d81245c55bbc4f615ab1274a5322c2d41fb032c2e58a52de4a18673cd4a31e5963ae879df71dfbf8e7ce2be5a50b7067bcd615728fdc66450b2f8e86e612c69600c125be3e5506b28a682d206a3d9ff0ed6bda6b1ff7a856ddcd39c6ebbafa952cfe7828c856ebf614ce859d28c63021865613cbf07776ab023a997ff955bad71b30ea392d16c7f3dfc58c759f61932310d7ee4328f037a99bd2ff0d8065f7d9ebf07100094986d448a34a295e4757d25b8614594e61bfb692e7412b5c34a5061a4be9ca4cf79e419fac9a60289c721cc2011fb5cc0950bae783ca73861fe0e3eae8589d193b11954a43a890dc81afaae87be9b7ce71c582210803cc01d10d09696ebc0a9731535ae89c4843c79f5470f2dda981c010567c61bb68849ece3ba71afc077db74660d918c63e941fe0d9233e8328e1a37fc0b92f5887f44d751a38300077dffaa713a3474d5524 (by decide +kernel)))
        (merge
         (checked 110937 781 0x174382d620882fc96807e9c9bbb0132eeeb83ace7fc6bfb7c5a9a4dd668de8a5118fe811efb29ad08278b788d4dff81b53982f13f063a16d6d19c6fbba4cc5e38446204ace30546a4a098116eab6c9d6cb847e5f814d93db7c41c8399ee7bdd32f171251520bfc288ee9482c2b060136effa541e7b2bd30bb3cdc0a78d7c47ea801a9684fc960c59968e8d773e02d1bb5c772bbe4a07186d7aa4a4c896ca254fec86835b01a397467c65ece04b37caa4d46713816626d6ecb94f69cbff1b6e8898c15647608ec50b3ac51e9ae982f65ce21d8bf9c001a1e4d6972024c93570565533428a439e1ae7d1364da0c8a370728f203e9f814cee35c72599c8e863fb89e08fcdd1e3e1fcedbcbedb0e17cdba6b26045ede2313bb2abf2edf403fe8a3f2fee4eeaae60f82c35d1391fa0c6c13f4e4f853544e2f15b29b39813b6ad6df33b584ee0d9a42372bb3a072ba69810d63a227c607c3d367a49046c325e1550ff728fc72e310c3e02109409223170b38a70bbff64cbd07b1b594e8e98ee98ce104a969a1d1a5eb9e675a8bfda6d4b45226f66b5b6665e25c6f2fc044a682974be02a4aff14876d7bcf6504b7ee424e157a7d4c36684a5b3250dda8bdc0c9b3e61fe (by decide +kernel))
         (checked 111718 782 0xa9aff3f65aefce4fb1d421facbf8aaacaae9f0989f6993f73a08ddd36e41168f258b250faf4cbb33cb8f4794d0bd4a303a0f58ef9fe24085d671ce0022469bc8431e42747aebd9d928cb775ec1b0d1a2de360de33a9329e96bcce6ba7276fb9eba9bd2f70896394a958fc0a4865c89db1568cbe89fb4fd1a8969e98d234d077b1d16a06f489e6ff61c7b2e279dfeb51d25b5e979a74324ff151406585e13c39adfebf445f4d08383282034903aaca0c9d617be84217569a34175bc0e294db6d8135ac3f5740b480f2495ed9fee8c5058176f8f9a00b90efc41f0d0dcc3e3eeff9a8b12cf893aaf221768907db9765498a68e26d98dce6fc6706257ab61638262175fba0e0d8f8831cb83f5811c3a984a69e1da1e848776c9fcf3589778ecf7450336ec283b1de4eb61a36ee0371648fd4fc43dacbc86db15c841c0fe14a5faafb4c5ad23932cf977b1849bbe96d509fa122d468e10908a20107d9183c10367d312a61df3e7588a41400347b5f9e03d905ed37b57194aabbbb3ef7a13f98a30f6065fe5aaf2e916e526b5cf5e7d4b148a01bae113316af4bfba313ed50179a5ff9619c1edad0ba13e617c7e44f6761105eb636c19f31ad8ea239d80fa9c4db2604fa41860 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 112500 781 0xad87e7d13942c0dbaeb9164e62bcb71a574eee19fcc72da382112825f7cd82ddc6453aa1b3533b300afcb95b6aeb08d1ade6307d6e88e9b8311aa59a61f81d6c74b23118ae51e0c370c048928a4d87a81f39e2136befa35f5ab781aaddca76df4d503c46d415652caa9481476be3cb695cd6849ed3da115db13b9c28cfbd59463cae382ebe0b45be331d88b5cbabc225deeedaa7dfc316060fb67194dfc23f5e1c71fcf34dadc05bd66f28c7fc45917c3c587b6a0b92f38ccc4a851783c4ea0df8c09f249f39b116ca7706bc6683e2cf198697bf54ebf8b23f52cf3082eb952ec75b2e826ea176c74b220762f2c0ea9e86dc23b5e3c3cbd95aa6a64693d91e0285de264187888e2b8b1e0172a750b19108a65f60760b4396da444e076f61c136c2b5c3c65c49d8064c34dd5d94439e2f00e5922666b0a04fe492a37bbc6e92744b0504f14d499b9785160796dc4c72ddabc7d621804f773a2cc59eec49b61ce54cd66764b9426ef73395eca51c45db6571e44db45599f6705130772b3d015916f24ee916a6a9133e313882c4e26927ead5ae53c61083740302d1167767aed0400c6f7f8e1566f5739a8e85f1a44f914ab (by decide +kernel))
         (checked 113281 781 0x20983d099d1160b676891df48b058f23f448ffd7bd18b7deacd8655b2cc17a13bea5fde633d00c11b309c1d823ddcd0a38da25f1232ed987e9671b0ca3eefacdf4b7114b19f926471f993add9e7d64ffa327d7ac1d7857c11861f8f65d5c4c5d211844aa9fd1a59078194356cd6b6fbcd55b90d0d6d45dae75f95c3fe8b7b0fe640d2c564e2b3ddfa629296f77e8169775e4f2fb5a95eb038db241fbee658e56825d168dc53bccc7b0515ce1976bb1d602d9771f23ccd93fd54bb52a6f29eec076a5d5806ee1b3462c301e758cd49909e6b808e869d8a691227a787f9276202dab8b9c308305c661047109e4a6ad716147936e4e68a49366af8a2e31953f909dd917b550f20b2d45179bfdb0d8ec6a5e7a5658587d0468c48a6d96341846c165a892fe876cfb29b87318bbdd26f59c2de374c62aa427aa3397ce3f6aea47ad8ed85d22b88c2234f38c1e1c2b3e41a05107043638e8fc834588c2dcb42045b3495cb8992401ca1d12a52ce77a558a8c47fed78fa2db18df5fdaaf44788d663755ae48589a28d3daeec1f8727aa21876f8d95e966ede1129e16dbae1c6a179bc6cf5c37065116b9b153400cc43fd4bc9fbfae57b32c1d45216e500feeda624 (by decide +kernel)))
        (merge
         (checked 114062 781 0x167db587544c44305fbc2f75dd01b3e71897f7589a0d9918b87c129138f3b3b75d15cdd5566df0948daba8e8ea7200b3b0c694b80b050d091436ac84d9c5e90dcb5ee63444180e563358278074d4663c0b1caad7a1df7f3c1ae360a13de7c0ae8d55657cfb2996efd79af0fddcc967480cac4bcc6d3b41f8e1aac5a98a0d504eadcaff3477f9992f5c254b3cd3b3969c8033a699e2c974ff32cb5ad5eff1246176144a1d548b4c47950da41c802b54e015c45203ce81edd71a35cab8e048e911daaae4e5efce40c78d149865ab87a00934f7e1e2692428eb535142b365e32414bd5dc53a028eaaa0bcbb98888d39a303cb4c3862fc51c6a6f05a8ff903b4e8f6e16a275f38ddea2606fe7547639e5eaf2f90b797663ff64627de54cb738faf5f6f44528ec3afe5886d6d055b59045f8845d30e6a319b9b5aa81668e61dc8d6db5ab477f9b69b2e99949fb0dde09b5a451ea50f8af67560712fd55a723e02cadb23b7c3dd4f50b99f8a73fcac74251801507fc60cdced95ad9f9b751ece57ca94af0626db38f00b3a7b3c6133ebee03cdaec96979d04793a77dc87a19b41f0af61ff6351610a64ab4147d8e5ca4074e8293a2bcb6c135dabd1db54772bf3a4622c7ebe5c9bb517675046eb2ad66d30 (by decide +kernel))
         (checked 114843 782 0x16b56498cb239d53156b92cbf0ecb279c4beb4fcd0f54d7392c620533a3f3b10ce0e68881156e3c090ef67cbdae96d90342a182c728da3a74960d695e6e13f78ee2fd79b67c0685b4c2de55eed62a0fdcff8733a5d1e999b7be49c88618baeab5d3c66c45f3d76b5f6634c48b18c36ce4400acb8078b0a504768ea7ee9075581e7f994c81235222377a05945fb27c82d1d6f61e3228120c6a591b3268c932749431f40d7de97f919274ffe004adba96895fcd3938023b1c49210db58c4b1acfda0c3d8dcfbc6adab897dc05f7693c5e8fd511f55a9fc8b506df49bce5aa1352b709d45661d0363d03362066cf78bc5c7f9a95c113f57eec07a878ece49024ac18d9056567e469d0c049a47408ca63a828f46b70496810efe37fc32a66456d55b6977d7ff3c8cc4b5e0f0ea38c6f939acc88a40d1c466d771047224a5d2dbf6eb436e4a5214f04cf68e148453500bcb4c41ce5e15504c6cb3b6a9f7dfaad3c199810ae17f8ad4e0d69467708928cbbdaf1a1b1fc65374ecdac896e391b1d0c3ee23b2bf5e0b7869319f01e6ee92ab46e40b416865888715856e9085f46d907f2b4105c3c350c5f90e20494c4caba88f91e888a93127b (by decide +kernel))))
       (merge
        (merge
         (checked 115625 781 0xe6431530f8637690616470e08a7f6af1e0a08d6714e0831667224dde04dd92349136d3a8c4ce5205dfa3a5f4f17c20008baa824b889460b1f14011d513810440ff71b1da5e236139a664969cdc8959614f3e2980add42a0b2d45e291ee4630cea25118d5c4ecebc1a1a4896bdf23db35b41ca82735adf9f35a59f622582bd2ab4169921f7a38acd05b177257cf7ffc4a8ea3b9d19445dbd7b2540e2a1cbab1c693d7d3908fdfe4f6080b10491456b489b06620aaec2fde510e49613abb43ee94feef7585e16fa5b7d6fb459da2cc592173351063bd8c5479ee8b90be76cb02aeb753d67d7ceb89ab8c92ddb83e669f310eb33ea0f8765fb0ae5d1f53cffe1ba22f32dbe8f6f042a93a28b0274f50282ac3e8b07ae6a35eb8bbe92cc004655c8df28711d1ee2d0ce9a412b1bcffeb4416cb5ba7b220085b4474141db7a8a48116e7fb971427b5fa14afb86b51371f18e213791978ab861c1d5ba6ce43eba71ec416327663f58b3cb96bfe3fc1771b3e69662e9d221e60521e91816f15e63facfb54759145ebb73ad814c0e1e04528372257f45b80da9d9e5f0182fabc87d1616d2fb8c6c624ced572991415deee01928c15077cd82cc696741b8e1b3a0 (by decide +kernel))
         (checked 116406 781 0x5b4525a9361df191f3d148ef008fef69606e1beb6dd0df48a6cd2ace296c5f39c1d3bef2602d953f98bcd7cb0a4fedd8e6b9eda1c9ae4e6ed219f617240954c687201d4eae5f3c93b50f802092ace13b98d7816eb0af62cf04f8d06e8f41a6e86e0ee19eaf72fc76d1cbf75ee97c624b120e3817be4b43e25c5ad3a23de85086c26d444130791a5e3d7a789636fb9b9543cb954aa731bc67ffd013b28479819449a2dd4256afd83b33fea38549d5d44f25f7224407b8ef7737d4e964ae94573eafb4fedff67a57f089863a3b3bfa32e6ef6e1be0ce1bcc7ec71d6f8bcdfbfcae83f24740c805850adc5ebf0b7d1e47169694565231d94d96603670b2de85e74822ef1e197420a6f0c9cb8df1909265b6ad7379a0ed86a41db82bc62104887e7d27bebc350c0fd6083a83a7ad2e0a341d1f4acf289543f5a942d8870037a2d87329e4d722bf0db60fe33dcb0147562234b46edcc10c1d2d5e7c21484c17b614848f3292abac884359a7a3270b25034c84088eef9a7304f67c6a3d72967d3824db98c8f811b35a2c21475983b31c8a6892bd3da663f615258bf871d9d14cf8f53017808845f0e07d71d3c31d91e44853b84f06a93ba3995ec (by decide +kernel)))
        (merge
         (checked 117187 781 0xb8dd127ba55c3f6a35ccd4c402cd6f9813a5a4e731b7caecc5b733cfcb35975c7f57e1220c3fc582adaf065bbc03ceb549d0986511c763eb71732fff81e9a423340b0b6b6705dcd2113bc5b1117cd192f38fe770e56baec956f8f6d9a25eb6f549de569aab426bedc622d13ff1dacbee580cf152be4b17e91670dfedd1eaa8d9b31ed0805408aca9b6090a42999515aad08a7fba496793951a3888b5f44fdfb8292f7d65f039f5fa99dcbe402e14819421aefd74ec1ba5139990fc69bfc11bf6066094c2fed7d85b732674ff752ff77f552870b87b642ca99374f76e50eeafaaf49bf18e99fe0cc57ff84bf4bc775abe811fc4c6beea731eebae8cc015d866f995b62affe7d5fa7b4ab60f97c3f57948dd40e8907c25e707499f2098d7d5f4c01c64303e578e86760b126df03e8d0db50167fe7c9e5c0adeefde1c668ed6a66aa0b81135a39940fd7cf64de4ce9636471089d9078240be70cb05b09c3a6b4e3a49d8db02aea7c74f2646d143776043648b30b544e7e56beecdfec8bec26e4a83bed0bfacf4ddfa34420785d6811fdf7c4a631c7e72187a9b2f368b3fd4918f676975637b99b0e2583dc66bbf3811b5321db4cefa30c91b7e86ea65e7f2e9bcaf983fb69bc522d43f98b0a6500e29 (by decide +kernel))
         (checked 117968 782 0x72576dc94cae9eb0c643161069582414971821481018113c5b26d80241e2e074561f421a979a6f4d01f256e7bbe4c8c2aa2cbcb6abf4e48212a65c101c5c50d9abe5429e00934d9f2fb2828dd799fef93089a6312f1f17039c99ea30019aa109c6c577840bc9c96451a924e98ca638f0f9a1cc83b59c73f5a95e4b9a8c89b1eddfbfa92a5f86b7d6ee3e73e7e601ef4b5f35d8fd07a0e4a3f0dc82ddab0d4d3420c0389b8cda15fa5f2db6588f03787750bc2d9b2c99d94cef77c137a40e530b2c8593e5b74de431d21f1c14454f6e3a0a1193095350fe0e8f153e30d22486494fab28ae1e4c6ecc1790d4099143a48fd7603425a89ac9a3b39d3489402ca29597de296a441e86b09c9a7af6413a57ac73257fb109d97b6894d86dd374caf79c2cb8554b280311af93830ad67d5ed4188d54bb01d98c0503a4cbaf69004c8d1ffd77aab27bd9b632f89f8430f8b83c218f790b5770429323404e016ae847235d6973534e33217318dc9fd52f1e205901be49af2413918b0a219bf75c59c3406161a56be40762d834c5c8382ca55c35e14b0f2ef2c716d4aef626302e108f6c75ed493838ec5e8088b95fc1f22548e0391617880ad42 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 118750 781 0x2a4aee1afaa5800b274da7c12f41cd7819b6477565f7c25a9aa1b4e884f096560aebdc4effa61f52d46550818866cc5a7ba921bf35ada781d75335e98fae5c9895500e5b8b2c1cd0c74c754587b9a0c6a23dc45e49fa35ddf6002489c6622034dfabaec75066c3be4351a1f01d6f23ca177d5876e0abd58716a61e9eb4c620f91b93b913d3e34d33575d873d6f2b2fa6ee30f9269fdb1bfc0c32ffd1cccff6b132eabbc11646ff7c6d5c8002745722c8ec5dac97cdabc47eadcff8a1ebe800bc97b2188e6b38dc4203759eaaea56276bf4ad89a1d5f957c45177e837e92f26e7a350aef721fdc19c0f52f7c69c8d3ddb3359967bb0849cf27139d66516dba10a2edbb16c312d519347323a52ff71f7c792fc8112cddb4b9ed1e299f926c80342f86ddb67b297765fcc672da3d114dd6e1669f720a792d9e4e9e5f90ddb9bcf86db0a1cdb53efe730c1ce5e251775505a708b55746122087b66e57407e01fc706a660150b59d00eebe9b851b222d8ea78d01d76ad64faa4035f21a2a17adbad7b5e39e081b33c7659bc67ec35f2f06f7207db016505ccc2a4da37d7e4807c9cc9645f067e432cc2be2d0dc06d8e12abde2983ee04deaae682ccedf747a6dfcda5d8ec8264 (by decide +kernel))
         (checked 119531 781 0xbed6440e7e071da4617e567be6fbcdecfaf8cca338e451844a67b2b88f2ef25c864b24dc6a1ce814aee1e11b42666e4b81ed40c488615033edbfa8d63ecd4b5e8c6083c30dcb22b3d5342fdeb8c28c4ecf409f0e8f466f17212ec27609b8ac9558c473ebadc18f52b6a0d4c6cae557dfb4da369998b33615f2186d02100dc4fef68f517ded23e044daeac309c139c6fb1e40aaaebab221e58c7ec5f47f62fa0830ce41bd612a9827525dac9e42d8beb6c42dc7d851e2e0a85da327f826737439197be86e1279553de55e3d487d56b62b4e829199af8b71b11222969c42d34134f925507feefa2296b8f979210e34ea1f53e898d9ab0b75402c369659415b24559cc23cfac00e8af80d00de292b478426e6006bfb103b662bb40926f6b6bb9f50b0845a3a2cb4f9716cce499a63d498dca41496e84752ffc4a31e619a98ebdb39cc8105f835fb1172d9bc601eef038baeac648c49b21d7ac2158f0a2eeb19af90b701aa63dc554a1b6faf405dbf5011b1696871b439913e68a36f4e8e5e91b0bc69f114f4c64be57887332476ab862b7edb735bd52699d27588fd950e5f8ccbd5c554f735cdf26cbd5a47809c0a4c835f163c611cded362ca1de1be9f6d5 (by decide +kernel)))
        (merge
         (checked 120312 781 0x1209165667513cb86b10216f77c79bb49c9f3f6da5b103cc376acecedf85b51a58a1c7147348ac00739030fb2cbc9cb337898e34f79e14cc582c319effb65d691f9f14d0fdb15c47543c3b54d99406deb4070373d6ca7bc9cb4aa0d0c81ced4fd74dc97ebda7e3361e2409ee25a3cfb26a920ccb2be5027c5d965e368ca4d8ee81635ee66b93962f073937422ce41476892344480c3fd4d32667ba67f2be13f9d85b47756a9023772cd2b15e6ffcedc85577e81903c57e18f7e9d9ee0cd570fdb99a0bd8222d043a5c3a37da1ebff5f67e60948c75fa850a0c65489fe909020b00f31a3193bbaaf99b2b8007b01079c49b4239856f7927c35b65d7e3ea11688d1bf89d70d87ce089f4553b14e21035e8f1e29d88271860fcf41e81a74b5262cc6dcb4c985924f28947030655fa303e664cdf46d636dc5877f41d8f4c2d10bfd3192b659b79df7ca86ff37c1ca029641dd17858e578b435e4ee920515b016be2aeca9c595065466e62da197442e5bf6afa4f3759cfbc856e7316e9c8edc3cd233263310e05187ae5e8104769d8431d94f87b61f50b5c7acc17eb00de16c91e3cc0db55327ad390a01e7f7cf9adf84abaf (by decide +kernel))
         (checked 121093 782 0x346b222ddfa9aa3f6e04f403851aa5f8a7f5f2640c46b8789150aa922de09405bc9c38de81fa07e8c14107131b984c497a9c5d4043aee13bdba53daac4aff8d13d4ffaf6656a836d472cf0d23c4f5afacd565d7556ab191c893d75a2a9511692eaf6896c51e67d9e52c2db1b42a1f8cecd47748b140b92dbdaa40d135415be3ab12d0ff3cf7533e2709a582912497373972592688281d28a6e7d7c95e32e460e9c540003e9bf8928d4214c14a88958a675cdb338ce1053c147440f36e4fadf672859e450175066b3b83c227bace96ce88999873e11fdb31c004cda12fa620db2bc81cbaaa6f507cb8e7832506787c6d5c1af57cda8435d46649d1e59e9bc6a1882194630c997c54a7458303b2b5c09e8e97bf363a1ae5b7936175a3d6b262f19d1044355ef5b534b8647f143ccfcd44754092c7730118d92c18d6c8a16927652c56132d486832d4344302e72686783c0dcee69dc3904b07e51115164179456cdfaabb9d6abac4b174fc7d12242bef90bfab2e8128aff2e3fd37d968f40d424099374cf73d55d1aee24493cf51c4d7bf57251ce1c4b0f891cd5f20b37344880a5109e044721a8ff12becb64723f7b017588c72553ddea69666ff95ecc18aaf055e (by decide +kernel))))
       (merge
        (merge
         (checked 121875 781 0x10abb45d5909babac44a3788385c7caaf9bae155853da2b5a6230767dfa00ed1ff83d5c49bd813eafa2f6a6f1a75d91abb733decf279a17c7bdf70f4b14587a95854963ba4aeb21c2f3c3b46fc9d6f268e4305ce2f73e286ec2521db9b0dc2e46770391ac34dad901500a7ec81f662c58f5f7ff5f0cc39b0910a9589204c6fcac05e10978918864f667115ae374cbe275ded5fc55d5083966f113ec8f5dcae02a4e4adec868e7a2f1d8ce7e7c87b57d85d26a64dae59a5ade06e91030775e554b910dc1e5f991b1500382eb5ff52d54ca183e249ecacb4cbbd8544edc91d2037dbea543a13996910cbe5e150d0561f7f31e04a26c5747c6269223fcd596cabe811ec1e739a5c48c40bbcfa5ef943210318f5367549f8a5f838961a7d949822a3971793f1b42a226e6b7b65bca8304d450e0a20ba35f49b89a08fa461658df1620635c35cf7ee35a4386a49775e4a3fd1b3552d48380bcc4b6f541aa5a823efaa72d01eb73c7ed3f1b3fd969fc8b3efb9c59ff000709d07ada41c9efd07fd8212818d1429c8a731d91bd2f127528755a41fbefeb1806b3ec3d326819d1f2befcc71445cee56dc79d03a267235aeaf13984eb6ab06fdd73433b8d1966 (by decide +kernel))
         (checked 122656 781 0x505e11319ccde303dbb1620cb90e79dd7d8c4cbbede1b24efed5e6fa58469f49caf37711ec16467f69940c66045cba1f90843ad1cf7406115adde158c91aa200b54271c54fc157526a6301fefedd67b5c1dec49c8eeb1c805978602d94fbf1edc6b20bb98d5d2c6be58f02cf9d485148adff102f2d2a08972dec33eda399a89e3c654578fdb3f174dc40fc2f556440525eb9745fd07a8310c2f98b7b18772e1fea6c24f0e88f7a155aae011f24d75d54313be7359b74e619cdd404efd8e2078d07b8a30eb92910177f362e0e0e6d2c6899bd7b517d89855ff19b84a2c420273d3e675eef9862f1a585c2fa12336ec406dfff02d412cda5b62fcb6ab8bf5ce928c666c06d28394f0d6e5eca318dbcc4089dd66384a2558dd2b3404d568cfc81615909d775f802d775238e8fc160135973202fcba3ba593c9b8f127d487681f3b3177f476cc62715f810fced42ad05bfebd65a00e62cbffb6b690ca6f20146faf60fd66f4e53c15c0f3bc041a22a33b52ca79d8ebdb7288a8d6a13d54a444baa74beb442a5a78d736f72ab445154084fcf8474990a5df5da98b85b3011e4a21afb4554cc8b4e51f9a21c5394f798de0 (by decide +kernel)))
        (merge
         (checked 123437 781 0x1f31def429c872fff4273324ae13df9d2e0071bbb91bddb1a09df5f75f5db9f44061029113d41efada8c7638d7acca497dba834746d1ea8ca7443ee4aee3ad8264577673b350be2a246321f9c3c2e5ab26f435621696de9442bda31420bc13565a37681e70693a7748bcbc87de7623727995f3ff32de6cf143a61b8534b3d514820f93ce7deebafa083a74ca2a8564d10eae2350204168628d305b338b40008df40548164e5e3c9f6924b143c357cd3c0e5e69c18d738972f580aede78b2a4e4875924324b346e8affd2ba0baa447186d5c2e5ea0cfbd1a224a4aca8b4adfed6810b57d5ac8082471ee17ffa45373d6db89975cf14ff5d1b0eefc2eeacc2c0cb54f266a395c3dcad5d0f9c65f8ed578edae20e8f1de456504ebed0dbab27e8ddcd10c5187443c8c5cf86d9fda4941e7f148a773ac92e8ce82b03e69e1b3ee7ed83a2288c4219011290a1d60f223877d55fc23f752a5cb1c94cb4b0b20e6f1e148bccfe9d93f688d9cc479a996c8e4cfdbc2f519d1d88c84fa4ec7578d3558d6f7a5ea4c0a08c2961851488c64deba428973c21723288528f07894213adec6cb7997eff5887299d1854c5241682512e6716b91bee47824345d36469661680a862cd934e0950334cd8 (by decide +kernel))
         (checked 124218 782 0x1afc486d6b368b6f32a29fc91ed82f956a796b465eeb1593df6a210d315f80546db9fbd91232c2d7f84aea0d69d0d93efb6d0709956eda3053878ac0a2de892f379199573c53415b2d79a4041d55bb33237f0d5182d7dcea22dc69dd0875dde14565d989abb150fc0c1553cc0de7a1d3d7d9c880cac395f55991db51af7cc4fc20676fc4e0afdf327392996ad5ee85c50e67e7b60ed5efb06c6a38dcf780c39901d4d23e8ed6e6811e721d34cae8c3ad55cd56d88cbb27a110a424f6173cdaf015ded20e01924729fce18277919c8be132feb8bc1278a77d8eec5cb5e73c9a50a66460617d454809fe0b9227c89ae32a822a79a7e242bf6c88e3bc50342de423df59cde1e4836dd08a45514f23aebcf66506a8f934744f88c3e498ba6d081c7fb0929e04204fdb83148ff9ca57651f93cc9cc3c8046803a2e3b380367dd678cd97739b0efc7c53a12db85a9958df6e436e9a4637fb5ba3bd8a5072adff8a28c91a4d0be14ba1c6b9de6cea639a54be60153fdc5246710e24304ff775b9ace17db6ca538c007dcebe079255b75ddac0d7546867e0732e4df256e3b82290cd4696df0fde8ba984aadd4e6fb2e5a86f009ab8435f9fb67cb0050d08f4dfb357bcc39c56cd81a4 (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 125000 781 0x1f64fb9635d940228fed7179dcf8c55496b205cd98ae8bd394ec9751cb0ca8dd2426424e439c066daca07165e89e5192087d273e277de55a96a5d94dd0c69b5851ffae72846277ff0c76dc3d0da6194b628f341eefe72bf7c7c8263718800c8e73612e4abaa1db231b7f48d2f6c0829c54970d61d2460efdd4898878733db6ef8bb597f668a5131676844998abe299f2c4cc33e99aba3405615ad95d180b7c79a328fc89580485a4f63e57690b4b680f12ee801b66efac4c0b8a9c1cff727d223ba6c6476cb29e0fc6d44122457a059ecd13a2dc03bc057177475da87362d6b205f064a7eb573af1e6c4e85ab894460446e1a743aca37aff2b718a2afe3c624192b8bfded8138879ea637d9e44965bea3b37588d5f9e32816521921b2a4f75f1bc1756e9a582cca3134a66d68ff62b3e3a6e96826edfb4e7b3ee2d4879fe61a7942be3c9394f6a176a39a064409ec9f7d89862ac4be3e5b9074a35afe7c9ea6701c35f552d21897db36cddf9f875d33ae654520a32d68083088aff89d2a2ca2194a5f04d9b319ab39b118d9a1c056673c049c456f3b4cdf49edf45c026b02881fa301d3eda72ce049c7486148f610e4d0f27a26e6cbf6d0e (by decide +kernel))
         (checked 125781 781 0x760b7aa6b434dbdf46be844f631b28d2c5d1826f05061f50d78f0757557f0a3685e6f4d50243c97930d759036debc05f96a60c5ccd2b4ca05664f770847b0dd8c74c25f0d95f503e31aae773d6a350a1f2cef2cacdbc0bd621631251578ad5df31cdfbaac848cd33a877dd0224305fdf0098b235f01ea4058bb3d24fc0f8382e4add4bf5bf1604181239bbaa74aece3af707524d1a26b4d3f32a9c0019b20246d9bfd4607ec5be4dec01e273575ca9b21f8dd1388dcfeb5043e5a92523c62015e48cde9ac4013a568c514d37bc55b19763dc1faea961b453b618fc2d04bd92449e6968f8d9372973aecc36ac5fb602c7321c306c4b95905b3ab971d84b2b4181b6295691eebd8a1efaccc6d3e9dd7edf9e9b249b77b50bb720f9dad57072ba98299c573ed97d276c75ad152c73e734dc9142ca932e87476b7682bb59f030385ff369e0a071f372e4adb94c939f010515dc9eeaef9282eb754a62ea91ff064b81fe181fd4581b3ada97a0c946a01366c63bc6ccb2b6a5aa5fd40e85c339dbd03525483524389f15b0d036e0481b5af9656a6c2d8af4dba5b56a81c17610151cee45fdc89128401713f5c7d60ba065b3399ec603e963a519830994 (by decide +kernel)))
        (merge
         (checked 126562 781 0x1e970d856d92bfdb3355975fe99ce44a645c833f9a9cf11d778154989cad9b49cc50e02319dff490a07eeee5c0bd9d911cfe2a59a362f44c89a3d8e9a32656a545e7b2ffa802c0396136f3464614ab9e616b039b0c8d354fcc0641ac0e3e0c0aabf560edfc52c2be13b9841630073f8e656efc405c305d459f4a5f13d02086536d21861b6843dd11c34b90c896b50542f3971cbca249d9c49eee06034965ca356f0da1b742ac7d1fb1e348811e7d9f011f8003e03b3d84a139a56285738a70593be2bdbbf84b690c8398f8409cb99de08eb7892ca49eb987180c818bf607281ecd3b2ec420c99d44e530b234580327fb5a416edcb22d985fa0983368a18c45f81abe03330f9c2f751c41ee87a1a8ca3717319baccd030501100bfa0ef3e1651bdf60bf553a39ba2e184f6a4bce118ae0cc839dae409c708f7122b1c24bb623a45e92ac8385aecf6bca1f35d52af7c9a6059c9aca80f6d4a7edbd7c53bdc49fe284da79312c61daca99643340643bb2901945094b06bafca2ec99089eb018e0b907f9725f960e5a8412d289ab68423997b22497d0453bc0f3ce857284955e72a78e28e02899be28dc036fdac1dcd6f08e5b81c1ab0d27e4de13f8c9a613ef24 (by decide +kernel))
         (checked 127343 782 0x15a650b1c373264fdea7618517f0206b8720f321e3b91b0f29483b0a044991b5cacaeb6d06f76f840366670353d346b15ed92cbbecf00c2c92652991c988587f530ee7d43266ac0e71707d3881ab271413fc42da5e8920d4828958b326b462dd84341aa89c99cd53d47a46b6a31cdd9891bf0060c16f56f3623f9ee95363b3782e8ead91bb9eb0fff1887a2c0f5f34108a2a07557bb2aa291d5a2f200fb82c8ca5aefa1d12477314d9d8a06fd1ec2c513081c0f94534e6a73af9c9d2d9e321ced0f16ace3a2c6204bf43b53f5b2d72cb60e40caf59d6964531017c8a307462ff3581c9395f6e25ca0206c1c4bbdb4f03e7fd00f8da338c8ce5c86f4e9ae6908c6b7cb94bb99a93d50b3480af9a98b99bccb2d020ba1a434fdd441c086062e6fc421d2652d42594b1df18ff1f3d2e916d413b2c243ee86e0408225ba252996e0029461d9d47f14e9a471c874e4a0edbd12f420764a1c6b767984aa8193f788f670ec6ec762d46a144ff1f6b57c0f6a00de5a645ce2087d7a362e2c7ca9e34d2a1c8e9b29b0bfff8c927f5a8b0bf938b14663226230a5fa67dcf1886f8f83afe147d76fad3abb14ede0e7b0a27ac50d90 (by decide +kernel))))
       (merge
        (merge
         (checked 128125 781 0x43b8a9424a38c7ec2cddf7b221aa0d79f8b66c90ea603e2973479542d3fb33eaeeeeb664da72852feea665702fcfa634faed2330442e3f8c8e8bad11f9c22b20d7c4c211f76f38d9e38c9dccac022e179f1715d2500319126b14b55767503c18a98257a0b4433cede008713d0e215f9a8b424b4a4cadd6f033301c6f90189551ede7b6f82af056b2a8fe1fdb69a1f1d4afb565b9f4e46880bc5901113689bb4fc1973d5e07ef1740f58ee176691dfb373fdfcfe0432370b76629460a8a0d6ef7616b3e69b93f58a97e336405e1f37714c97e9930d82ebe8322f79e076f98d7a580c7fb758f94aec5d5a96c8a357c0966f25aa8315c589d0ea8f49cd8323d61d6142b13b824b67fd61843e29d1592a5c0a0a3d13325cce48736b4587a93866594c0cb0939360504b0aea29618fad1d1747f2761caa6cacfd8b6f13de0275f3e587cbe19130f6e3a9068e9e284f47f9c13d12e3023d2d645a605d76408724ebefda3ba23512620db7404d4853550483068e571be2582a4dc7f13ee97abe6950231b9181adad723e01d4db7d6cdd06f14ec3be5c4427199a9c0d4870a06f2ead27b314dcff172329cf4a517f59ee50335fb1d56e3e2422761887466f4884ba8 (by decide +kernel))
         (checked 128906 781 0x1990b8c562bfa1b115bfc2c5055ecf831a7e93418cb6c347a7e997dd8b282ec8e9eb4c3dbcb812c70c623ee8d600e936134e7a55d09c9f7bd4d143b8a8eaf0265f4d2bbd1300bc0e354c1a743c8eec62427bd67665464317edebf17ce7af5285d4706b577b2a0d617fb8d197bf3d6ee317c10a728bd559c032f6852fd7a819bf17c811c49473305993eab4e301b3c37d244ceeab1edb0c2525af0d9beb28e30fdb43b4629b5763a4bc9d827d679ef7ae3201eb67048a4c8d66ecefc09d8accf07aeaef09b4d05a98852dc02591b431728b088ffab09773347fa7f0a47da4c11fc7f7f12a08bf37ce3bd43e056e00faca75310d8c32594b7b0d37551509cf9cbea608f91a5050bf5fb622e79f233c609a1e99242ce3caf67d9657c2bc34c23e35755e85da0316eaef940d4c4ddd00a38eefeeeaf022c70cb4e1f08bff55f1be5e00e2a8a2ca9acdeccf67b106d81b8f34dcfefb42ecf8de4fc44f586739068c357b8912b2c50ad6190d6e4586ae0f9296570d13fc3ec50e2ce8e325abd09d2e88cf5ab35179b9b0418a18d5344cfd726332be104b7a1320b7e4e48b3bb3220b2796fa6f8f75e06958a646f1f728fedf82e2652883cbfa4b0bcd02a2 (by decide +kernel)))
        (merge
         (checked 129687 781 0x208bbc6e5a1b3e2b7f3d78f92c43c1853c2bbba3aee0a3b9a12edd64bd47c5b926b50b12c3278dc41a66dbb3836bb37fb0e66dbfe394cc10d112561296d75d9f6b318587ce33c87b0bf4eb4e95398bf8c1ffab39f9d0c4df7b352991d5581c70f9bd708c781fc1d14c79fc992f1d574b814d5489ac574aee852ad9eacc08580b7bcd9212a22db854b6bb1b5f6b4de8f61e30b07efbe842e742eed281ed862109ea98995cdd410b6fb43342476252c927d969e643a6165df08af40e3b1304c24c3c924495d02592a8f6e7a4e91afec2a17b22473ce34c4637ac3a040582d8b359355f197a84a873973b28b3ca517929ab11341dacdaa819b08c1d5653338f7d997e492b3281d23fe0240d2a7520132d99c2cd56b9d2a102a117ebf8167192377e39bdfefe0822d4eb1884b23e2fcddd0d45bbd27074e64717ea389d8bfa4bd4c6773e58a0987a9efd4cd1dc09940ff5476e5336f3a9a300439c54cde813aaaa54d307a3ae7e94182a17f23234a9e270eeea84fdcacdc9df27e7b757c4a9c9e585bb04547e5f832e585d49a782ed2c8571ba7548443d47cf8990da93542522074862cf9463da7d99fdedb8ab5f097a519bfc4d44e6bab2ae45946ba89e61f2b754dd3ef84d54cb4f2bc1b3b0f9ce736 (by decide +kernel))
         (checked 130468 782 0xeb72d0dcb83dcb3aa8a5bbcd16dee4ec43899339fc610c49a875c11c7707c1b95e829e506a6515600867d85eaa5fff2f0ddd5827e033b89c1006866959720336bb0474e4636a0fe5592114ab8424bf618b7a9b0ff14c4c31b764931951d9f5252a16007b51631beb2939d38d7d6bae824af52b2198fe3315c7c2622678117d4386b99625c9431f41e2da7669e0b2796b45fc88c27e742c0ce37f49761effd98df71b86bb76bfd79a6bd77bffb0019794ce8e15c9060494446610c5eee4e1bae37cbf70819b389dc79d9ab23977b75d65a57a9b7122dd6f90905a36c36b41595155106acb791fc073bbe5117a536a153a3f977c93bb7119ad57f8618cbbddaea48072eaf187d0e4ef0cf3191e40043e4aa5a42348529b861d66bf6d437791f6e4ca63020cca0b3053f484e3fb1c2e9afec578a3678c70e88fe62e03550c4ef4fb30147edd45a0fa8455e84b1d88e0cbc97a9bf92642b619df102b774bb7eb718e935ccce6e5ca91713bcbde0605eaca7474b3800c3954a26594ab794ccccea9bc70cb05d05e83f1b038aac7e03ab5d6c120f59788d959c3436e3f632cea50690fbf137d9884357dd26b67337141cb409ac949fa783aa481c8d05506d236f80a7170 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 131250 781 0x11cda94bdf0b505cbec21c7f29d039bafef249beebc360ee6374b447a9a97fbce797a920d2354eee8758dba5d908af99ac96b04c577269deea1fbee995c1c7283f4d47bbf0c786254b972b74dd1c5b78ccee40dd57e71e02a85071c55cae90adafb982d2fefe58d2b00bc32386e827e58f029c1329efae7d3a867a49bc2a0bb20a4a100387c493807a8ab575b60b86ea01a89c97bcb73950dbbbc0e5633717c042b7b37f32d5287d14baf1aefe0b6610d21fe38b9e73e1071a88c0a8acd8c1c23100062b39cd601d64a0cc143d7be7cc6eda793babae24584d5afccc2229b1e88793869cfcd294d2f24a4bbf5c6071cf117c6a3944ef0b50412c84b57d56cbe069464ce2717b2ea474e5e7136297f53786eac7842fcd5ee79c564cecd9799a2fd57d8d592afa8eda6b12dd0c9f8d381981e7533809c8b82afc4a60a2530f9bd3227f0a9dec974106f593de00bbb43b126954d4f36002bb85118713ad0ace29326f5bd23e9705fc87760ad5deb14370237f0c4ccd3fe94fb332919360ca878315b0e7097488b287fe8f333707c66eff58c662daf372a9ff6c5c358bcdc43b7dcf6164707597c52e937430b576838d9fe637ccefc99c0c9c39dcc087b95150237cf2a7201dd413e784250ddb7198aa81945f8f6d20d7d173d5e43b (by decide +kernel))
         (checked 132031 781 0x2247c56ab0808dc06ca4470e73761b13bbbc6a6c285a7e8bb8fe044cb148a0ab704254cb6343ae04dcb377e457724569722666da10a1169918311405f2937d5e87340424250880ade34cc1e6c8269cd1afb94bcc449cdf2e37f711086553a86c6c49aedc18308a5b7b7f6b13e511e328046f46f4919794732331b5b84767d39d1db5012e3040d41c9690b0893195c7b7b9f085b4565241e5d4d21964a7700f320a7fafba7d6ce42664d2c915d530bf04581c72c7dd002947acca9981ca7bdc81a949ed54b6f560c4ee4808939c4251ff1f431e58ab85ba41cd38b684c036eec6958d2b92136119e7686cdd2152d24a47140937aadfc74c721213ab10eb867b0fe9562e8433a8f71a20fb17efd63cf6b7ac3caf112b820b36f0430f9943796853aa7cde30291320860fdab2fd14593934baeb24833a4b83ace8da0c4996cb4444a98614295891a2fb847d0e7638a8b834c136878efe043effba9b9ad3da4e47a2c3cb2bde685afe060050f3b8fb5a8862808ca3610884cd43ea941ae31d0c2da04b52e2881ea6020c9569f6de5b6c97ba171911c8f9eb3d98a0581feabd09f976aed03ee691fe4f33df7be741c9fe64d36ed2a6e9b0 (by decide +kernel)))
        (merge
         (checked 132812 781 0x23f93bfc057f449711b7ec79396c985f622fecf5c8deab21802ae7e4995bc3b378fce10b068b07e8c795c55f4a777a7d2c85f408a293046627b8ffb8073c40347a62bf8e7396173c41ef6d4d3402ec176c4e6eeec4dda34326bf8559c504196fb053dd062af911365b592c0524286646c21a0428ceb286b67d5f7420a78d746125250e861c489834cc2eac1f9005f78bfd67c9b66450a11aa140ba832b5cb0cfba7d17092b6fb35d76809a4d5886e7354ea6d348ef4f2c9437dd7e1297229eb5749d5c8681dd974ab43747018614eb352d0a8e616df90f69752772a7de845d4dce03a9eed60eef9e208613d75bdc10e781f904017250e979e7eeee444da2630d7ca5d4e65c87a0fd287a6e60120bc1ea4dd17e4819fd17750c3b1a7f4420ab5bffb1fc49c7e7d550eb64f1266e0550027215a98041001984e3fc1da3a48f75f389bd913339c85c93052732ae48359048c42990d649d9464752bce7ac5ac7d9eb534ce77f4d9248f79ebcb36367a19f9b73cb9482700608b576b3d34531d0b077199317bc2e373515436036a29d41b5936a849696d6331be1a5e492ad7a8b79b70b2ffa3d72f229c92192594ef7abdc4833bf3e801c7fab9377b759eac91031ccfdb4a250 (by decide +kernel))
         (checked 133593 782 0x2d82124b1e78b3e222753ed18094264ff886059048a60df73dece30c7ba80f5b97ee10034e06114e766d0e00e085d5ed31a0a0087b8ef14b1f44f0dc1fb2abd750d7c7d221b12741ef04dc185ffcf21c02fe0d64e5e2ca0db31cd7a9ed8a39fcc7b0f0899ecf34288c780eb185ad8cdf7f8a173c2a0871f8ce2c20d80c434f84599728170eb053ba09057d92d89333b12eb5ac8b73bf4b87c3123d18b01d1e7d087cb2333647dd859bdb3434eb88bcdb0a2ae957e891d61cdd48cbe014ead3b434961bb82c1f9baa32baaa3876e987a8ee05bca2b2b084311bae88b18df8ab5d5d7d68a53030449230f79b6b621c971cf43e8dd11fb63e2c3565fdfc1dde8a64d54f3b08e724adfb5a9e0167f389afb16ef455fab7e8418b42a303d0d1e7d2c8720b967537a50509d657adf0f3905f6ad70657a3d1fb5bbbf99bbbd889481e65607a195a17c144d2f9cc3060ab0f75be824d6098a8c870c5a848be750ef1def3c92a2c8a1b4b51b04d09d3648ff80333a153b2e03a431c811fb76c8b8688af1d08fd9edf9e0d8cb8b3666b1f6d018e531b3fa1d9ef3fd8ef11664d4c07e8c95789927b29d7eb25e46251accb5f940bdcfc680516c57133b4e71f8eb6b8206388944577916c689b562 (by decide +kernel))))
       (merge
        (merge
         (checked 134375 781 0x4682ed507c0f930d09a4c25965ebaea4ac2e84f12c551f94d85fe5ee560c9d35c809261ee30e7650c06925b09c670392821b8e62ac9f7d685177a4170cad7c7570dac926cd493fb0f953a4d5befb0e8afa438de836d2974a42f99299f333c3e803f8e8eaba6b2c1e39f480334089a8b0a2313c1cc7bbde1e764537c4480f74bb61daa19e802f4f1b50475031d40e1fab328c699e88f35f979b5e353e0c2d2e66208e11bb8b8ddd43a4f628932e5aa2e75af65825509b8db22f61244f581aa5b8e62428478b3395606cb368031fabb8b72676164af004757efeec64d88e9126836797015a7124caa0b9adc91f0f15529c6d1a63af3210d640a3985e3dd030101bb4991a4a99b3b9558b6445f4787175291d6ebd63f8d227ad56d8a342b05a0cf5769dbf9539cef2989def546d6e78eeebb018a82595a01573e39374c63ac4ae068bcf53196b80e2037d15098146778cd64f6ba2bc55237373a39f5a864122811fce79067c6d32f9e1d4d6dec1450496fb48136315da471d4661881899e716a033426cccb05ac8ae3f556e11365a524990df5da2b39a21e9d4db0c8a2073ec6f0f6db24db4d86cea5a68e03b561523c089ccd0a4641ae312587050df81939d44e5b1ae340797a836d8d3ee6 (by decide +kernel))
         (checked 135156 781 0xa3bffa426a8420252b275e10c5fbe8113f89dd6a13206d5579ec73681b13b339417d87b3a829e4efcc24ceda97ac34cb4f18eb25e15ee7eb682636596105c76513495dfad74855d305dee2e27060f326bde42d03278984689b1eed2b8387bcf2ae89773db7a87800e2bf0abec9af351f9d79723242d3e3759126dac12f43bc77eb3aa4abd0446568cfdd53c569df87b0d913d8fd2ee350ac36c657f0933d4944cd717283b941832b4262fbdcf9776c2c238db8ad950127952cd670cf8a7aae91548213108b68c1e361caef996ecf80b3c92140194322e79aaffce5d47d539e4f3c4ca1644c185752d8307d0f5b0179a7b21ad3b2c70d42c8bd7a3b19039bab912eb79039d4c0a9a9acde548fffde6ca4b2b782da87a73c4aa1db6271f23554091f6540617ad41bf9adb212b25845d9beec642f5c22a2ec23828661766709c90ed36df161cf6c40099f41974d3700fa7d06c24650e49ca41dac4ca92166564b15834c2c4375041d7d19c234ad9048e0adbcb67e45562275874992169e820b2be7b17a93b6df4123e8d9edaabe71f44b300ef6239364c1b25863f11be27cc794a4354d51a53eb54de91708cca230d93beeba60cf87a9a40e21532e9d4c8b045b6a1b4a2c084b2c87f0853c7dc0f306b44c (by decide +kernel)))
        (merge
         (checked 135937 781 0x6355b2966e4045939a4fff4231a763bb21c7a6acda608432f17a8c80742aa115f1a8dae234aad13f5c1255dd03ca53e9ea4c2592a3695ccee98d4645af05b7d8402cf87522ab9c1a0c36511450f3d5bf1d02d1a5032d891a67c2b19afcdf1dfb431199939951f966f06633ecc3aa83dac6ad04dc25a316a08950b3d87a571bc47705dac2eaf3c4fa4ca926d38e3e9b141f74d8ab5f5cf20edf02a9105f8839056e675347d2104be978c56a73bd4b7a8864c597a7d4196fa093b629d0be4b76e77b26c775857403c70761dd2de85ec313f69e4110a765ae35f70cfd74caa37a112b00bdf42cf38946c0d3c52ccade94f53a41e8ebcfb5bdb4d9bb741705d7cd8af113b6b63dea1da81faad6ab045ba428e80b586c72455c25f990563ab47459a5b276f6cc97177471ce3510aa4bdff6beaa5df7472eda36f5a660b58f5a8974ba0a3f464d032d02ece4f434b10ccd1c7a07680895454cead6c07cc395df1c5d37e55c5a8aa095153ec0570271c3a7eece708d0926a2f3cfdbc815ef12323c47a5080dab0c580412b022618221d57860512afcde2172148a5562073f1b79dabf89455cd1ef666582c34cba534b58a8597d21c0024e6b15e1c02f6732016fb3a02 (by decide +kernel))
         (checked 136718 782 0x10b267c81fab9a9ebc6242130c19e49c3516d476c8dc88ece160fafd8db97c4a67b834f9523ad1b535e67a0491031b637dc4d134d6a2da0dd2e28fb70f287ee528d9f06a428d2dbb738df75d734f9c7eae861ad532a2fc7893983675de9d42e9a05fa520d0facbc98d27daeef1249d8184eda882a37b43a163dd4d982992afcbfc2ce2cb8ff39d172813bec2ff82df6ec5b2076a3bed98d6ca16666ffd9482e887e1116107b0a86af2a3761500e91cb8540ee799b1e1ac9e9255dd3323479617be82dd8377e93d0ba21dc60c390020779ed7fa04b2d92f51a980bcd5977da75e80fdf6b2183209b70cfa3c2d7428a607a7fbaf58c72bc1ec3a769df248a0ed8ea6e47276cf4b7efd1f04740f4b45881523df57106c0cf412d0a33b7cde5e3c6c38a084eef763c73f463d643bce53d56013c29a33034dd04cd76378e2c87de6e4d15c7143effe4469a3ffe6fce3738560fec815b0c3f45567213b120664c65b1eacaee1ebfbc630801c7645db48814a092ff6de85f808297b061b483c0f53ae86c2d44d49e8d89b383e90b5da5ecc65a2de3ce160a9025ce38c9887704406a7f0de6c98fb265f6383f7e28ee2789582c104283b974385d19d6c896ff1c7b8c601822cbdd8c81262813b4961b6e09bb7bb66eab7674119 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 137500 781 0x14520c8ede09327cd70ada664405f915af72125df978123c864638c69d2aed737e614eaab090e0348bc87c00fd7bd8a8abd0a054527688aaeac70695c38d267eac13a4bbdff0047c7e5ebd182e0150302a93a1e614c8e481c2a20b334d58c541f435d646ffbae670bd86aa6cc0eb938a3c9f83f3d5af7ca8e6cdc2fe16157315c04a0c5405a3c09cf685868bea4c4b0475c031c2e6d951fe8015d74a8ae7fdb1d48866874aadbbb6e50cdf1676d7e228c4db532a25ebf7a9f6cb8ebe5ad4cdcc2059a0fadeea59b163721a675335f09ddd9591940c639f9c63d594299e3ca0e1eeb6f04eb0f95820054d61df02dd3f4e2049358ef54e5908daed7199aefc65ed305450a3a77897baca82fd8a7d8e8b08317ee3e6c53800d41647884fc4fa2bb116b1e87df9dc6121c534e78d88644b457db16dfcab06c276b2c65f46d68dca5d66ca4622e7db67f55569a93f787b9abb9b8ae2810216ec4b5fc3fa96cff7d8814b70ee25a8bf7c00b85d2f3231bcb5db86230de78742abdcba0517cd5420735f21f648304ec041be095808ca5bbe5287c30d02e7c990a279ddb6c37768cfb1cc52437dcedce262f6946372f603b0af25d636552299431cc251cca80576324aee (by decide +kernel))
         (checked 138281 781 0x269fd8a0c3b4a7082a89de4309840af1e190ed880f30382ad5b2ff0b4c958255a98e42dd9fc21f4b83ee21b4c6e10f6da4201e7dd16a8cf6a4d21e3687f923b41a10805ee5f02d3905251785fa316de28a50dcb12a340d58bf805372cfa3346a5baca73978bf522bbca15831cf6a309cd22bb330c0bb895dd4b5832dbe26dd4d5e6e2fd09fdc2ba55e59606d4a1ce953ce7f44716b17f29689e68e06ee6d57d9c06fb32ab29f9eb2d6916d3606e7dd3bc7b6bc200d7f5f34044616b7c18fc147bcc60581fe2912244dc0c05aa83192c4465132ceff2b6a43c4803010f5005104c046712e86bd12d9e5e7255b3bd16eb416678ce094cce60f156f4a37550b97c51408e60501cb44eb5fc88048dd05df5e21bc070a1cd0c7f1899d7162cff387c4ae8ae878f3c4221513118c80211f7a3d2d41b86675802a0eabff35a5af514caa47306c7169609ca06d1f48d98d4ec00e8b0dbe72421650194c902bf1e7a341f1280029451bfa5133662cad4ae245936f417e1b0c51d81554212e0085343d0e98f7888968d1ef2929315889afaf420b2a9127d4e6f2fa49099eb30241fe1bf7f0578aea268ae4fe64149f812aed2373f7b48120f9346c9d86bf027d6f7ef129fc86acd113df426f2e4be2d33fb88ece72f283707c9a1133 (by decide +kernel)))
        (merge
         (checked 139062 781 0x53730420b70afa6e9fb7cb20dac97e9225c25acf8998ef9268dd9d31c8c968553281af701a281d7eaf565b27276239b462c9e6e0672d7e06f90bbb2001f3c4d1c4cc34e42edd699294332e52117265f69bcbd36658735dde1b29262eb008ae32060eca88c4578f4c648f4c5e051de19f81dcf9e9008dc07150ef4a492aa826579a749170e1035abcfc1fb507539c7e07cce385c9cbdca65b914b831322ae0bb7e95f5188a1a05c9b5f9f04b4aa138c7f030e9a561342b9d79609e748f25b89a431d18d7bef93b858c4536226ae42badf24e44e03d8d7be9bc285507e99c3727d35287add193c1e023d7dd9d5e6404e5748ed17eefc63b77a6f3d763373c85513da379b53af9b593ab6782fdc6e4ac0181128e24777777851779519a39aad6f0c313045f917600d61fdef8357aa71981a519641a8ef6fb8b9c5c830fa20a8921f9d57b55b5ce029103052e9df330a29811f3ec1a71d9b4ebfb91d5c4696199dba6722a6296ac1764267f85e991db09f8a545ec0038f62c3883498c8216b172ca8b9d82947a7c571223cb1daee183a5e0b01792212cc9bca8ddc2914e489c20cd518424b5e9764e2e0d501fc49c5ac7237dbada65d9043bc0ec3d637762a83edc2d07732430e1e0ae9 (by decide +kernel))
         (checked 139843 782 0x13c8c9e9b3e786727bdf50633c87c5daca6520c69dea61ffe533451f71245576b9dbcd3a9802eed9e4f391eafd84b17418499f9fb50cd6d22c8ea51bedf46df41a00bbff0af44304b19593f7a1f37efd90a9f474ead4a22a0f30439298b9e4a270f3e5bc9fe00ae48f5e2bf1f44cebfe6a3ab10059f498a69cb84b8bc75f756e3d43b65546d9802598f90b72d025079f51387b645c8ba8682ff607262a7da2d9e2cc02e40bbe09a7eb58b14a202bdb982aa635e0ca3c3170c4c1c79326e3840e1ca80bcdc76e85b51c0035c5b95babd3556e2c91ae4111cc84b02a8dbd51492675ab1e880da23afecae3dd04621a57bb21db6abd68a989383a7b1b9432425acabd883fc96afcedec808122c9a17fc26aa13422ef4dfcafb1a741a7d445e372cedad1a1d935343617a74cffc4881ad9e4f94f7ed980c857acf6a84c4e5ae4c11fe7c09c6162c3547418a1d48660512c9bbaef6e7808d59de16b7a4fb25ef5def3cf54fdf9f379308e7fa65742cce5b6a4ecdec574b2f19afca816c6f9af0384aae4c41840ba88ac9b201455376b419a8f9f4ca3cd2daed63e8a40821f75e98b82f1017c891726927db77356b73 (by decide +kernel))))
       (merge
        (merge
         (checked 140625 781 0x165162c2de6bc7f70be394ec810c18a51f18d2486a798c40eb5a4c58660481ad0bf4ebd160281e63b6eac83608f3cff7446504e71f3693ebeac279bea8e9441ae36c3432230e99cc7a168bb5e95c4095081763a5d4b3d28bb7efc5a191222fba7505ad908b2e708d4eeefa0bb4304c83b710a34fc6cf738a854fa29358b96a3536c2fbb5f8ec60f7459ccf21e6ea51ebfe11e87274e53746049f0ae79ee0e803f10cd23253ad1b2ff56a34c23e6ee2b2818ed07d8666a0539e7b5daeb5602d210ffeadd30073d9de00f6ca4e2b23f9ce95d29561670580a39df656f1b6627b05141103508258f3f6a91526fb615a71953e2e32fd2cadddf612cc5f4f0dd8d62091f261174b8fabae023c6de52a1205a88642536084fb73f8eeb3611f969714ebdafc0afedf456e9a4121b1dd8febd58214f37c85ce1608f18e45865de0c9021a3dee75624d83cc869655b5f36e23290c51b3b5830dfbbda7db821ab1cf0887a7124df6da4fa280bef72455d141d9b3fa8acba5f5168e23c2dbbd7dc87c88d98bc53c69a71d71afaaac917ad510f5f014cb510e5ddbd3dd8ba213ff5f97d156d472eaa0ea849379db2823df9ea0d1df03485fe686e7b08773ca9bf75c6c01d3fe7cae1a71a4cd959e876dc2a57b85e29891505322798726aef0b43e (by decide +kernel))
         (checked 141406 781 0x12fe1eebd7de2a41743233412099e41f9dcf049a358798bf727dd953801620d4c8cebe34bd137000302120b0cfae89b5e754a3d3bdbf348d63bed1aef0653d4ec4af6436553ba03b5252559405250fd00f2ca4707a4db4e0c02d23fff48e1e3f0d0237c43127a95342f66eabc2d34f2d058633042bc19fcc801d5febd918478e58db8e525414eeaadd30eb823f1e3d13043943964a25971cd14b492b1712f629b5b6d02aeea5cfaa8fd7348ec06085cb98a33becd0a12b236df23ac154df50228d141d8ef89bbbe4d3202dddfe345186a9be50d62b2ddee410785e763b930c0cef28e7170dcefadf8ca677bb2348b4b51115f9a73db406644d64bcf54d3574249ae2811b9760d21b01d7fa04d2a5a86619aa751d1b7ce8ae9edb69a0e6f0aea8c522ab03c2f15822fa9fc136308a31a4abee0c732112212583f83b9fd9bf26cfaf952733e8f110c1d5352144929d9cd20d0f327decd8fca4993db789816915291d27957b1c7e881bbedbe5330ccb2692230b2fced898d09bae7df2337f0d3e7a8c07a5cf51e7f43c855f6475ca777992ba00fdc6b255fad6d5aa646d13cc0aae8796da8591df6986191315e20cc3536e31d140268997ca8744d287641bf16105414b1c78b27dcdcfd (by decide +kernel)))
        (merge
         (checked 142187 781 0x30bc0159d3210de481dede2cb6fed56462060e79f891512e48e86e024d02d2e3a43e449f2a33c6e544111891dddee1a1a8af59e6d98abb741d9aa170462a9081b140c0f7accece7f813b018af6f2bd915dd8c14effc2cc7a16bb4bedc32c89d6e7930d6d704dac43999078ce36a2ac0feba90042a66eab08462c93f6c214c7ed686c06aa67000a46ac52e66b0adfae3348a419de8b9b2b5e57935fa09c92acfdc3bd58e3e16a9b1ad127c8a790a66e0795d6ff7d2a16e6c2a053b0a49157ef4aac857132ac022aab2d72a42f5f3cdc01a5e7d4c3daf3913fadbdbfc6d0079575c8b2f8cc31794c4572e9984735504becfda64e50f1d687bddb0cf2ad35c5a0a62acbf0aa7e0cf98076c7923946b21020cd99b66a138954b494eb7f0039bee9bd6020aa61fa045444571f1e21ee65328dda370c436f96207d4e43c347f8a4b5db3455ec235321621c36d22b326b4d666682fe8694798aab6fbf137e9463d3787a4d773aca3933147deb878ccfbf8ed721be4ab75032645f27c38ce03a9e0eaea9c3747b7742969f4846347e74c37f2e8d1d7ccda95a3900b49064087b2ca1d3921c62f94e050bc8095bb14f2b24e51e3b14d43e079c99047cbc41118afe5a374ee5fcd698d63b66cd59 (by decide +kernel))
         (checked 142968 782 0xdfd807aeef4687575dec49ad35e1f37f3e25587b6f323b3b0f053d9d4327d8fc057483b60db1d120c198a0efebc47943fb25ca84b5f6a3b1638b4e40fedea526b38f091913eb5753e62a361bb1529077a107c35ba8193d210e34922de89d0015db862359bd9f3b63fccfefc6e92810094f181ec1473a8e0acb078fcde85b0217308c7755e108f9eb5908d0d0391100beeb4ee766a7167e71b324318c24261f865ec38838e758ff6a8bbd1710460b9053d836b217908a6472a1b8e39587c988003b132478b0fc45c2e4f0753fd3c8846eaabb5aaccb57fa0c1b303339eb2c0b80037409beb3549399f35dff4f634c65801974b961325c29b9f92c6dc617f852a44ab16961f1ec26135c3b30dbad66a5bcfa2b25c077d6b5dd5bcd4e5899ff8f5aa1b296689530fdc48465a816e6adc25d38a9910f7423e0165e3d9b7c9abb7f3227c2f0938b1c04a6307b2d6399114803de05be753ec010dcd9fdf4805b0a69047072b1c39d64296825fb0fa705100e74289e9d7e69df0f672712a0bf2009530fdc744a6899bf7657fc791b94fc403b4f45b0241a04578a0f34bfbeefdaf8078dacc9621c0afa6ad5bbe9f621cf2eb7fb6a49870e5679f65026ca2238c9f14a8776b0a82cff5f3f97e104a70de (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 143750 781 0x41630fc3485a1288f7b6598d4f535a2d5455e1673d604cb0b17ba60483e45d6f97ee41dd3aa598a33301dbbc53c1e7f0fb17af4b1b05aeb28abb251ed451299a29ecf22d1b53e8c011a79e4e1713e035063e112c670f83a7685a85a6bbe95c13e2df4487e8b194cf544db439f7cf248e22acc6e3e76b657e897af132b1cded76cd54f4abef848a5cf3ca3ab47e98d7e9b1f4262886a5e77303d1a14de6c66a40112f2b4d95548b921622a7b91e35182fdb75cc447c8571129adb8e4c5c3bf909917702748fdc51706978c6b2d435a2edd45cb4748fd746eaf16aa01e864a2145d5cc401810110124fb7fcbfa7d421ec62aceba90807cac06974f0b751223fd58cf6cc7d066292defa5cfb8614e0b518399fa9cf133d942e319da432679079c88f567753d35b0aa21b3417cc62eb7cfadc2db7e883d05b5cd92501b5909c7f62d36d1d34b3b5f1e089b95d17cab7866b200ec9826497c0730d0ae7b6b26f10d1afe7a35e5ec6c8a8201863024853802ab221979286932eb31eece2ce4b19190abf74f83b36f451d48caef30760d7022a861aacc6597ea6ff4abf23a553ec6798cf47bc7d9243ebf94199ff2671916c9078bb7a79162ae9b101427b6c3ad7e (by decide +kernel))
         (checked 144531 781 0x124944ececff2882d48e69a351274b269b534d12cb36b786e67631e29a53f08f20a16a4434683389b394a408e102e62000c55396ce8f80f328d06f12d755fc28ea6e11787a12869f2c68cec7adfd95ada8b5240a1d34bf02df42aceca1b814c7ee0dddf9c1b03a839707fd3203ffb9177c030afad40d9016af8d7b71db53ce1833517692907f686a3468acf7b6b4f56bb186c1cf349e08df371c3cf8085561a8392f85fe3410dc8bf738daf158cd3dbdb5662c6e01c368d3fd8f201a1d71f0648da0e74f02ebd2066dbb4e347c49798f4defc0a2fcc15d0a3b594659aaf4e0e551f0b4be37ad50c2e9daf24b5be8747644278aa1732a2666a0c3f96fe08555569cdbcc2130997d0491308f0998553cd61dc9fa252e2eb982e06b06c441a610fdca82576cde1a19995256c26dfea6393015223a7a67be3ce5ca8fc5470fda40267b5393709496155f4e21e9023f3fed24d675457718711b5f7187b9237f5aff2ad042cf78e9beee678556202de0e8eb8d68b5f542cd6ab9a81b064d84b892d1eb1cf9970dfc7674fba3ac5b70b10b475bc5d11d358f9f5dfbed5510604aabd35f449eab0588e2f99ffe0acd28cbf3aa0f72f03a6c7e4b0492aa5024fb8c5bd0d2260be9f6bf07819 (by decide +kernel)))
        (merge
         (checked 145312 781 0x1968e1ba9bb51b86a6cb5c3585f9d66c8f77461d8c057efc9b5f1621cb455a1f57c4d0386178c0cb7e327c9e80409afa24a47c717b739dbd5074a0897022c83e3c5a0e9151b73e429d2a6699a9c5985eb223a6f51c428694e6683c9b56c21b8d1dd034d0839131b8554e43d06a60dad2177a94686c4155bbdf5823cae464c6ec43c9e233452f72dbd48f6784b6df946650bf41f2757e37121b1d1002ced1598fa5af9254405ed46f675f8e17c473d80d60d08e6e78830d71fd673a93efb3f8f7f35871b05433443d5904e9df0494a723c374a2257b748d63dde93f7b7a8a4f724ca428e791f6b27de80a64eb3b7b6b9dfacf6b641d20545938ddd600fe55e6a5ac180e6dfdb2d65a2c3fdad0abad141c46978af81068fe867278204398b472219d5cf10ffe65071b7fb99caa8989197ea65bc99e6b9fd6fc0dd9da4c3eaa7eeee12065f11c32d1c4622136eac84d7df827555ebe6373d88eb8d5e9c5b4b1cf62a4042bf213c66311d98d2b85ccf7bda1767e00749c1cffe58dece17ab5ec909a8b10b2121c351dc3966b4772b4281e13202bccf9b62134c3df56401f45ace48ba65000ebc3b7e3012a61a019328716517f401888cd312a7fd28084d035a8f57b85759efd7f3e63a4 (by decide +kernel))
         (checked 146093 782 0x3cf02a3e0e5de665cc55d927d83923b88e65fe29b38705c5378d48910105ecea702f11e5be336390a5b92a46a928de54caa42b6957933eecd9359aa53c8f9e07425b056293f3cec298331e5a06dd5006bc6900821e9c882c03d7bf629c9757823b907517a5695139c97c5485213459c15f59648176a87eccbabe77be61c83fb31e810df5cc60978a662813966e1b26b7f054ae9ed9866824a19d6b7a4ae988728ed6192e53f4957db52339f697745c80b0dd4ec27d37ad65d8194f1dde5e49bbf04aabeb3ea159fb41f8eaa3010944ea7f7163cb996d398516a13096b951b59c2d7f1ea10769e346b869c412e06f88cf6b07ecea2cc8e0e740009a2ca557a5638ba7a7c4ae4f9ac65de9668ff151166a3c8899993715aed52b22dcd342afe82ec9fc4bf2ffe972474767a6f566033e86b0095e6883c8775360c78c9b1c6300f14221cfdae4067c85e0f874f04b8ff1b17881efd27e8802326380b48ee38430d9847a3f040883587c3d2dcfd17eed0dbe159bbfa36209e6c57d2acaeb0ca8ee87260fcd852df63136356bb86b24b1198e3e3c77a470851d00bf3d3b109b1b2ad3066562edcf77d2dc83bb4a8679cd9d33459800c3d2876a582dc9d97c7c570ea4f00a734ef (by decide +kernel))))
       (merge
        (merge
         (checked 146875 781 0x5a0adc61ab7432def9dcf05d722f713c9c136bfc0ba752583acdaf42240ee566e3baebe0acc25432485c441197704e17446ef6ef29c7ba3f6b79967df2a6274e71bab89f7d234e734be6bd33433211f8984b64e2192ea6972f2f692a7f1c7eedd75e4311f56f754df659ebf4f0e57f7ed30937ea6c35477f55599fee5e6de52cbc6007553598d870b7b11a9a2729417924916e7bd5577e5c7107622ef31e136c81ac4f2dad565a2657e29a43764c81cf4306c9b80f9fa003a14d7c74d5564edf8df5c0ae254acf36e1d9242972af5db574bc63ca7da8fec715c81053e4c1cf3792b3e650d1efb291774619c2e71d1cecb76dd17be35d2cfa513c851f091e55a3cbb8c4ca7f37821904b38f72388b58107f57c9e464cd903f9acc7d430a55a9523115c8d99d4985e1f8e115f10454f510bc6bd398dab3680d5d14d38c196a376cabb5f3a9974c6d0a98a6a002ad36b41ade7770b262f5c53810491b31e439fc4ff66f9e4d88d9a94e92f9c0244d002d072d4fef2ceb8bd656d3d6f6f1302d930d4fb7beddb880de55451322e92c73a506534950cefa19338548ea41e325e5b1eb80732248efa18373829f95d19feea3ae3bdd2676de4190 (by decide +kernel))
         (checked 147656 781 0x12f993055a4637fd9c162ad992610296c47028e9cb6e62d510ea7b166948434b094399692240dce8b9e312c75437dd0b8feb559995475904d96dec89f2625ba1cc2059c0a49c65fb59a13a51d467c802e2fc35b97aa950b9d572c7b71ece951e47e875ff4121662c0843eacbcfea8803266e040a35169598d262aa7265f8fde35e1d64237e20d2542ac98b58e41c4fafcfa6047267798e32b37413f4d11c26bf52995b28551415c8ed43066933f4ee0a0633e52f2f35cd04c770e7663f90ad98339ba7ed8f9435c179b0a7466d8404f970a8bede9787d28135fabf91c397735effccbf26aa358009457de5004e96474b71c546d7e8d82baf54602be21e32da72ee9779509bacd3e5d07c4f7aae82a0c6850a8f7504f60513aef41e9bf636529aa204de976018bc22a99563630cd4a8336bb0feeea8c67adf74737332fdb437f47e8e747cd676004836f907fc145c4a2e4cea481bdc25be04e55bfd8cced18470b46f3bb545f66975aefb8a5a8ea1f2f0c1506e800c4df4d8b9b79fe0ca8c1af1ff84c20a940027f0aba5662327aa760fd851265119119409e38844ec7520c9b27e2119507ba589713c8c6746c679cd2237067956bf9ad25ed763ce8bed5e70e4e3063b4983c46a79da168e (by decide +kernel)))
        (merge
         (checked 148437 781 0x129c3c33b824fe5900e16b5e9948079c8bb832bd911dc00fb56ea90210f92589cb5d6f2b7e47688dfe1100c26b9c301268ead5f8ebf2b9a7b13ed7014cae58ba7d11d0f1548bd8ebbbd56a65269c2baa300d13c86adc53bf90cf0226635ddb5db0c05f23701864e9827c95eb73b9b7ab8bb812394489307d8eda2f348fd6051e29a5247e406b9efdaf6d0ff06daf6ffe16ed58db20766cc91fe40ac7a4a15be2dbbd4bc2c7a6c811e17eb7335605238a35255a065be13defb9ce0bb48227c8a4893c121a80ca7238270bce1dd6bef3d2076022119309f5a433fc048940ffd86ddb1ce6e5e697283adef6d235f67c669e325d0f6cc03a46f7854e3798a06fcc8fe773b9c839d6e0458055d6e58d6786ab4324c664170620394fe74949ac3c38c463cd073591d98fc2ebac519595901cb6762be85ad33aa0ffe8b7722092ebf2760326225718c1792c9146faa0962c87e311afef465c1e582af2e8a1f0ae6d8a8b90cecad45b4d5e6146c95e9e35a063e0b9725784b93fd92c69fdec8b6426c320fa2dd109113ba0908cf5a9090cce10a2d765b0feaa86fd5fa9397faafe9cfe284407eafadfd48a012ebb9ec9b01e9213d14a1e8de2a2a5e039cddbec3c0f0d231218eac506b0600412b56f9544 (by decide +kernel))
         (checked 149218 782 0x309acc2f8d816833eb6a2b187226d1ca908940973cc497e2f2de05e342afbfef341db00ab3f181d0a8bcddc1b2a3365489826a14287c77f0a85341b40456a67c6891919071f5d3611cc064fc8eef97e93541d8809c34974a98d0c702680ab3df6143a9beef828e8c6b9572c05ae02e79979e34b2debf2d209567e439d48215e874420e033d80f96aa87dd774c8c057a89f9cace07996f067280c9f67522fe2102ee7bca0c2d31469e3ebe3fe81a12250d5c80acdd295580cef98afd89756bf9d24500e170d695bc2eda7e61dfb274b47013f87dfbe1c016c098e38e23e2383f6a99afed5eec8293a2195338d52cae5ee0cd59c325e2d8d335aa221f771a8ea04a3a31eb5a6f716146b2e221f7ebfc1b911e33a41a163a269e25894b3afbb70b9fd81bde50b13ea1fede79f23108ed0d20e56e1c4f0ef6d4ab7e3618c4a032dec8e1c52a13dc6469f37a3dbbc04b866269fde974999064d5fea1d0a1472fc43f209eb572ecbeab09e51e22d10e7cda7cb5fc409fdba47d0b79927980bfc2a87dc4d8d1dfff909eec3a5dc6daa3a3cbfb82210cfc43635d4c2e916998ebd6dee702267bc90b88b51d07bbd3e96d3816e9ba4d0f1145e60458820ad4ff0cc3ca629bbb38e77ca18ff18ce0a8ad87f2519dd7014d470 (by decide +kernel))))))))
   (merge
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 150000 781 0x121f054e8a72d15760febf9da7d7ef90c48bbb12862c2e13394688110f11799e7ad59ee422d7b21b58633d51ba0dcf7e5856cbb2335389bac5ae532ac9de35afff869a1c5bbe561f1a3bf8409aaec3d62e651c7b99626fe4777ba3aa52ae9aa360b2518abafadc79feca0d8775a32a8785ee09cb71adaa6939de49f3b14374219f02116fc50fbb0dcb8e92c6ce4303f3272ef2e466ac3169a169b7302617435297471d5bf98d693362e27ff9775e2d55690c69207f22632566bda6c0c0f413f1d4285f66af6285eca5a8effc8cffb9d7e88c959668998f1e2fec5f722b95e775aa5ee71890f569d4bd1b5e1c08a7f29becd0d47546967b679b865808b5d9ba1d4638e963697898cd28b0b7bab92241d6cd8ba5354c35804b342293a70be7119b26242775d91254abc01581a0bedfc797356737887d197250ce81ceb3e1d9af645846d1f77f030212cbd77ec17d6c2deed654ac90edeccf94941979d47432b754d95c5044a1761462a67038604529ba93a228ba842702edaae94759d59ae25d2788474199dfa37f78f9c0e77091b137ec5532e2734a9f343727243ae5f10ec93069869041d520b4315eef67b6e82c496f6d25bed9c829a2170bce5ad4bb6c28f49bb19f3d6f3d416bfb6a872 (by decide +kernel))
         (checked 150781 781 0x1e945dd3fbb1c596dd95b7f323e3eb7f746df11523eea826538d3e1467f16f8e294b24ca9cdf1318a1547c05071d931001427739a3b9d3b907846f4b0ccb56c5f81d8bf0d79b4ada29fe152d7d7512d7a82e2ab868023e9adb099ec30714ad3476237b2c9c40fdacf871c2d668f02b5fc6dd343ea370b50a3af0f5fd4e70a35c2d0926c26e08e85f1e111d63d2f01e613c46975293f3e88d29ecce1b00a292f116e2626537ae3365559eaf7f0f33649978b303dc5cb4f8e8a6d51df1e907fa5deef024a615020a0bc83ac5af9844a4ce227117e391739019957f33b1612982ef6804fe87e87264db05b06e389162603e9dc7c35915c64230fdc9fb86a4b835a1c94da546713b3e9ae0026700918143457bf3ec157cfeb79ec6b4865a1061278c86215f1c06606cef8bb646bccf0ad90d30d9802de8e0ba76159c7b6ef1919ae492b5ce2094b22538dc0cc228024be0bfcf9df14f910cb0f3a78d46519c15d10f710964f6516efa94b90b60bb4269e633a30c08f08643818d5d5da3487c663db471d2ab9c1bb83f0a0ce7ea0f10dff6fb6e20b77bdb3bd078c058e4cc52ff600520594484162df1963ebe1e2a4292de41f9626 (by decide +kernel)))
        (merge
         (checked 151562 781 0xb603b1dcf374aff74f1a0427f660c1f078d29db81ac968193d49657996843b82422f4854f120d8a06842b3de4479250970c0388b629ebe54cce15e41ad0aa23f95d1279b42f9c8a75a2139d79f6216ff5a8f9412e9ab601ff4be25026f7624a8c12b517fb1719ff5ed46e59a58e1003ce50c9a43addaea664ba2072255801c3ff65a0c563e0bb2a2c8ba8af4a8348f30f924461b3e65f7d52d80d77e09632a41fa1bfcdcfb6d62b1a13679c0c2519e075d7f1b48cdbf19c9ef4d70666768ffa607cda00979dcd1a397d915b39679aed3c2bfcc4431f7fbcf3182a2096e6ab83f16dae524f8d49fe01c71495fb9e971ade7796a023deb7e34f2fe80d379cbb9d5293cb7f6a2608ab4bdfa3563816eacc68e5d80ce019376d96f3a98a4777c641537358fdce4b34291319efbe9f52694771a3fc263e0756c50db0b89b55a607ed4f5f89a2e705054c310149c3036785793a2f7f28b8009777663f233d01f3546f10418e50744b2c35df96543047e870a59960b795b79b84cb7d36794f1014a56f5c30f97e5355eaa57c498817443e5adc3af1bc3038c31e4d82f018e77000f57dee3610b0a3ddc14d301cc8987ba9b2718bb02c2ad8894c2daa7a6fa12322ddc942c10ce48ac4c5e23bd9347f9923686a25d027f4639b (by decide +kernel))
         (checked 152343 782 0x141034f629d0348bed867b6bdf026aeea99d055b8a1ca83a08fa0fe5377438e46beb7128e448fd750df0934bf2e2c8397efbe51f6875563546b8672cd4a939cf0c49437fd7b2a7c93900293bc3806a2e46f4193f679375d09fbc7ad1aa4642df656ff3c325ea577263a232b9e1801ad161a1abf2be4eb280dd0e62b6b3a7f7c3e1efb4416d4ca3b67bcebc4543c85dafc9fe6439ae36abd545c530523c7728e1e3f9a3a48ac26b85eb404ac29ed19e3681fa78209dd14900f82c88eb371fdb1b6738c625c59b5fb455c694f500d897dd0b8bdb2c88fac7531a7c58187b6eac2ed9db4fb870a3aa3cf6d2f9b2a0871299f79f657337a9eb9066ef7569f00fd3bfc1206da7b411f60cca1999101283bc70167e65a7fbcdaed1aa54b4b4060d8d0918c9be621dfa6364f526eeaa6a98a4dd7267619ad6b00f242a5287ecf8b85477a8a3f30bae96ad159ea5e9aba8191e1493b1eec6680ff8ccdc9e0b13bcfda77b42ef046e2d3ae2b57d18fc87912f7ffc155c7d90caa4a793ecb9b4374d368aae89302eba24d25bb6c7307f95501bbece0ca2f1c04f3645c81a441ba50541eafae292fbfa60a81873852d041a16c26d3048beacf4fac6e4e88076fe2db6b5ff7ffc41add2de55df0cd2f6116a019394da0cb219b5b441 (by decide +kernel))))
       (merge
        (merge
         (checked 153125 781 0x10490d7c5fb689ff05b5952264f014128a8dc390850a22f8e2ead43d5b220a21f7a71f1be35c4296d5036f94047f46d00aba6047516690adf7cf97569a3eb557832125127e86fd46dd435961cb2825fef7539cfd7ccf12a5b41798a9e59a933ea93213ffb7cc9ecfd00a22fbce9dd51c32472491f661d20af00dad1a2673b6dba70bde628cf99c57d08a2d636d7a81d25c6376730cf75e040860819882f0c7cca680b1a25113aef00120dbf3d50858cf628f53413250878690e5f69b2f9d5eca18e85d3308b32427f648362a19e4f6c83d0cf56821fee9d95b3288de11927c72570b9210f80472108e26b9bddac5acd585bb6eb27950ee2644934fec35c2b09f92ca60e80ca56ba4ef6423aa6e4dcb9b67aa2b2540d64cc7657c526b6901df852cd416da818688293a3cd2a29b7e7d65036b40b2df735339a1eb066bc81a8cbbbd7bc4c445793a9235863fc91304c7b7acc222501ed3f0207c7e047673ebaabd90502a75bcd30bb95138c1e6d0f9b5ee7e6ba6ae71defde2882fedcf10ce85f4644b6697f05be3282972a75f6a8945e840ce2403af4e904d3fd2be871bc36d9785926817d4b26aa4171ef7570be2db7049 (by decide +kernel))
         (checked 153906 781 0xf181b7eafd659690feed1dd92ebd428fb6c68387ae7cc2b43c55245dcf18f1817305cdbbcf3a463d75cb8a2313b1b6734795a025c254efb99768735b5706e7647cef67cdf804f9afa959eaaf7dc588c167d5c741c1d76ba347a3aa8bb9eb1ab8aa3c47139093e7ac4d09e864e8cfcc16bf3949392592d7e6c08413f32750e948ad24c86ddcf98c5da742b9f5a15e5d640e2befd3ca2f4e06a992038de93e907ea68f73d9ba63f18d4ffa4c8d3b9dff32792d6ce78246fb9139946475d511dc1263f4d29fbe7a97c1e4155d27aae0b1d844edb51cfcbf6ad2e99d2f2e4de6926457466561a1b184881cb56fdb16516c4f113f4664dc2d36a42a1f9d53ead89e55ef097293b3726efe1a0a0c148259fe70e9af92a1a4651ab0cfa22dee0196f6817f7a4d09a0e85e120d901639265d8cf68016ee1bc8ecb37927de793ba3ba0d323a0b141187a634b4b0dbeb128a5bf8d8c7ac85e4a974922279314e5870872b25cb7fa7045aaa58e990235608f4d4b0f23b9ab1b554fb5628633038429f50b490c2111242f9320b22d05bf7f9703bdc4f8c189c6c1bc7d98dc6a9aec7d8086a10e5bf03ec12c311a09bc3ed13061aec21d56541f8634cd6d7ec72b806d882c25cc2e6c8776193 (by decide +kernel)))
        (merge
         (checked 154687 781 0xe79a1bbfd23ba5d9edfc7f989dae54ec144a6b8825e773943a98d5491b774dbe8ca766444996b98b835254073e73813a69e24bb2106b52a78d19b858262868445aa0effcd09c75cb7ac2dadd012092c478048e99331c834d3a34a747f867a099cd0405092233140421ba61cc07f0d8d4dea8491dc3f093a1f95487bfa6c884dc711c2e28607e7c096ba4a874efda4810c0f00faa7056ac4002522c155b9a02aa3d024176b93a2808f6414f7fa984f08fbf9afd53432b6b742e4879a6c0f6e001d8a97007965b88306a188dde59f66c31fa2bdc6a40fb3577e335daa51df395b952c421a841f872fcdda5b872c4e4c212e684929c36a2c143496d5fcdd4cc2e8b56d18d7799b700f5622aafd1faa89bf2e0772ef2749713c4d8e260ba6f573b8bf17420e034550f9ad0082043f636150d3dbceb2ce8bbc6403b98a7456bdc014c940b935460ff33c883b49c5c7bf5f2d2bbd7963e91f6e4cf6ac1d584b0a35cc8a1bc76b66b63d04e39850fb126ffa893ad2f5c8b6c5a57eae52aad2dc15c63e5d544c19d4fdb62d394dacb14c987e2444fbe049a06e0c61c63250efa10c840986ec4b2c118c94c454a19bb3e36dd6758dd19b86c90e54b89e14817aad7b8a39e932c3428fb215b87da230df077e9288c19e73c54afaa30774d8ce67702 (by decide +kernel))
         (checked 155468 782 0xa8381856a125fefad15326370ea1258dc48ee1678fdfe5bd432eb8fe3e83f647bb2ac1f2f06e8dfdfd059fdedea7263bfe1c5c0b30e69edb01b547b071f23bb77d7dad6155a4babd7167ce895818acff22f7ff022c855b5cddd98ad7d77e328e09952136251d8194f48b753877de50fbf0e72a7949c15043f59376a96b0a2081c0e59595d5a29f5050bcb2bc8ec83e5c6cd73f2246dba4a7af7f18667e4e561ccc06c4b8eecc2140e697069246df8782d8b80bd8333caf557d51a412fd1f07c19a8851cff3fc1eaa31ff1cb4e81b93489e231fa47c9d7581a218876c885e137cd0e32f740ce285d6d3cffbf81536b68ecddd2939e0d5f67d5cb348ef16e74006ff1dff1aa8672dd4832381e71af9c349fbedca386b983ca8748c4843615f651ad4de09e4407fdc5d41efdacd5bb406ded82df919c43184e1a447a2f238d863913f783d252dbcae2e7b50040b251149b0341d87b235af0b71f7e10440e12b8b805fff4aedbfe8ba01e20fd021869d4db29b585f8813cc907233bc030d61c946df11acbe50ad9b97ee71f5d87550f9c3889c3f4f1d9a2b98b60e416d774c846a236949050286559c1963415e51254ec3f3839be953a52e9bb44305579b63cc688721c69ce107b2c6b6fc14e37d2fe28c42d2abd63e2ed20cbd414c791ac40 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 156250 781 0x32d2fcd642f59d163205b87cc02f7f6ebdaace6312c01e525cb45b555e25961928e1ecc95394f4646cd07406ea70dd54777f011b1887b41f95b838c53a5b2e91bc86c83c7b39df2743ff0b0d7368b20f663f716a181ff5521d9b0bb2a9fe763dfe792305383a6a9b0b62a27823a8406222f22e3fde88be5135509af51fd5ff83cc6efcf01a9b82db49e86c55c6fc74da350b8877b9c66ea52da419801775a26a31d5940bc1ea640a92f0b5366be5fb5ab844dc03883d7a8123bfc8abb9acda9b19fec295ce24fe1f0a0c129af63170447f8fd5098a62c0a5f0111d75c5452697c3a353c357f978249e67163c3795417809d09e8b6b66ad7ba92ccf3b7afdaf542e99d99788e965e2c5a3ba40ead74c325b73cdce111d1110f4493ba4a12288a3761a0178713bb223cd4a0e5dc3798a3e34fc847e219703031676e189f6a6e08b484e36af8c01de8482664b5e6a3dfbfc6892a67893a1c778f0751af6de0790ce8043d77299c42c76f783f0ae9a4bc634a1be277d8c0774eb904d3bddd4a57cec5535c34c89f018bd81f6a6ae6c0b9ed0783e195900f5fb912f54debf25885880620804444136b830fea6e49181c8aa05d8d800d6fc78bb17c088c7603c4b724edef0911444e8 (by decide +kernel))
         (checked 157031 781 0x563a623a365a8907b5c7686ce686b006c1027ca720ade7f515533cb3937257163e1bcf749b9450618ac7c68e3784e9fd573f8143e85820eec9f5953d1c7d8a62e7cd11f053196b75ba239f34351fa8a8ab9a5e6a7583df07a0ee4315d8fcda254a1b23dd22cfa1635b73a7caa04d2b2ee3aedc92b195a84cc3100362fedad31d89eb368918ee4909c19c62073ac60b854e3867988326fef90840cc77ff25826567782cb55685792e94ee0b42933a7c48404cccc1045921005b29cf5aaf825dcc246712ecdb4376634bb3df19da6cdb99895940cfc4ff2d132f851d85594d3421b656592fc2df6496c25b38c3d9236a3f0b82d625aae6563c9b50caacdd2a4e31b17caf6c1c4b0620336079ab48ef6d01b9e8bb9dfb6225936f462beb04663b6111c87e752405b19a38eec0ac14f4ae9e56dbe2f02fbcbe0e2801d12a1152adcfc305976d0f9e5a44c02932c0fca50f7448623406b0ae7085a5d5fe089d434bdc65201736a2f67cb9861c011306a16273916fd5f1d63de47498a389ed87bd2bb8eb7896cfcd6055a9fd7121dd00ba944666778a04ae0f32ae1064f932d0b66945a42c50e5d90d0854747da168141a47457aba98cce0a9e85791b76501f5a7942481663b5121f535d717429075eaaf92b5d55b84b698d515 (by decide +kernel)))
        (merge
         (checked 157812 781 0x8532b7a8bd04f3386f384f5c05c5cc203c6ad3160ffcbeedbf11396d9f54f7636c901c12c014fab1e62a5db2b10126d48060068720e6aa26a4e874fdad22d9e1f76f85bcf1f32b8e66dc60ee5278abc299bf0bbe663b69a99bef4bc80548c6f4dc87fe22abd97f456cfb73370c20260f91cdb3c11cee35ab8a15d715006d1faf6ea9c6fa0fb721e826d9b5264d2d59a43d2a3fbc72dbab8599ecd84c3b8a92ad483d773d59ad5df558aa143f58158c541910e72ecf198d494073eb99cbb444193d09291396996616514e57d040288caf03da3934cc490d440bc5a5f7ddad8ddb2c3ac1f6f24663a0628043c1050365413a8bd364d4a4a75a45c6b9d94ecc0e4c5e07c4698b1d4074b00562be9b7871cb569962c6303945bbdf9c1ac9d32f355c1115fbecc47b4d6016320012e5268580607759a8002515a33a6a60b3a40f157d00e3a49920750d3ee07436774b3f32b1ced0d21d0ec8b7f13c933c8e476a69d696df663812912a2812f452bfc7270497e277153a868632afde15f3036f99cf88ec0aaf5ffa90642beeec86778f424ad987c4461bf8fb74c5c1acccda4bcfed69337cd362c89e3d6234717260e08a3daa9248fa680746f385638957a7c0cd8cba268c3d85356b2a4c92f5f6ed0838c52a1 (by decide +kernel))
         (checked 158593 782 0x470ee7d5b1646697271cc826baaccd767f4c61bd3e9053ab5e61df10506f05b263d198d20f9e26b7b860f41ff7dc5022fa5217e8a69019f4b933e65c1a6d30aa655160004759d6557d8c39b9f66502ce4d1f3dd98e7f8b0f9004ccfb4cd3103ba76dc371734bcecdd150527092ac42974b3a4b947a887f2096bbba7075bc050a7eeb8593e5518caa97b3c3fa9a41fb8724830bbb11936a10bfea4d8c805f0a4f3eff1d1ee8aa890f3afac8b9ff0a7a1a900b320a08cc064643bfcb977ec5431b7a1abdbd8a97c0c567cf2fffa552d5842d7a3f3011dd76815a32294cc8cc158e32af22589f7a019fe60bc97c034e5e893d72f0570ba5c5c3b2359d23293f67c344033ad64ecbf7a60f99ae3f8e891e63412ee96cb628efb05f91dbd3bc6afc29ce19974714609201bf4be4a6177baa8b5f23909f8b60b0e269e5c79d4a817958a83fd97f59a917a2f94a3ede1000a1a416be003fba196b19a11484ade327fa268d63dfb82903c452cd7d2177cd8884a12888754419f46c187801406c89941842021f5486fda12fb923943c3b4a8650e3c8eddd688331d22ac25f56bed5778e9f0bccdd06f483edf3cf681cd919550ccd1ac1eb721e23f28f8e44899426be661fa (by decide +kernel))))
       (merge
        (merge
         (checked 159375 781 0x335786ff47b85419e7f82f0323a664a1d0065080c928ac22440fd51024150d158a598a395c1e6e50f8d3ae3a5dd6f2c5daf3bcff436c0d2ac1ae7c62b316fe7d12fc4a22c3dee06e34d64ea4724bb9ddbce20e099718451cd77ee4aea2ab5707abcc8f892dae2681c5476f723d5e1aec91b68b4b99f2223de8c5516e0fd05bd5cd6b95c4088a08b0c379dde65fbba3eedf224ccf82757fa4e330bbc49659879c3c70d651e2cbbb10e86ba16223f67c11abfde4011b75decd524594c97ed7ba3075035b51cfc7b9091491e0d366ea4ece3b82e69a3c2aad6d6d601f11ed2d87210f271559ca30bbc0569bcf93a7b0a3f6e881cbe48aff9055d27f52f8617800256837aea67ecdaa373d439df042c28cd2e4d5274a7046c745d9bf00421d2271efecd11195d6883278eb32015fb7ec791a42658e89fcf0627d6309de9a4216213cbf61b1f8c169b7c95e1127ac6fd4f635159c50c90e992e2d22466ff3cc256ed69004dde4c1dfc971b70d8e2cb98d08719ed081d37b20280afe9d3a0bb729652fec9da53d128a412028f3dc2230cf64b12c5d8751ecd0a21834c01800a49929935a2de7478824cc443aa402bc4761838b9b5e5cf545d4fc33be560a87da8d894b6c99367e3e30bf6f8555d4729f12bd86010e50daee6c6b7120adfed954e96c7a129ae71546165e8adb09c8ec0fa1021c82 (by decide +kernel))
         (checked 160156 781 0xf80e04f06386c735a56c00e1538e8cb7799bc7d8b0c755b966b62de466a107c6b58f2363d43cb0fa71b763ddeb81756bd75c05ba31c87e9572f0dff85a0bb1d5caa30ff80951f20431c920b22282e19ff080337a87e4de450307c5823750ae6d9de023c166a7420cb06bff9c47a3d99a6ca3fc0590e5b77469845777add9f0a5856e0363838efede6ecc21eca4f11fbaac223cfb59181aece3f1ca4fcff42c8e7511a7167fd6c4d0f68807536a2ee220e9ce05927f508101677f49204af84c3f41618540da27d45b0d2fd14b1a9d682c75084bc71e39d0fdf5db95105246351387333c3044f72643cd59980d0a8512190b3c278d2bb7e6c1a7f302f4912ee0541860e60ddc601cb2fbd86ccd9d71045f827a1bdfb31fbee03a3b0b945a5e6234cc12e9f2efbd26c68896f764ec4c31398132cf1b9c75e985ece716f7caa83fac5fb613a7004d7f4ccd030d4ee1eeb1f10d2e8d388bf57eb299ff459581e9d35e305a7d84b2d4484d4ae9dfc256e0ce99f7ec263d2686131fcb9cd8b122d9541de0075ada5c297fd3ca011c1fecb92f61451be6612ea2dc786d0f804260dda15ff90fea1a2f02e1a479e503d6aeb102786d1c05b2a49f4c43498047113012ec15f4ba (by decide +kernel)))
        (merge
         (checked 160937 781 0x13f714abd63cb5885118b5a2532d15cb4d949a7e20ba3e50f76d4e2e2aae57d28b681b5c829b7a8ce6f1d0e81f182762ef90b5b2575d3fd24ae29e125ca0ec007a7eea1143f5be96113fb1a2a9abc483eef415fd354df84248e4242ab6a99282e313480e2532b483d9e6584f4fdb37cfee2ff09ba47bbe215c1dfbcffb88c1f68e0c9aad09743fc26700d87a67fad6680c456ad31b2dc299cd8a5c05144b8b3d1a919bf7c475d4e65c29387215d84aede446374a1f5789c0b67bd3279088b31195056477fa7b3cfa1baadf8f64b619c513ba12abf4a213a9eece2c3dfa848a7f79e286c817233f2867b61c98ca02c2ffc50af816ab1e7f8f3a4fcc96df20d7990bb7afb68e194e60d32c56eb36457b871928c25039b58c0ebc14d5a77b56da8868fe4ef289ecafaa79b2a6be07bcae854cf0e78c87bf1b0f592bb43dcc45fd633a7f45563289210fb7b40c49e6e9b2baa834156bc8ab60760b4914f1183540f3f08cbc8432898e5998ccfbdeb3bcdb9e0ebe612098c9fb49ab5dcf6303594954249705e8d38b0db9110f1ee7a039f2e9f50b7e8f68491c7377fa25147f8f18fbc147560efab48fbd3a84bd18b22a1375192ac78e48699f3f93a08bb3aeebe94d8bad90274ef9571a394abe8e4153908c (by decide +kernel))
         (checked 161718 782 0x369059bbe117ce21c8fc7120effc14ad2d302f1a4fa1d198f809667a4593e3cc020c882c3526517d8cff753ab45351c0ddb9186725a8068f58716a51ef289222235219fcae5b3ac833df4e8fabd2cb3fbb7bfb8b5da9e6d645991b1a31fd1483e1f3b052b41c3225addd57cb9369db08e2ad076577b484748a7bac206c0343480988a16020a3e6f7f7f41623f04be6445b26bdb4c0bebbf22286160c433727adc4d675afb6fa5d0f9e09c8efba6a8f72a8998a4ee5337ec92fc989127388837aa2b9367b83a33afc38f96c292b58ad708c17178d01825180abbaaabb77dabd8045f662cdc8a5f30721e9248e42e67591fa2eb37c00b9587c044a943be1493bfd78d3cd6034b29408535d2150eb558cb77dfaa618760499e9a48c789c7a3ef84c3bcb60e79a2230198d010c0867affb49799e3405b99fef0d6409af5682586e0f3e7ef45aecd04e78bf159e5579d8b2388b4796e7b9ed43c6aaace0d4eac4cf9ddc0cc2c487ff967d16f95c7e5d6b0b08ed6884067f5cd7a4f1892f3228def304d1af819e8fc862bf559e6fb382501110c158ffec18dd1a0306c9d1a871c5ab732680c8afcaea7cbb07bc9a92015bdadaa489daabd8c278d56bd1cd49b68c6667605272e3522 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 162500 781 0xe837d071b6edda9118a6d71ac3ec4fcc859cf640a1b803fd93276fc83948daab577d190f54d66cf45e4fca3bd27af336d84f36d96e998b06c674d7f80fae7dff6a281bcfb3a877cd3a77f8a881bd52635d89601da250c3fdab9564ed3b929710e9a06393217533b857e4f7438b7dae4c7cbcb5edc82f44094b8f728617472c9211daab34a3b10674a3de0915bb17bfdcdef7714771c6f06d4fe54613f2f2ffa61159555a99e0097f03d5213593841f33b04824321e84e5f604d9ea9781740689d6f3022bde89f2b946167033378c3f9d36125d41a98e1d19a80ea896b1df7d4f316830371445fd11e696149619a490002593a4e210a668245713fe1d5f286e63e7e03740641408007172e770787bbbf1263e1ab00dc1d31e46e7b9448e8d7cad01ea924b31569ad278b9935c2aece9ba2c67ff0617304d5565ec0f04633b2c210983a50717a30143e8a4350c3bc2880d5c7f6c7519adee780028b75ff1506c73fc65f30098bc2cdfeb65c3a6395b6b609d6eb84e13d6a74b7d6c382a044055cb040fe09b95cc773eeb7fe9abda4a39d09a465ed52c872ccb5d9a2f6eece6ef33d13283377bb55abe17b92bf03d2f80bc9cbb1aed54bd71855ccda0b5ffcd8e1e410d6f41143db24 (by decide +kernel))
         (checked 163281 781 0x418b0df3df06f31e47a65d3214f0f063cdbfc79555447eff71a702846d4d448e417aa658c9205feb77aec07059d42b56c25091cd8910d407f6a9d81b18de994e9bd3e70e2c3870af841ecfed6dd30f42dbf9f8aeb13cbf7dba38aca876eeafa060d790011c0e0ffbcb96d39b84fb6121d2914c09182c908a12281e92038855c21b737e4a47882c8389a27aead1f9ebe0da20a5a36b37523d94e09fc88cc45d01c4370b2e494444954c798ac02d761a4da54899a4e27db427e8cdf38e847cd0f50ae650a58ab9368f1202b950fdceb3929cf5b044aeec924c308153fc2f5421bf5ca0f50440514374b438130e88e503bc7d99664b4dd27259605be24a163044e910e9c284ffaf40846e3072aaebc1ab3ae481fcefaa6fd6c579c0ad2c1cea47a0ac2525dcbddf67a41ba060e781ef85e9a59b6b20b94e8a5ee00cdcc4ade5212753d6fa9f55063ebeec0517288fd55755e24d312b0c52b959517cd752dfe5217cd89e941070220c9b462e2aef54576b334a26db3576a2a98bd106a27bf3b4239e078ad806c90ea64df23caac0b3b8cecfdd1bbe466ada85a63f6907f3221e8b6bc44a3271fdda4f1ae4bde (by decide +kernel)))
        (merge
         (checked 164062 781 0x4c87f8c700fec3aca5ebea33ab0f256af7e4c4ac5c8bda6d6f7d4e98df06343a344de9aa755ea24a9fb15c083002d510ec420e6d9fa9ae189695e003b0da5410f1576eba2ca784bd3ae60818195364fe1830edf8142c3aa0488bca21b88eeb494af3b90b79677c1d402975ccb3b2b2423f34335e3a95fb6c5d8153258484603b5031aef658f7c298b4bcd34b6a8ad210326a482209b6d53ffccbba6638540b65250f3e85ac4a2081ed903581aa482ec561f017bf67e23c4a128bad9b92b0642aeda343e184786bd7dd06d7490e406e2df2ae6f93c134c5fa98abfeecc0ef52b64784ec6c201013c37960b4aa38879ac75687088b786355a81113840fec724e296f64b0dbb91849f4ec71c3af7916605fe59f0c0cff9b502190259741b82415378b36e0c1b3c755f7b4c4a51832cc8f8177a72e8a85d0253de9fbd230c3c8f0529bb4c5b65c18a4ddaa3cfb0aa949da99440f32d2db2fa25bec5ff5107cbc3a545a571a72db5da4c006141d5674aecd0f592f373801a59f5284a6ccd5c817d18530c4c6ca0ee4655e8f577d5bad91d84e46c84f0ce564d8cecbb1890ff5cca9e70721e9a61d33f1290f9fa53119f67c9928febc09bed94b9568618a7be52f8c8f78546419116a488827fa61bc13ce93e7f48226a9e985e8fce42d429024f15ec (by decide +kernel))
         (checked 164843 782 0xdd6952a62931ddff64113b2f709a206639f7fdd5b6cfe620d4977ddfe5956fbb5b41d699408f4a013de38b7efe7d8cd6a68076f7516c37b818e006d360f5add225a2fb6f880040b62956f59a2d3a3d4ae135adedd71189a637bdbf41a9fb2c3cb5e87b714ef1f5c8cb6392263deeac0924ccad0f2587e7b934903751136a6e63b8c906c08443159435bfff5000e116e1ba5ddeeb7165f6191cf2551afbd22a947815841d9852130f48e80660a35d6b0a5e51aaf84dbc8c2b64b48b892472de4736c3676350ce89ebbddca20e0de862dd3d806fb1fb0ec3e0a081323698f985409c2fce6f15fa943bb1f359457e4ccea9a064c592e0b6293d436c8312787ca8b59eed44dca0d08000175fa28413abfeac9eadc877359ab57f5f16b5c00714b1f0253e587b9e8bd58d52c5154cac112ae407c6023e91e483cc8d8f902da38b298f4bc4cc0f4b079129d1bd4c36f1e7911e27241a4048a2ce2ed499e5992c0e3bfcb09d3a519b21071197ad7e20775cb200c83229253e90e0f25653d8412d8c3569de788d70b7dfdfee3899cf93a91a9b6d8f149e6090248914cf5f6af59f77f8e312389cfcbbbf943492a75435f1721d464d8992edef1b5cebd1ea4ade8c90640626a382e321982c44f74c1709edd66d55c2 (by decide +kernel))))
       (merge
        (merge
         (checked 165625 781 0x2432080c3bd3bdb04c1e03b8b868dad06601fab2fc02f814e2314f7e5b56cc6b5f5cc13a3e7736fab9a27c353e2f0fd4000698d59acc27e59567feedb5c40469b292e66f4f4396be7d47e76ab9a418874f0444533c4120562c9a693645a5d7a704a3167f87e3e295d86319dc8890855de5720e698411d1b7e089981d37a8a8a7bda1a34298d11d3058b6aeb29895cd47a6f29daa2213d0d57d19dfdc9413e25b7bfdbe7a828a9eb70c9f19f6e5000e2f83f4aa89e102f75357e071245b0a2a0f1303215c62e274e537c96a1277c00b4e67f499b0615f35b903eebdcd1f73244558ae8f4dac0a59b795e54a3bab683ff47ee05d869be47494592b55c776e6aadc1e3a4ccb1590be176e7175395c5331bd8c67d188d2b1b488b794793934499d6ef59a652bce3b9001efa759a9133d3511a94714027a6068a25a805e71b4ecbc70f7c0a615ddccca5e41ae16bd86a748f3d0ef57f50cb396b492139c2eba077c25780b5ab72ab6169b6132d18bc36de17706cf11cb3c407ad89c1aa3ee7246b6fb19eee95a45aedab30d2053eac650cc62444b3f396eeaf70bece790c9528446c452717c31c8b01145df6d7b7a5a601f119273d4cbe34734f287c4fd8342d60ece2f8563f2f7c35629d5ddc4d8cfd592a1865e9f8313aa32faf051cf470 (by decide +kernel))
         (checked 166406 781 0x7ae4576704876a0b7be87980898c1f0af6cc097024ed384070f895deb88f78f92232346375de2b2a18030d07f20adcaca4176bfc428867e5462160011a4c57d45e5e5eef55689ff63c8f96a1a622f6dc83be07c0000b6c469bd6fb7bee4592e1b038fdeaa632b24fbf05c90b956570a207f534ab206b94022cff36828fef1e33a52cb63f96f1b3619a981e8e51c7674723c375ac99e2e195321a7cf045ca9021ce8466059026fd8d42bb1775c7f21eadf9f5e7f8aafb963aac35c8686077831e3325d69e44feaa50e4f3fbb578f613a1fa2ec0b6bf3ff28f59603daf7c080b9d4ea296b2f409d150ec59143c81e97f3689d292a967750d39d5a14d86f381cac180354fed9ac0308289c3fc87876ba194efd9b738dd30b0ffbc643bb779c9c4fc276efcdd9000f88821e8dac51cfff6414a8dcadb50282adaf895f1b0235fcb78a945c6849699ab580c1caacd8a07a421041157c42b91d27bad1260549a495661714838879ebf426bcaf816de46175fb28025b20ac920be4ed2a139016f21e42b344bc7c89b2c1bbd37ff46cf41ddae8154c202ef5b1ccd26c59ca766a8ba34af5c888c590195d0ef52381d7a20e59c68fa68efd506daf18beac46d94f3bf860d56aa5a91dd129898ee28667cbb4e760 (by decide +kernel)))
        (merge
         (checked 167187 781 0x3be15466fa6471f09dd08204d9ae2ef324371f4d5fbe65f5e4e8655358f26020fa10926f810b011a509f0c904b1841474710cad566433860f4977402e530c002f53b2f2a9a0c62ab696c31584bc25ea4dcf29001bbf56d323aea8142376f24c8f96694f908c4ac8c849b6f5365b214a5e7534cc2188a2e20d356a6e16f7614b50ba7ff24705a266fe37664a24acc7e20b04aa27e771aa24145ad4b1094f3f59714c290a27c4f73757c232b5b38a0b8b1ba02dc6a5b1adae0963d6ba1a935a797e5b5741584b24d4f0d42193e768c23278308b8d777b843f5bc8a2d2aded44a198fd7ed94b1a668bd5fe3247407f6fc58b17d355e5804a221e033ea2bd0fa6841bf85ee18dee095d38ff928529d4d9a2c01c05df9e0454d03f58f454f19bb63253f095e305af7ceba6a59ccbdc71b368ec8aeba880b857963224985e65421556f7ef8bec6fd7ecb87802ec7cba90ce555a3cd78c4599123e44d2bbe5d478bc6ca1f9f2c92d787d681e5bf46088782b4b06b862f0a13558887332ce754bbaa07111029e8337aa1283a4c3326b5f87561a6f6cc54dd11f42ed03a373b26b34ee9e331da168f58d09924cca7b36a2b8810559c38181f38e7a0fbe9a5c73cb836337fb349247f4bf175c52162181683fa40168ec5ef27e4 (by decide +kernel))
         (checked 167968 782 0x1e3e71648763ca0fb8b356a9bd7b1c5b3c00ad9bafad755d79e64eb4443e8f9167a30204fcd66318428f7de8ad7efef31835397fd70953fffbd410e39a4a80f29abbd6097523e712256671ecb2e5b470c858b4534417419ca6fc0e918586f5224acc640a9cd687ad290fc7c55afc03c6bbe84c0ac05287a14eafdcc035faabd1079adb48e81d2e4d56030cf3bb967e2aa3ed1bed99081be0bad8fdd092b1a964ea965f000f290f2f33cfe625fa019c3e089b89b4de81a460cb480a75c09a0a3495113b42a09a9a87e3102313bcda7cb062c401b8b14c243faccfd7cd0acb98f281716dc8cbc198b5e41f1301f4ce783d057d38366e3b34c323392e55a906702c8245de965f35849a224d8e71e893847d6be5df710973a836995863d64a1c38ffad1fa74b022d4380b816471f307ec13d668cff5f2357aa15a495dfed249ba8a046a104ef383810000c7f20387ca19ae591af64f13a5a33919c9c1babd818ade84a2c58d8c9fc28d203a6945c2635741ae02ce9d168a0696803d1d1d0ad28af9dce0d3cd4b0ccdb95a0fd1f92d96bff7917b215bed831a0d937c5b5eed1887c8ac156337b9968324827fb68ba8f7e0e2a18c97bd46cc795030697870ef2be (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 168750 781 0x47682f86c1f21c0c861a4d04d23b4c29a30f3d3b2a7f9476a4f7ac6e55118fd54d6fb6b02ffcfc88bce50c981fe9826df8b39a0d75b633871ea2270acc7c5e60f69d58ecc7865a64cf0541aca7b4fe1c537b4891f44a1c35ac099ba3b7ab22cf5b66ecce04113c78e2aec83027cba9bb33561cd2c8b07ca3c11ac71db8a415da65e9268a9e601519c4f36d12e31130ef1f36c65bc5dcfe1da7dc25d41735c643984a1f7f3b2c8931cd10e167a5f3b3d149f8d2372167ab8045573a38a6946602f8e03bd082a1eb455da348029b28d28106a49e5c96537590f52704e10a77a7ed6b8eb61d1e05734b49ed7c7051084969e99d077ce3fdef72a1cfc885a4e5797561c8513f4c10d235dcbf4225538ead0b13acab0a3dfddb95e5642ae59bfc25e05b2f58d0373602c00f97eff3f1e1767b1714138f3aceb8a933f2da763714dea8122d14652f11c75f77cd88511c1e6ede1ca7fa88759ce9d5a894c87e95ccb06bc3afaae419f6b97fb23788ff9d06344a94601bf305e3ed3df9b076c1373f028bdc52a7162cbf0a9cf1ebfbeb555f1805157da46d32d2766b902684bb73ce40a3f709a656d895159d480fbf2f29d8ee66037b3bc01b43292c661e596ed7fdab773f07e1851630eaee1ccb02ac90f4b10f9264b627e3826cf792a77bcda (by decide +kernel))
         (checked 169531 781 0x14ad436f25b1d1f1106b1e9fc1c379c2a531644be93a3828c6cddd19cda4748101ee07f96c80f2b816e00506abfc72ad2cb95a77b12767071bb6be70e3b11ce993cec9fed270d0080728fb51ec968572969f3c6fbfc956fd2773c41924d00ed7a391e4b33994c2eb0e120315ba9828e0a7a1e46fcaaf8e782ac03f3afeb7f00d5c60572ab80e196cd4c2ea729cc99919463b87715979be8e85aa489233e2b2294a6fafd4049cbe13d0e532cb291055877d85edb364ab1010aecf5c69c29e636ee5d616ac9c9e970dbcb933e498e8ea5947b2f19240d5a401a51f11b252717bf275d2ec233294bc528be1f84777dc97fe65766eee4ae5b8ab5d3f854d1722c3dd4360d60e52c74888018e4b2582b88107c4c03b7f11c671aac953ae537d3e65135e6c05a200ae5bb09ec0d9538422821036765e9d76c46a44b8c1dd5fb2db1b7ef6225784bfa6e8f86ea77af8fda7e3a3eff75e142278f1adbeca47ddae0c97d334f7ddf477015c0cf62fd56f5ed217a42dae0920bdfc48d3c74afe10d485ef9900df8d3b96ad761b13379b85290bd7e081405827de9f2a811fb7f6c6620547cd2e9e26ff5353c5bb7104aa682e872110f7b121a2321c3bdf3a09974fdf7a8d98526d3f6b1a3a3a9baa125fa86c7c34 (by decide +kernel)))
        (merge
         (checked 170312 781 0xe6793e7d8b851b4d6c79ead6e87cc36ed0e62c50c1fb84f79c6db08849935065fb85ecb6f359c75ea3e5714a1c51ab2375208c6d07dafbafbf03aa4c0d3d7eb7e631f02a2e1340bfdcd507a4400e434484549e2e5a2615d98df13cb7ba50f6e334f4dee5b22ed7c07369e60e99f584b3a05b32d4ef0dfab901aa671440e78638eb9f3f6d68e52acc28849e9c5061a5444810dc9aa721843f2891f5e8798b02f92cd7a3da961e4be3bac1bcb71e98f8f5c41fd465b36661220ad35c2a18fc226709155307b23fc38d1bccbbc984cab6ac280048a211f89ff7b87747041390eb71e69e58a4b386c682feed16426be9561ddccdf5fe414425f5a815161f53f0bc20e3720c72355686713aa828333266d4e3e3cab5c5c6045d23e9abeaa097a6911db352a344754caa836d264868d1bd868862358b5530278101d49c0ff30fc1ac37160a6e8890613586c06b61b379718be18b885b33222842965d1292dc655e8838e545fbfdba4fc55d60f3d661a8244adcf092f5d558fca2d107f3ae3af095879219417423b4df680d2fe05d04c118d014763d7e33797b9d47a08dbabc0757822bc63554e05176a0f94d3ff4b7b108f9dabe4b1c3861264e2bcd3c72b49fcd0a6153ad4f7a136c0bea77bc2c0335a8f17e056c3232696122c17e7089b35d4621ed9508 (by decide +kernel))
         (checked 171093 782 0x28dc32a5b0cfcec1cbbfba6857d1e7578300ea0324fa40c2916ed9813dfb62f88fac3efff5f7999ddd22c9598167f03bf84b8c49d294382c0f259952c2f59ff67fd285a4953a0d1bce649f05741d8007faefa2a180e2b442019ceac991f6ebd408f317c198db6ffeea5f700a1e709bd546359e27dca207ce713ff408db369a39c04e24fca6beb2f8767fe9bcdb6f70e20a8cc9935e27d19a18dd11aa4e5673b0731c942ad49a64fc94d0e6508aec2e525728208ff5683ad99ca056ca75b364c0b85066f7ff36abf28cbbda7378d17779f808438b50dc88fc34b6dd233bb820ea00ed54085a790e5df1f56dfd3ef1d135ebdf7e30bc0eacf01686e06a060eb605d3e041406ea556270cb794fade5ab8841dd340532cd42df83af7f4a778e7d5b18abb64dceffc3cb2e283dea7541e977e2b77f471adfded9948a6c8605dbc95e52f135e4958f26a4b2df2c8f7ad2a3238a74a080a266a08c530163918fee35ccd6fef6f928714bb4978be61ab7f778be9d4d9f0dea13d4ca8068c7f413431993043d6ee4b9221a3ece1ac15229ee5026e0f29a3918b08ff15d7819eaebbb064acec698929b2bff65101ecbbcf1ab479cda4fe42a864da2b0dbf45e76ab62324482921edf2 (by decide +kernel))))
       (merge
        (merge
         (checked 171875 781 0x99f3ad0b682ad7c85b7fda42a002b21bf100c2370205e7effbe5e5b2b180979f36be084bbd88a5a7daf0759fe31d8c12361f9a0361034a8f0c83cde6611b42669b2fa144469b1efda9e07f3d5f461943d999aac64d92b7e99fe0da416659f0402bff9e0b86fcfe1251216193828ce2c781e62b5ab3f6371fc86f25b37344066777e5f084b92918626be49167f9d2000b3d584d062648e72235b6b2844658507edd0aa13a8bd08331538a8dcd3fd27cd23895cea2e9f5780ad7d7ce815b3b79c51250de37651ec7a963dd098d3c052a70677ed00c2f3f28b4b532b3e5feb2446670fd26f6c7be95f2a40ef63fa6d169f0ffcf7e9bb5a2b060ee21c0b033c3d51115d55d068d6d8988a0ebfe6e2a06e9e46e0ee6fd081380396533fd2b20b8bd920d14f4ca279c7d2dfdc2388fce8f6533bada4508f5cdd711ab2822ac0b0514a198d60b2dddcc1aa90dcf509e9c3779c8c6aedcc71632f0b619db2a4e686179e26fe433645d04e616a163fcbf119b39997739a8d3751e95fcfa62b7a1d295a4e1f5b007702fef8b59d5fe163ee1b087eeb3a2bca65748fc97b0ec8ddd57c292d5c7fa9f15fd5396abfa93a4f912cb6fca07958274df951e811efb10e1ae319a6ff56302d4d271bcaa6327adc2d63a2865ce8 (by decide +kernel))
         (checked 172656 781 0x7d189322f68a68e390dd1b8aeeefeaf88ca1f776c21b8f36b8cfedece1f20fd8a9ac964d83f25272d1c1725608df31d9ab15d245a9653ca2d147f25dee5401e73387cef216041a965d02f9ab4ad2517f8c7828b5ccf2bd463cd34e7f2881e03f81fc7bcb8b5943fd9a7baf65fdd72c72e78ca5d74eb5fb66b11e1406f6d276c57265a7b94fb604d35278e192f7b1de1f34c696f7a155b4a7d1190632de69a6a1d60ca57755cf792a26bcb6a28d85a942aec3187feb3489b6074bc67d18c7b8ba4a4141105dbacba8cf3b968d0c50b8432b8e3e45812fc5fbbd54f801bd02ad8e3b462b4747b8ea358ede9ff08db6a8c5632280a83970b0c689dfec2035de0e76b2c7ab5a81d8205e652f3f08bc33699a0c7908a7cd7cd26bc55ce9c273905ddc6522617a5b6ae38e851068c9797cc56d679c90e9cfd254a3361deecc31a761c1a75e46b4c15759bdcb4bbdf2d62ad5b61efb746f01a4e02def056e49dd513a845feb35123c43e8335c7e9fd60736dbe2000cc7b36de56bb25cc1bd30bb89e307f5d842238582a69b0cf1ac510fc999accd5362d1a9f4d87bce21e55d541d1b58143282a9593c704843f0ea9270533e74600540c94ab647eb9c42b73bbb13b038ac08f4479f34b29228609a (by decide +kernel)))
        (merge
         (checked 173437 781 0x7561f6b6eac5b59804eda79c3dd2511562b7bce0e98d19c0a2ff0b2f2cfa7fc013377fbacafaaa83a8b09d2f46b3bc47dd0602c88df884c4e0625f69d448260193e0c2999b0f2a2b552b554bee9b59e8b3d94d82c4b197bdab4478f888f8fda7b9c7a5c5ede7577795206ef3abc6fb1ea689268ce349fac8328d3b59602968fd52f6bdeadcacb66051632e72f3c908d9f0d446b93541a241f300677c675add30264c1a091c8ed2b6ed08589e5e74dad412659c6587a3a92622d5c1156ea7a3154459bd84ba3d10188d402d94d696601b15c409c24ccb40f7ee221e2ab6295468fc41db059c36f4f0d294868e0f7b5f88189a2b2a553d4f24d632a1eaa3032fd3b9b738854b3be320481254c67d01b00460809ee0adf0b8dc5d91e84266838a4b9a563411d3c3ab9106ff1bc24df04bc3194995bce18d02d76cafbf5f7a21df06431d0b94997b043eb1bee5051d40c9fcf96860bd2fb3b77ad63b668ac3244fca062e636e1e2b0a7a563d04974683d226809fbb397a0ee196a39283839f620616dd23e4bfb80f91fec9a945d5dc393e0b10363f94874be693f22afd448cfa21a41b06c97b37b0f93cfccc27a3a95408488d3289f529ea76eaa40b838d6cb8d5651c8f1c0791bc873b86b26e0de8579a7bd6c8b95c27 (by decide +kernel))
         (checked 174218 782 0x1b7976bfc095f87ab95191059b2943daac3c6a53adae467a518109a036bb85babaed799be21bf30f1a26e562edd5f62955388ac250eb8eff4be7c1379dd0837371fd926aef1ebf40c6e1e7a8e9b8b3a3f99f6aea1670649a765077c6f6127f772dc97a272ca650a5cf046966e79d123d4d3add2f32b692449d99d2f5d7133f043a66e19e26ac7a49c778d74cb6ddda8d2e836b705c289c7ffaf75acadbf2f83fe84c289759a4b17db4d9e0f4f009ffff5f0c5b7ffa481537a504d27c72189c495983f2790a82538e5d19385ba8e47f88a40f91ce446b7ed9f728cbdeca8d18d649f6a3394bc0eeb0a6d493f7fbe6a2969d94e862d0ee2f451d71cab96e5e3b6b0a2c1c63eff338e5df2ab1459abdd749eb31bdc144c5a4a1d6bf41a7a129616acdd7f09c06b47c645af2b7424dfc28fc90fabae2e36929f19602677ece4ac90078efe4d25f286e3d9e922c8744eb8443ab9267bec9c8ec270a20eda0372aa2359314e2d7a03229400eb626ab2e8dbc0d9c7c3da376b9489a087c819cc1b13084a89019b7766d3ff446a09c4179f445fb856e8ad6625b734b8389365f2566ed3889e5183f87c089ea92b21e44987a3e18fc89e9a14f2a07c93b2bbf6d79fb3df2eae27e2dfe5469a1d064bea89124617bc32fd9d287a1bb1e0891b8e3a (by decide +kernel)))))))
    (merge
     (merge
      (merge
       (merge
        (merge
         (checked 175000 781 0x2d00009fab977f4196204bacd454317edd1f023c52772d081f699f47cde2466b97a6ec6d3cc61b1df96d0dce298d83047fdb1709020d241aa5a556ab136ccae94b7e38b9f847ad72e600de1852896cfcbc4656c11fb693a79f8dacf3d18d53cb4617e4ce56021fb9a71262f67682998e900fe591a17e755fc24082bf3887a011ff219ba55d50c8585e6c7397c76fe1a33792273f628d4f7ab1b1f2f611b4c1aa4b9195d02c726917c8e586ce5acc9e46853ace265ed1890507d3ddee592215f7447583de70e0e202e52a024aef156b81214efc204c2988de1f68e8441c59ce80d4396ab9e661debc66298bc1878007e658e204727e943ce60abc7e91780f776c43f413997b0be0013be1bdef75f6fedf619e5c153287373627fff731bca54065456b22eefe5490b0edaa793104fd8d772b75ad09eb5f9501f37ea25dfdc2788e1062abcb4806755344c83d32937a83b6a2646c3f798e2dfbdc94bbaf330add0d996ddba63557d1a0b29a43acd2b939b530bcc91eee2cea80864916dd8e6049862072d62e02b81e6c8b68f44880e11f68ef4d32e36e4767f5efbd919e0d139cd45d418ac8a83847d199e02900805a13692c20438558692011bba98d3605f26991ed6a29a1c5131db7ee610948774b27dc5c86734fa768c0c94ec5c49a (by decide +kernel))
         (checked 175781 781 0x18dd7ad0df5acc96e4173097325a9fb765bcc8afdc25e65911f2e24aed3e68e5e19cf55925f4c2ca639648824681f0c546bdbe1c1d439726a18a21eca01c4af59f76ab999cb84df069d2221898003d667d4b878d99620ac35fea474d141968acc3c8da116948653d3e9e7ff2c498d0711aec5c0209a02ce01f34180877beffccf2f566a8962c2e4a90515ae1d8a35bc9eebd4af0c254e3dd27d737424d52dc36b009463bd39fe6afb47642995057e3dda2d0412a100ea2c24132fbbb26f0721de0f78320f920edf720c5305efa67bfd02562cc00c3d0615cc8e440205506b6990c7fad31fb629089468770e25784c7873ebf3ee55be8092af1187049695a85d8d22988b9b921b25c2f484b082f784d65c3c38dd542af5f9a20efa653caf53585fb556b647c9505c43e1c3c1f15160cb623eedfd853c45f99924faaecf62112a279b551cb604d700d376b983126972310818e2533dc913aa249c53353d899b0a12e3c6a8ef211b679748c0af46aa95c7130840dd3ac99d6658b0cced37a420272e1b0eceaa681a12265c6aa0b46d0550fde0885cdd03b3bffc563edb4f9d0c0d53ea3259d00b44e10e36b7598bfd3e539c6757d68abc822719e4ca93f1769f804c3da05c38c022a0f3084f772c32fb94 (by decide +kernel)))
        (merge
         (checked 176562 781 0xd8be89486af69fb5b95b584cd9513cf0f6404eb8566c42f260f0b68bfc7fbe8b0257ec4a0297da00742a2028719a6d72e4477ad387ee2f2d75ba98ac3e5d54a9b897849d08b31967571ee31a3021ec6be877765213a5b642ad4ee9a8ac656f4aee457d8ab1e73643a7bd6d90c83dbe3ae2bd6897a4aaf3e493ce63d4d3fe6e118de54ee1758216547b4b1af447085201fd5ccfdbffc36e3e0a150e3c1155f733656520de4abdf1ee4fbb3c4b069cc73443a499f0519c52848eeaa975c64ada1281e40e86a1f9e3bfb3ac2c7795516c0223d17b0411d84963bcdeab357d0745df1dd51e24aa81fc08ac587ad9ff063fba439e679fdb1602dc066813dff79df6cfa57e798b693083e18c54d1333cf485f7ec396807b1280789847cdcdbbbf7e23c6a2d675554eb0750e8dc26a9f69f4e324be48815a82b9a069c1a3ad45b3de41992cc135dd4027c71672a3608115f5a4f7baca534252447461eb309d0508a8e669b8514e98d6e3bc5a5f6233fa1c7fece95a28db921cb16532df38d2bdf3f762234bfe2e0b656c679f9e1b4c59d84c7c83af4d47c26aff6745428576ecc41c06b4a0ce30ff6c327c76bbc6f352c63c8770a544ba1b5367d8f3fe3c5dca6b4514c9122925398e40cd6e62c02640ab502a6bd1e9c3 (by decide +kernel))
         (checked 177343 782 0x24f4703defd7f94ea83465d8b2e232c47c4da946e0e75f7287649be811c8e91cf28d3b8a9791cb679880ceb443bf1b7bfcbec40cf6b260779f40152350ba6414f6a43837fe60ff5e82b197a81884debaa0cb1fba030238c0ba110a1f2ea55bf804f7673dbe3a683598ef0cd1117ba0d7be09e9ac7fd44e8f452060dd73504f36783cdc6f3b3955a35cfb22dbc6e657933b7f23cf6357d8363a38fd90151d9e7b737787fc0cc8c89ce3de1c428d17c6478db39a9ebf7fc5788fc1a0bec5dfb934fbe725a0adac61d57ec880c565882a25707551f07b94c3ab627d3e896c1e31061113392e84c1fed439dfe112ec310cf2d62bcc3d6e5d33319a0030f80f53feb3f1763f470aeac837146e772ef230653a063fd6b99531660433c41496b8e200a7b23752630843b0e51345fb9d5136bace7e25f6a2f9bdd162a3817e78b5894f0689f3ddcffce9551a5e40958e66a2db6dfae0f7b0c40cd515ba855604089ae0fe344573e42b1baaea7a3ead19cb8fe1b2f0accf448117d03c4a8ec86ecc7cac950135e4c2e7fa7a70364ed751db2cc7a6636c428bc4c675b30ef4fc9312c86f21b124076b64ed7696e6a7138bdf94593790bde34d788714372b4b89aa88676bdc9c4a3dc02cbdb980e95f48a2b4d382ad9b (by decide +kernel))))
       (merge
        (merge
         (checked 178125 781 0xd8f00ec05d6db4228135f4bb96a4a917e76b16cceb3ca15ab7abee72e6dab4b3d85c97155a6e2c2c3449c2036772279bc05fc1694f7f4b3337952de5e0a715fc052ed1d9806bbcba6b1764ec90213e3e98432fad6acbc5dc32f65a36c1c2ce37b8c6aa62ad34f970d0601b2c949790ecbe59e262a2cbb19ed004018c16cff8c79a272eb9a6d280900aaf7210e0a6b460116c57fea741d3d797e0ec631ecb8990641675b38995cd2409fcbd8c005239192ec244afdb89d7eb60a420385d34784747add09c772f7a6867f3e4d4820b5deaf8d048065c46badfbd1e43658bddeec5742b9fd5302b23c46a08c45afca6ad7ce7def5879bf4b7fc208a90736b21af10a14fb5647fa673cdb9759eb60e2fa60498cdcfe6d35ab1808bab55cc2f2cbef60e04176a1699f5c2787396267cd99d917946902ad4af5555aea469a8ddf61f3ce59756f7613806a72bdcac4fbfbfa869cecb3cd9bca5fa8323f51d80cdd1a386bf7e0dc14bcf718f04a59f3ede139626d27c6e7042ef5905c4bbfb21ecf2819183528313196e423fe3f679f66d343abc4f08b2bc8475c79fff0ff7b0e6c2d28823ffde9b54714423e3c8f36a8bfef8b267790186412c8074d8a6bc75b06e439b4c7b7d6b14caa1edcd59cd51f30f999546185d8f8c (by decide +kernel))
         (checked 178906 781 0x11b664c2cd0c7b17e2c5e26bb152fb0a13dec83676c4fe488f6d90532364e484e087a6ac9454c9474d3eda36b59239cb30cf259a8d4b5ae3d719ce8895f2694122b65c3392ac2eb9c635051827a1b06f1166b0c31e0e6a18c240e9a4685e9c860a0d9f4b5e6ea1ce6698a045144d0f1e99322584d74903a0ad4249f6e64b2f803eb323ff92c6d7fa6444d0ef8cfdbd78dbdb5b564bd9a3337544e59de4a0c52fb5c96884fdd443ec5c45805f63fe5003924b880f3a3476df37ff9842ae9fc80f65d95bc29bb5e59650057627f190c35db1551872b8c5011a7a524bddd885314d757835aa60cf0ecd780805b732a1aa8be54a4dc0ff7fc4130e8fccc5cc8aff6d6c15b0cbc99bb26c1a2b7a10f673140ff46b39c82a1f39d13df1b08979da1fb9a4e60fb97e18503a61c612d909ebe1c24830b7e4695d5deeb7b05988a39db0af8cbd63d4254b26adfceacb0827c32212534baa1e4773aa700a9c64fae9a8ffeef8378b32564ac5c7004d7f55269f5d4eab42cf87a0ee670edb247b9b733b544f31f810275e11c71bd695049c6394826c67c1c5b2975f0b74f2ef4b3a473d2cb5c674e1f8aec9eaa0b49ccccd7851152774f9072ab60f5723687ffe105faf9a4a9b5d07733939078b4b5781b47dd93bcf9041159249d1c047658e7 (by decide +kernel)))
        (merge
         (checked 179687 781 0x218d4528fc2e35590ef110e59cc3b6b214a8e0bf212309797b84ed3290e3510d2327aebe14caf4423b58540d97457f949002391d3ae2d249f229c56acd98e5f96d4c36dae5ade7c6d144b5cbd304ae007dcbe08a9e90eb2df994a17eea22650f156416afa41ab222b6a2dc90aacad2e1f5c0148df09e31003484e9c4c88b4912e623a8cc31a1e240136936ac5412922ac80077459e10c608c49f631933ce170f65a5a8747870f53eea449dcbaf7fd6c4e5d0e6921ae741a580108112675084a69177cbf740ae2488584f8914cce25169089f9cab1fe02706d4b98e2c00a65ef1ef8fcf6587737025ff0d2cf8ad74427b1db6c1169609b9ded9c1c35d27f86da1a19e7a23b7d997ebda22b60698b19f1bbb42cd18700e4639fcb80f9013050d201b272890279427b4a9f37e4f4affb7646003a0a8419512502671adb208dd8f9117eeea48bed67e48c8dee87cfcc9410c9931b6afc9f46d0a183cefc2440e2bcc98c4b64375f42f00140a3cdcee1df9f9783653a996d0914eb66bb82cc31660e01dc97016a668b282e7543d233c652ec7ad55d7fb36bc435a4a33f8e8b09ba5ac21080067bf669385f0652bdc719b7ea53080e420d5766836a4d8155ed392ec3104eb1fbbecd16292c395175157c27d23452cdd5f39c3491d498 (by decide +kernel))
         (checked 180468 782 0x4cfeb1f6d39a1c9d1000ca1af5c5960c2e0403837cac3deba81505d5ae5c669058d946a083157dedc236135bdd829a9fb7c66be0b82bcd866f7e7ab7a0bcb306c1284fb55c6c760532c8a35ac635e89f1592def989522c802d412260b3e498064bf389d670588663b997745ed4734bcb8d68fbc15c5ba0e97e93dbc409c0db6ad4f9c7a836c2addd835dfdf098564f131b8c086e7152d6e5ef2e2706aced5aba8bc51938e604136ab42114db37376909a36601438c0dded6d92dd2129eb2464ed7aca26f1c4cd485e56cd215cb2970f30d93d6e24e738ab1fa1d3ad57f47067e572d981fe4ad481c4902b7a16e08de8a24bcd93bae1da66f9489495d116a2a74de20525e79dfb08a1ca21ef6ad4aa5f9dbc6a97997ebe495e6bf529a1c012681db3b821b783b5dae3e56480785d34b73b62436c2731fb9af31206b74ad0b4c3af38fe87e0524a0d6af8dfe3ed692c6e9edc375d61c9366fffc64f667b400782326d6df1202481b93d3c7705ecb5918ce97b083feb97b24b5fdb0f65beace7b099716e91829cb8ef8502bea8d57f6c70901d8999636d66123caca3e4fd7d8b7b40d3c87ec2b467656eb8585db8cda529ab87d2ce5b6edc2f6a24eaab4870495f2e7219373f24cf6 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 181250 781 0xcb9419f9df1b5b4ee531e4351f06cb662f4a99fd8758ad13fdf71ba2cc25365592c2510ec7662a897ae299c051387221ee63f3a7f2cbacf5246ce0e26f71df4d75c0e20048358ccf9a202c73b226740b4bf3a3d2aaa1dc754d75307268cf8073f40e83726275ced193e2750088f6be3fe1676ad06de9560ca4235e75db2d60eebec759e59c61942439f005417ed3eadb29883116c9fbe5d2c298e7bd75c8b73dba9ab6b027a769157a7098d3eb5ca8f973411888d020e63060db79c223471bcbab8b3bacab3b6cd320bddbdea7ebe3fdead88c89cd6510bd392c49825eaf630a222ad1686a8ca89a2dfde84b348227aba1be80cd1ea26a5e4dc489d06335c2420694ef789d7fba341bd7f0851ffb5d84851add5414c61c75b9b5e241579a158e8231a0d7dc3edaba9432a0b33d40d174b28fc0b6ec402567f2de926ab4974925bf14f9f8accf4927714acecaf688e64113c448ab94972055e1908a70cba74a5cb4cdd1b8210c6f95fd672134901bdcf42815792abde0dea4e75297ddc738f02a71b7f2d61e9aecdbcfa29ab9d135cfb8c4f35114184e3a7fa0cf50530e9e4f21ca0b27e21cd5cab2c79737abdda36aac403505e73a2bf3a3467ae8c3add931f6a4c2246423ed7bf146dba3b3c5e76d1679f0b18001f4e704e4 (by decide +kernel))
         (checked 182031 781 0x9a1e0a84371786e2d6b53e3f9c897f9c16c67d514729f170992e75db987caf48255423d60400800dee5e1f6380a02251f2fbd9e0f55e5cd7876ea38f0fde3d804ea167b96573eb72aa422f6b6b31416c78274c5fe682a80e34916a37f7ae3807b21eb4cd0bf2af9cdb6cbfcec8f139364d55fa41fc3ca84d7362a901cad9a9bc22e1c95fb1bddb505a9744447c35d38a7674c04a633d67be8c8e87470ea297f30f8d205f0250f8c79649198d4346587f4f9168777a2073951ed6b554aa2e6a88854620301c5fcb332bf0140ab4ed0c6b9ff54f0b70088d97e6fffb1dbeb28836b1c08d3c0252dc2c2cd434164e4e9aef319799e6d0da21fbbdd107da705fc21cb77ac87bbd6b3b97479b945f171661bd46bedf0fb8f8433799b09d10a57d20e67ff7a12c2228a91afc4f9814cbc74f97e02e0c0eb8821304fc145ee75757a201bf6770f7bed6b2c67d4bdc6c6efbc3e03ff4ffe377c2bc7b4df7a11fca0f7fdf5cfff9bbd90bf7ccd0059448b6e35be9ddeb8cd9e42cd38f85eca23d95b4220f8f4e5a18e4101315a761c58cd88d62e8738559de59a21e3624a2c09b98ea89fca675cdde22c687fc5ef6636da3bc6fc39a738f810627361cca707aff3e42fa97902aa1333704624 (by decide +kernel)))
        (merge
         (checked 182812 781 0x162463a8b2c1939d840b15be17bcb33846e8a2f5fd6e116ad2b8070134b90fb2510e140751a19479452ff907b662daad6b8d48b44d4d01101048dd0c0702ee48688bfb59dc7bd7b74f773d4895093fc3821b81ae5b6bce8ec50a4301b390a4b6652f15249f96387021e6813202a53b47d39fcff02ffa11b8c8befb02485c13cac5c9989cc51ceb57d577caddc3a020527c8e3a228e0a03e5bd585f984e72ae8079f59ba8a4a5366665e2dc9509059de973c7b36d35ff631ab6157107a20e57ca2d7290652d9dcdf8d27d460b1e733b2bd81ba56425bc3ecbc572c71222705fd8c7705f8a51f7609e43fe806b59cec7b0a6315d65b43dc6b21b1d26c760f94c510b061ba3b2714a38ab4f1f70dfb0d99db14b820765ecd56fbb1ab09ae60da68167cc9369b4e693455bbbe7c9a06aed2db3baee80de1805caceba93be20020d2111f080bd9acbb9d44dbae32c5f115beb5c8c235088b13c1226ba6aba2190b2122da72b6b143affaa175cc12431fcdea086b32966ac53e1419de1af0d01615b1eef625452314e37f3ade801cd1032cd07e282427d31c1afaa2392a504d76d55e5400aabc46f1436c65b1fbb3a6b4cce86c49677020ef08690a3be0ba473baceb63b3704e93fb1cec4d682ee8c8d38 (by decide +kernel))
         (checked 183593 782 0xe13d0e866ccf5d433939ca3193bc4a87cf803ef25c9992568f51020bd7ba7881c4027402b6dafe655166a3602350da84c4feed429b2ff97b5c60a69f55ac921f98f27f41c0607b61e2ac4b9022e1d8fcb6c266b0fac5adfd0e1b2a8457c7e216fbbda65e1d2bfa0502bfbeb2fbf25a844db98c56040d7cfeee8131c3e1058c761cced942cbf4d85b212a9b78e477146a55ae964a7b6f3b74682145031be21d9e6746cbefeb26d17ee2037f9babb5d02b8e606ca1ec54cbc051622598b9c6f9551aaa2cf4b974de0760b4d04fe113ad2fc5b7f53249ab1787fd92919556d8c336cd4522a8a4dfa0d54d561ce2d6255a3cbe459b0c4af3d77e2dfaa1cbcf7fbedf28d9ab2ad1fc5b935e4064917925f4b254b7d3f74acec445220d41e2480adfff495404563e38e9e7b30964485c511304fa4a75dc8796e469f0626163c678bdc50524a5570659dbfbda0ad85518f989025314e534fc8d62c90f1a83444999274efec6c7178d508dc69b981cdf1cd43089966e0b6d382be2f180c69d262e4dbc5a79d9cee386493b3cd6252b6354fe503be699b67a83ccbf23938fb766366c791ee2c239cbcb7caaa61dc8a04ec0f3f7261888947b410ce9906ded5217da410a7020522ca1e4099320ac9fae64a3fb7e6a346348ecc501ecfdc8a427320df5232a6cd1b9c656d74680c3694d88618d58644 (by decide +kernel))))
       (merge
        (merge
         (checked 184375 781 0x28921a967d9fe24290ca5ddaf70da11150591ca4f037b08bf35e357b38e818aba00a223f63ec11b4023f1f4fdb991617ba273ef969d58cf625b022bbcb3543808da39d4ace9665c712cc83ef3bf2c014ddc39155bce48612a4d656e962c455466b73e3c579b22cfec6fe09583703bb6e658c0b14841516b2b0991296f447d9a16abf4fc42f9ced7b4da9df45cf5ef728137d562d7f1086d1d888618d393708472b4ffdd41543891d0a9005dc28432188fd6b3e45738a638ae40f0d05725c535286127615f08dcbc395e5410dab293cc6b8bef3106795f007f99cbc83ca043f44898bebbe1f41a8adf525f7cf2aa2b09ebb937d0a6b411a708001f850307efe1bef8b4017a48f6b8edb6f648c8a6f4bfc29714e56058a23e93ab58db6ee75c091da8858502aebd8ef58f3bac6ff19a143ca62c5e74aad5228edd70e125467f9bac88903f44241b6a5ea45c07b4659e92e9e7b6ee85ea6a72fac0bed4c6b72f6eec2093f745f22b7af5c9aa9e0f33be0a0099712bac2db497e624c86222829c4322d00c9d76694d2abf02207574522cb6cba7822d9defe7bd866448b089424a6964449dc94d3ea2b4de81c8415a54e3c340d77725c8d680500f20e87ae5a5c98ff9db64c5912b96b730266c1bc01e232fce0d71f3e9fee (by decide +kernel))
         (checked 185156 781 0x1b6ce6de595abb9c2749e863f75769933f121ea2740740a948fc71336edec5f0accb9dd4a7dd7e246c18f4ffb453d17240dbec0f5465f2ee0ec16af4b272a43387cc2264115cf87ee3f1a751d8cb127255931c1ba0d5473e56349f8a6d1263ed5160dbe5ecf8858ac08a65afa25da2d184b034e455806bfd264a21bfa36d9e3b53e9213e18ca938b4800085c65ba4795e58b108e83fedeb85b6b7fa0c6cec6e130d2929ff3b9072d03aeaa90978d0e19ad17fa02e02968e31da512f9fea79fa97f2623804284412cb14df5a7c0f83381e9aa34daff475666fd7b1a54d62c5c04e025fd006b9e1f489ad045f67ddef36e181d4adf4b90b45ce0ee0a1b7317b62acd1e21afb565c372fa9d1d5e46556160b6cf4114433c94ab2d3d41c25842fbc4585c38b05c45413d2851b3a021760a09ea4c111aa405cacbfd28fdfe55417c630fda7c3f5409ee1dfa22d2673fbf1cf71ef7c3ef9b3c42f711e2c3750495ef00a9bc1c815e2042e7d4cd097c0b325fc47ea9dfd5f0e04018742b3553fa2fd79c4ba7d7f3227df2a10e84dacee7a53d52f2ca311ac91526e0c4bb0678a70621e871a3dacd1f0f286c0d6dc835712862ccbec6529666d2e0dadd25c7f6046d1675dc8731b9a07571893102960fe2594523c75cf9c84 (by decide +kernel)))
        (merge
         (checked 185937 781 0xaa10aa9e04db45f053ad327f1fa2320964482a80305cfddfce01550ce09e0630106224c40fe87e7564d863f183c44763093d1cece3e8c26bbf62cad7679521c75fb01acc36a9aa3dd05d6bf7d8540760037143e6ccf59c070806250ef81b67f87c1e775dd91c35cf08d196a807626a7ac65bc0a0db7c7747ff0a761f45e95186c4648f33dbffcdd97df01cf703c6213d5a564bf799ae2ad7b018887f7f72e9bcffbbc5b84dae2392cd6bba2d2c72395cbfb7473511b159ef273b673d085964e52d57279a2119cfcc54b91fd0e0235a4ee7af03421031aae462ed39c19f8096c40d3c240d839ddf5f8f6d024cb19b72f02475e4a30d8082b16063c17c586e678684d2eca1346c822e13c3c757b30b72bc066ab08dfd0302f773ec3ad8eb1e4a1e68cdea1fc86cd6b7b8e9134e167b30c68d834b58cd3299f4fec60402b2bf52bb5ce0e1f814cd88ed356eb8535c691eb313f1bc2a06104dacb34c5ff84201f65f8ada1f991d5453c3e5aa758360fb78cc83c23246cf63cde130a9fb86c49b140e452eaa6693de72b362bd6bbdb358a836e0b6ffc7fdfb9d20c90c370f65665045a4c9f116b89fea0e6bf1ff9d643bfdd68e79a264a62fed86b4e2907cc1a75282e3c47b1a59b34fda91547261d82137f82737725141c098f0ac6bb1724cdfa20e6ba3ca (by decide +kernel))
         (checked 186718 782 0x2d04212fde2c1d534a171dc676f4de3b3723ce182ac3a2e6a5efac4cee039ecb88a5e373e1372886744ce768e0e71d7058e139dba2b7c04cb25273354da0916508358db19e29087e64b93a5b2c34e6a76e24d2e34eae600135a4c03981c19f28558a1323cd1d0d6140eb1f4663ad17afdfa67770066867dd0591e9ec9e78ae3f3a18a1812bd8c50ade32bb50cb0e19aa5925eb1d30d3cebe39658593d7571db5635bf4069bc48fb2ceb338eb44c65efc6fa81834259233aefcf0e6a35335ab26088af6be18e6634cc4b2020af437904d53bcfb228097fe3543b32f0c3219aca539e8ed2ae5c86d4998103fc78ef6ea21cc68985327bab178f39d25e36b077f5c72946355a4452e0c86a212fb56c445620858610b5c69354b426ef3232aa9463c2a007c82dc101ef68c4d5dc8bbe561c5022055258fc61fba0172059ed218f7d3a6a9b5718276fd989dc77bb887e0593bf7546d57b129a9940a37a26672b275280e26f5990996f71034e80202b3383effc965d7146010a52c429a4322066256dca336af1134e0fa1df55544016ce8b43f26bf9f8c19eab9c2f7be3038af194263ad2e1ce13bfeff0b901cc886473369379259a129922ecf2158bc549b5745ffaea6a4ee7d917d951f471b6adebb7349367f8 (by decide +kernel))))))
     (merge
      (merge
       (merge
        (merge
         (checked 187500 781 0x905c54c80afc955bfdb3add1240635edda916e9ffe0363eb2c2732b787b54d59c975b62703443b725c16cd9aea1735438adc0e1d380a46084c18948a8a19e92b867283e7d73b62cc986946cc2d0d9245e5a86d8112699ad4a1e9e458c9e344f0fdb903706f809162fadcbd08ba4abe0535c0e103b87cbdfe0e3ff4be5dfde4e8b7491ef50389be7485e630f79f5353fab20a0d69c5c9f8a9ccc82b8af0a21f31015da0f384aa365b4b6d86adc5ba8aab502ead6e12a2d60cb4775bfeb5c2be432d8c075feb480b1d981296cf9dfa87226fa897b01f2664de613ccd3fd5d9ed0d70db67bda9322549e8fa8359e4906b73d8b4d4ef8fcc061a680506b436705eee49d9b28f095b9b177a23f6f6d0f5fc1e3517033cc97d5502554bb70050c9fb5f04e991221efa7a6644b67e45cd252bd6a53511cc7380fdf92da388b0469f9490afde310a5dd52a0fa09fac0a17b6c565da87abd5117328e0e0de71b8740d0c7891f983c1292c87ea8460089062ed194ca4079a314286e7528cf1c364acd0649de0e11b5d0ac1a3750b4bc26c5f3c40ee00ac852e1d68087f4a9397f7e7cfe5b6347dde01d9e9999f6c47d39106a405bd749d9b15709e8085194e5dd120b754f740511c874bb9ae3f56ada7499495f0d98ecd1a39840e34a293549156c383e3cc7c08e618e (by decide +kernel))
         (checked 188281 781 0x8c071e1c5c956d2b155b3df5802ac6684d36237b1150056b1020ef7c2738e25d5a300e5ecb7f6822a3000e6a16fb378d05c3361a2a0c7529fb59afd3a7fd16f6e6aee00b407d05c2f9f9b4e45f2c084ade921c342ee18a36d9c69f2d6e2cfbff2f773e44811c194f8880c6bd5ea6b2969ed89bec21cac5a3444bdc7e2faecae8d00c408fc49f9364ba6af41803c7bb1b8d77ae5ea237b6c3f00a3fe0c1052caf1421f34d1826d39148dd3f525324f96fb742c2b484a2c4983ed0fa5d0bfc8dfd72b83c4f200698ed428c38b91777d9b169e278a4e93233a87ad4e01ccccc823ccb8117e0a9c9c04b2a497dfe0e7277b1cf599aeef68653596c83548527b1e743efdbda9244f8e8452d0d417131c916075803e5ea4d973f452e58a84ee94bf14d5f2ee84bcb31862def8575635c42516558e02af9c5a98c1985e35a60cdb33f13ab54dbdc90ecbe3434628d8a8cfb3fdc1f38208ee358b9e95bc59681a0a9fcd0d266dff5c83672a3e123531c18b6e9196e38135fadbd50c9704db3e416076c524b308e54b312ee108219fd0e561f29b5991f1ca18e8d59e47e896e1298f7e893e00a0358e34837594416ce508366324730efc4b120e83ffef32b4edb74ff870afef96862fe69b2d1af6f5a013b027b46d725b97ef61c4e8 (by decide +kernel)))
        (merge
         (checked 189062 781 0x157801e67422ff42f73d7b284796754f5ed76ddf8c8a966567ee9a5924247e690a46f29cc7858c35c440a7f10633441b2765dbe2ef10e361fd1a65a8b452a015f00931657f667cef32abe14f094a4c75ea3eded89f58d753e63e71d684380b8dee98ab95e8101284b28d3b23b9b614fbead407caf55401c500e4960465c75a8cf23a10fe24228008f3b3e9a52beeaa695da04a9cb3abf902e6c020b2eb2ae85b5d2c6184e883e3126b73464095436d2624340f7fe5ae6de401c663ed0a6fca4277003986e9b0ce33c59ed8e42d7e873c3a8b9c34635b52371b980e94e717c5b57a5718a2919e0257fbb081d381cb1712be3a1326d5360599f2d875f444a15ff76b2e893c2750f0ad6947df07dcd7052f8009a02c6ef2ed3434c21cbb8358f7917a34298a687856114f75e4f1553b7052c7371fcadc9d3cef4d64e0b47eee64f7087494235c6d2d8fe91086b81e97c340bf233d815ec7a10c2d461a141fc32f1f056aa3e42401401e3f0468cc8e57bd1630b52e5c1c6497ed1b5b8dea167ad31254d2906d9962b7bc4039a0adfa57868314d9428e0445026534684ee787ac09518f4f59897e04376f60f58858354c00293c95c4cb17322ea82842d29edb336a242475e133fb28a75600e57e19f68ac9c66a6044c7b6d9ad8cdab3d8f0acdcd55146e915baeffab3bb3b4b49061dddf (by decide +kernel))
         (checked 189843 782 0x2f7bb6b5e5c33fbd8e01725593901c4c841003fcd7af7ee65b60ad18838d27ee2f5caec5f0cbaff6d42925960f3b6986c4a667e56ec9320d4ad0eb29aa83daa2c4b26f946b4b3724fe138f94a0d5fb19cd2a7b804b8755a60d0604b3d7c679f01837679ef79e7e50402c4d4f2bbe184d3e7a29b0c3fde22d45cf29f2899e451f0e2c65e6b8780a444afb841b3bdb93978277e03bb974d0cf0b991bceb299b575a919f571aa7067493dea349fcb925b6223a0f0a319e81be878048e95a7c34e1da1b560d5c427b56f9fc342cbd8b094a8632d9a5bc5f6c8e727547a3ab771973af1e70b3b19bccf80c88be326232bbc3540efa015aa7be99949ac76eb8981646741b99a2ba8d65c9197a0024f8c2c4a4a41783302bd12a30a52a87435819b49c35c1a78edc5d42a0ddbdd3189b679e613e6158e2e8cb1d18346c6dadf2d7f29b544385e23062ade062d11a470d2174b265032b263d3d3004d912cd25be42c2071d99546787cd4e39df711997592b854150bb7f1dc8d126ff71dca46335761d8b7ac05276e881918d62ea6eccfb0543eecf9a5baa908907d9766aae7810b39270c9d8f8bad468cf32a24945d1979d466813e5070f911798f27fec493be4f0aa35a7f261aa47debae4dd3d4c4c5c5259fef847af6fcbc18e8df2f5dc43e (by decide +kernel))))
       (merge
        (merge
         (checked 190625 781 0x5baf73c5b6b2d48a5fd0b028f9332b76b9242b5e19b936008b24e54c52f6115d44f1fe5ec4f6ccd3176470adbbbbd0b728db8a8bc405a29e238f3f47b757a24d4d5b20ce734d342365f7cc19c8be5151b05f4c5b41529202c54a4676ff207a11a639a62ef6f48faf5a2aeec8507bea2b89e59debdb5058126b2ea94bc4d2e4a02944833e82a185e142b23e2d768ead83057e06c0c8bf3aee81f0bf647aae6d5fcf00d29b73a276deccf9d0a9e0bc3ce480efb8b6ccb7652e8682030dbf2f0531b749fe6ae20956dd97008bf40790e8cf09d59c8182c1995d1084513691e284d8ee9b882680eece0fbe3292ba232b73cd1718415d876a74ae423b2100097411df8436c413ecb0b44e020a29f900275c33ec2d43e92a92c05547c6b8879775c894c583c414c8bdebe91b15a6dd2455642b503e67079d271e0de9063d9d0e1e42c80631eb3f020be34bb6905dbba0541f81df9ce770743c9eef36c7b38130bf83346820b890365f5673ec605ff2b7bf5f278183a8aededef0b97f4a467e2402e81e9e6696f192eacf6363374939cdf01a74ca834693effa227f62566d053fdc076ce74eaafd888c20b3ad3e98587ff1a0b1791c27f7685174d1e31448b49bfa6b7d01ef82a4eae40c15d629fc708b84 (by decide +kernel))
         (checked 191406 781 0x5dc9cbd4ef34b403553a4902ba25263037c1d1062772f802be67f5975eca40bb73446b14c6bbc7d27687ad2357b907facc57865c558a04c265e0dc54cbe264d148f89ee807a25e23ebb1dcfe0c58446ab398be81ee5e4e628dd156e3d554a9637c9035670bf6d90859ab88a2484cf839076ee23133c67670ff639ecb4b29ffbd1896bd8868399365b78885e50080c3c0792db015f729ffee6ea3bb6242d4be5392df747e0e6e7c9b5aba949e7855d6d21848e25374894bbb7cb96cd676b0af787c621d7073b8598870851045650ccc84216a1db542fa3fe888e938b7d71d3bbd6ea8c8e1e439499a208883d452f9606e95dd96a348d95bc679268536ccb07979b65408b91cc4739b1e0448a7ef25136803ce052cbd3bfcd30eb029c2c9b6a5edadf7fd9a8bde261a72e83d7ceb31ce7501e80ae75ed100c0fc3c3d985c9c219557efacf079001381791a795763de7035996fafc693771cab20b6a6c5db74099b550519b674f1ef05affe85d990e2667a0159c13f3260ad4b788f3151a90c0b988401f034c83100fc52410d7f896b5800a2d37a5a68f922e485d7f95870b202a4df875107a05c00d49a13119c637f6f3d6f5374ab8bf47bc466ec848d060c44033fce21cf1c589c3d43e6e00dd003cb0a6 (by decide +kernel)))
        (merge
         (checked 192187 781 0x265b3cab6edb24291bbd58527ac3ffbefd9bb5bd40308549e7a8f1e6473b730cb2f3de411f89e5333770c05f19fd3dea6bef1aeb13249670f428e77563912a05057e3a0bee4a8e3290712d36e855da053b70b6431ec4881b01ef3e439986f3ca1582925ddd7130eaf69aafff81a5a97ab3999771a8a579c43202ee25f74132ba7deac71487968151b2a36e2abedbfd277100223f9f6f722ca2da72d4dffb149dcc3b99d0a8d6b78fee08625bcd58ecd892cd6beeb31d5efb134502c48a8a3c2ea2d3b275ab2c16008ba8800189205c52405f9226337d735c347668b2d1713c03abe60f8305574c4196e92a67f2d3472c0858a884c454389f9d2f2298cc93d07f6dab825b4c75f0d40d5afae54cf0b68c06fe5d706777870c72b184dd685178e08975f375e4c8036d2b11aeeb728ff4bf1027cdea6a16af34c3d0be01d00f34779be6a7ef1cd7990755351e76b1e2a8a0845dd5667f68524e730239b060dab0f718e597a4bf809255dd63d630fb075ed940e23030a6c4fefb51972ff163b9e65920f03311cc6d0315845a353ba211d01acd1ec4275db72a0df29ea2d158b52492a3a58ef57e83ebc6f07baff76ced6dcb0b4c1c665af39005c56c2daf1cab73d0fd8e988453a54709e17719b08555f1dc00a23d51b384617e98 (by decide +kernel))
         (checked 192968 782 0x6720bb21f2d1bf5fb0c40a1cdfe518c1b01dd210e9aa4263f50756c800c99d36a490a9ac013a8ae331a5a9196d2297057cfb5741bb19724edf2628e053e553c98e104d0774c3264daf75ab8cb5f57c5ee45ba02ca172c6e64c0ee8272e0d557e8b1b7ccad5d1053706baf2662a5ce1090d8746170b5201eed0eea2459838006eaf01d244ae8d33a1b5ea76ae8d829ca22c4415512a29386a2834eff4b384703e7b1730a6f4ced82866f09df91410bee8d536c8cf4935e6a2845c40a496b81c23e95bbd7efef0bf065e4b0d10a5008267a24ee8ca7e2a9637a5cd19de6f200bd453ed1008d407cdf7b3f63ba4202d8590fbb3d32835ca4cefc01e0e9437c811c9b7316f2a461e8fbf5ada594e96e1a9487a1e1092514694a4ed74ae712651195ebdc1973d5df38a99d54341c70924a082ce282235692092616b213cc239844204b05475864a7124e433afc9b644d5cbc09a95c53bf7b14d3a7145dbbc9e1029ecd688b7668641d1e0320412f80a70526e8236ff2cb9fc45c7602c5d0e0383dfbc7bfe137fd725da8bfb4be7da05c684afbeb37bcf2235a72b7c3edda83c39604965cf4b16ee0e0283a0008ea521ce3dfd2db1ae18fc670d3deab5b70db151638e2f8f2102e2f9ff9b785f1f06dde9d6132f239f0db81 (by decide +kernel)))))
      (merge
       (merge
        (merge
         (checked 193750 781 0x25a9f425bad1108baf5c72543d82129d947208419880aa2dad428011719885aa3321d9e1cbfa497671a03e92636ce06e3f28b330c9e9f8fd91a3a1482dfb0aef83346c8dcb192c202734da4f244ae7baf6c058e806b25b054f5f84067c0aaac417a99962d9a4ab20fee1ab209bc989f68c97a5761eb6682a153e6f2945b476fd37681e7a49cc040714e3271dd549da14064d5511e7607370673a0a5db6b0c7bf3f3023c51dfc65304ef8b243be92b7f03fa4dea255356db2625a0ff16303f315b137a093acbf1b8144939f03bc3bdcc4a3bff3db16b6314220ec9d908b87a5686fa54d2636fe29758529a2031d056269180519a8f3bc7bbfa9900de940602c70b0eaf9ccb27d76dc66ed7658ae710bcb0c5d7a3af2e3772f320922564550007b0af4184a0eb86f42e46297c250566f77455313ad551832741e457eed9ac96c0b386e4432213235f139f6d5aca297bc7273b9cb72d7b4aa3cff888c84a0c22547a2e8d3ed2d97344207401afc4a5d0e61ec626a5eb23cccd5df841a8e714f9748d9a00cb854d38f0f2907922a047463b871528edaa4870c7e8629f0a6740f8ff3bf29df5e0d775265326e937ea11a8ad6586292f303ecf09237902a820b4e1169ced861bb44bd57449a98e30e19728bbd6d958d52812e20e (by decide +kernel))
         (checked 194531 781 0x1201928043700ceb7778bc393996f015b8c1c1a0fce9b46603118d467ea5f784cef9a2495af14e22979832679251f7ed144c48c23240fa6935eaaf7e8dc31be7f97e16b8da5407bb5f54e372889769a379239b2b44c33fc1e3d0bd9c8e397ab4071b4e00d80379e574f59315e57d25575b4e4a5e513b0b34deb1c5cb89f2fdecd65028d1847e509405d82c6d989765e76b16bdbe58fdae3183fde7c21c18f4a8f3410e1a748a7df11ce74c4b6568470550e3dba31139f6ee5f4c8bee249c7aa9c04570c3bda05518acf8598d9da7986cf72d3e0389538ccf64f654848da103bf1b556d7a5f5efb7f67e7f2e51e2a280a7a3e122ff4a901fa95d3ac06cab96151d815cd51820e81af886fece2efdc9d980e74c3e7ca4a961cf48f1e5cc51deaa000038151a5f1e66364fa3f7e043e73f36be87f678c02d41dfba4670431de1035c1e8b9b5057a53d97edea5deb150e8d5f05af8ee3eb50c2552dedf11f6464f45e679f5b927cce3cbb95aa59d941e7380f84f9663b6d491f8adae93ea7dabd3065c437689e72afb08dc7d85f0b2972251a4f379ad1fe11405f773a10a725e5458e1d05c05e8daea75d1b34054cb6535d936dd6017aa61550df044993a19ace19ede33732bdc0c476aa040d56d6768a0c08497064819836 (by decide +kernel)))
        (merge
         (checked 195312 781 0x9ac5b1962ea990b97c46aa4c29f295ac9bc108aec28dafeba53f587d2d3d150bad4239c017ff582f83d48b87849ba7dcfcb4eebd1b726c98027b135807ff2d74e28e5db6b8faf37a752df8d75e3f4d82f3c63e51fe2635d73cd715140766b46d80169e7e3dc022cfee665aab1c566de6db947ab8cd85ee4f75936c7ffc2a0d26f82325e54b89576442a96526f5035a9a6cb90ac771686c56b6608d11d0831fc89d4adcd508f5ced755a39d498f7820cfa06da212f9b2cff51b04e275b5423454bd0854d3b870f1fb280a2560471b4cd4208251a2f41e35f6074f4eafa2e6e11167e100e5b81869db5b895c5253ae950bdaacf3594ab8b706bb80a1e0d54d4934125d0ead32b204a2f7385891d03146833abc0a8649274b8667a9e890937c97d8ba6cb94752497730dfc85cb7e94d8f09afe6746afbced5abc8b6cc95c501957961c65b6dba3d70eabb862c72af462643a59e39e18d89dfcd1b356636988b18ae462cef16d4b4a1d3753b38cab8323a91e43684f4b85d2b5c04566456600bf3bbf1bde3592b5495caf4f5aeb2c388ab972d32e96eeccdaa24f9e8aa1c51b8d8ff3fc43f0fde6a7219f1d43cfce455d197e0fa48f813016b0b6df55a3ddbcfa1c93846b9fa607d5507d1502 (by decide +kernel))
         (checked 196093 782 0x6bbb96eebccd10c15d46e858d71bc919178b21f7d5c82960f2c08c23b7dd4d5350c5a3bb4b4db8ab5e6ad21d1e52ec10b05e37d028de9226c6865582322d89c9867e3b54e4194a802a2acef801dad02d6a6d4ebbd3e1954e4b8d665dd14cec8c2bf6c23b1eb3631e92dad18c8cb6ca14750154ee8799f9cf6f0f9fb52ff25002d33c3d4e37383f273f6d95d36fec4ebcbefb151f5ede2187f36601f40f3be5effcd7e3ce067b91b2b80a7bb86bc8422dbcb550a727c470a178b3e924d045fa52d59ab7366da492cdd4a7835f306937ac91464236183bf2cb7127d3df7c6c0250ad123a14fd9553e15c44d43963507d885e2f90bad1614b0b97cb1dcf94a5f469eae0debccf8e1277f5fb8e834a2349953a987b16db5230a87dc1c19aa0d5cbeefeb34018562388bb4b3c9e32a8cf630acd2acb4859cca3c2a0b90241f687067cdf8a915fbb87839935a4ef58d012c37ad85d7548ad8cfda340856d0d8599ccbb7caad72ad137523a0c1800c5910170267d01c196e034533359d48096048b5413720c4ff877a11f4d9b68471b40a0b3189750c37c7d017f6eea7bb4cc4d3022551cbc9764e6aa4588ffd29f6575771d1e6dc68820746701f16896c049dec3a1 (by decide +kernel))))
       (merge
        (merge
         (checked 196875 781 0x7bc38100961223da7060400f463068ee42778af2f6ea8dbdda1aaca335dc5db5fb8edb08dff43b8e78c76e19b7582fc9b75efde6196b482f493638078ec850be197ad050db134fe5d8b3c2c38db48ec2c16c3fa870b6186e6a0571d99a5497ef1e4dc794c5a3f8cb4f5774491a1b987edb9107fa5f4eb41ef354f9ab7ea99664361692cc22ecd0de0824ab9a176f59d6a2b04167d542fd835af971ea93b217151ee1dd4a52251313fc3d84de712edf9667f994fe531d6adf67adba64f528e8ce3c81fc2c2c5882daace0aaa7759bbf94221d306c7c7f8b0cf0ca6e064056cd98f309316bc231bbf11e5351d4e0d63d27027b822b320775e7898ed214fc7b925558f3325bf6ecb4f8cbb82c674a1fc4334d86b087e9b714ae90ced460509a24b09f14278b784154a4368cea084824b6a57679e3fc04659412147bd3e291a83c77bf04ac8da766869e15a5c0768da972ef4cb2e4a3899b135259e393913eb9c21ba8fdf1126ae09c857f1953d9f1cc746d9f5f7f05bbc4b07a864104ee0a7886b2f09ad0b00dd814a54db96a20101021580c4a29bf4bbf148116e7ef73a29e3c1af106cd52a3b584feea156456e62c6005ef7e2b6874b3a57cd2c215effef236a85903648d7a511dca4c765ef92022b32a05d21dd3d9fb83a76a2cb3fb967061e2e3e6d4dff39 (by decide +kernel))
         (checked 197656 782 0x17e07df2eb85192d55063710487264f6dec2db44456b98729c66a85c4f34725c9473a8a3115f67610fc1e75a5bf791761558dbef6de4a7a7944d5943bab1b76b68f35d3a117848f4f4a518d9314724e28f96615706e2ccb10a65f7a8e576419943e1cc597a884f381f6e4d31bafebb6dd77808c68875e01ca66e3601aff03580a4b6e0fdcc7e68d50cde3287e155bb84fd4f1383ed3613f5a628c6b476775f4387ac252707843965dc653fd5a891f1d0a10c7f17aa43d1251d9374681185c159622f044bc136e27bb981066dde8c75eba40a859e4d440c8cf851ffdc6e2df7444878ef8ed1ad4d092777aec0a024b7e39b4beb46c0a24aae0caf4abe20b99314061eca55c91a54b43ef4eaed1ad0fb451e2147ab20c770388186fbd4cf5ea38d7d4ee6f540d2251794344dc08571883b16c6008c245da222b6b59ef4ee1e340c9fb435cfb2d5a966ddaf0986b01c7c5f5aff5c4bad64f7e785e2a0ca5b5dafcc8eb9a67cf531cbb4ebef4f3cea7564decf3cbbb6507447ffbd8878677ff9e3f9b9e5a001189aee10fb29c1a602cd67a3dc7c6ebc8ad4a7427c53fb1fe89797e8e015a1064bb6919ffc7ce1706b22d15850a87445ae391501e6e94a39d4308746a12b40ec109f08016d3cad30f099783bd24e191f7884fb3 (by decide +kernel)))
        (merge
         (checked 198438 781 0xdf9f4ad41dbcbbd730a67ddf9fa09f201690c290ec131e0f612ed8edaa63b240f6bb802e9ed2b397cc5e2037ac8301c1797e9f2a98e63a3c0d4a7df25c765255c7891e7fb8b8c0e7627706a2085b0d0a2768a55ed506affd1f842c56766b345f53c6bd0c577d919edcd4d14f3e53941b353fad3abdb8164e5c3e2f2df4fa104dd787f1efa59e679efc9394beab2ad3904c093efca61be44d46cee275f9103b4595321cd67a5aadbd710433c57164864fbe306aa3005471fa69d689d683784b715ac3bb034eb5648539ee4442818883f8caec51179e3ef69656bce1868d4130bf37e64f738f66c2f4e8e5a5a0c644c0d9451326293325863b5b1c2e5ef62f415b925bf7c278993cf4081f5a4ed799ea4dfee31234375cdced8479c3539ee9628113b22e1b12b867f7356a9ef610f70ec330632b0f21463eab1718f7c00101fbcf789b358743b96e5a4fefe1fdfb7b3a68931960cae7ed62e67a78161041725394174e929d2e5627881eaa0ad1f42f28f6ee73e26cc7a3f86ca23b387bfaad9bbe6d1095af383afc0da9ad36c8394b3a8b8f13f21feaad33d40dfd1078079d9a9c0796e08a4018656e174a45cc46fb14198f1d5415675861dc73601df5c4aa7f2deae958ab99e648ffb3a80f7de9aec44ffdf212a7d7e1c69365f1b51c (by decide +kernel))
         (checked 199219 782 0x43f182dbb74d8841b7bf96af2df7d5eea0843ec121df4bb8a93fd3943dcd2e97172b56a3a22e4c24b38497d86eeb846b3a282e934c2ea30bfc2fc9fa3fade58a8de439be1138cda9c13b2d0bd20aac6481f1f440dfe6b0c00a391129403eb2f921afff3d997adcdbad0b8fa54330765b95786db8afea50008d95b0b6667d28c8f581ee53fc7826815b62a6457b70cff35d1c3dfe0c1abce0c32e6c4934ab78e59af4b03eb80649eeece5f97d68862493b323efcdca0f96e63dd6cd1cac41c64c5ad864fc4e88cbe64d5f3c90d2eee43eab7a30f48c24ed61565355fb351c50de381b89c79b1738401a7b2923a2f26f556560ada9164b0e529390cf65516f838ec6b27582928f1c79750795009c61aade84e62a3019a291a6c33d73d2304b6558a1dff059d6ee7eb41798f1167b3b505b05e2694d1c650d552262736e3c56535ee03e69c1807474812f56db82429a006e26f022433b1a7cce408b32963d5d23e63e859fcbd41ca0b698bc1028f35dd04215d85899c4baeef378944511cebebb86a99f16c71e2ab45b82d4785a7780f6afd9e323966261ffb427167b19cb6b3eef0c85099c36f20d8a8e47fa78bf71c1c3ca1a87d5c3f2de742db441e198d6e7e597ca30804a9af960c0aaef78d9fc5e6c83d310d57bc234fa007bc4d4b9a0fcaab85c (by decide +kernel))))))))))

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
  exact hf (filtered a (Nat.zero_le _) (by omega) (ExtraFilter.keep_of hle hr))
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
open Quaternion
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
    (_ha : 0<a) (hb : 0<b)
    (_hs : 3*a^2≤4*K) (_ht : 3*b^2≤4*K)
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
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

def D (x y : ℕ) := x^4+10*y^4
def eligible (p q : ℕ) :=
  q.Prime ∧ q%4=3 ∧ IsSquare (-10:ZMod q) ∧ ¬IsSquare (q:ZMod p)
def small (q x y : ℕ) :=
  x.Coprime y ∧ q ∣ D x y ∧ 0<D x y ∧ D x y<7*q^2 ∧
    (D x y<q^2 ∨ (D x y<2*q^2 ∧ x%2=0) ∨ x%2=1 ∧ y%2=1)

lemma divisor (hc : x.Coprime y) (hl : l.Prime) (hd : l ∣ D x y) :
    IsSquare (-10:ZMod l) := by
  have : Fact l.Prime := ⟨hl⟩
  have he := (ZMod.natCast_eq_zero_iff _ l).mpr hd
  unfold D at he
  push_cast at he
  have hy : (y:ZMod l)≠0 := by
    intro hh
    rw [hh] at he
    simp at he
    have hx := (ZMod.natCast_eq_zero_iff _ l).mp he
    exact hl.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx ((ZMod.natCast_eq_zero_iff _ l).mp hh))
  refine ⟨(x:ZMod l)^2/y^2,?_⟩
  field_simp
  linear_combination -he

lemma no_three (hc : x.Coprime y) : ¬3 ∣ D x y := by
  intro h
  obtain ⟨z,hz⟩ := divisor hc (by decide : Nat.Prime 3) h
  exact (show ∀ z : ZMod 3, (-10:ZMod 3)≠z*z by decide) z hz

lemma residues (x y : ℕ) :
    (x%2=0 → D x y%2=0) ∧ (x%2=1 → y%2=1 → D x y%4=3) := by
  have hf : D x y%4=((x%4)^4+10*(y%4)^4)%4 := by
    unfold D
    simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
  have h₁ := Nat.mod_lt x (by decide : 0<4)
  have h₂ := Nat.mod_lt y (by decide : 0<4)
  generalize hx : x%4=a at *
  generalize hy : y%4=b at *
  interval_cases a <;> interval_cases b <;> norm_num at hf <;> omega
end FourSquareRefinement.TenSieve

namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

lemma mod_product (hq : q%4=3) (hl : l%4=3) (k : ℕ) : q*(l*k)%4=k%4 := by
  rw [← mul_assoc,Nat.mul_mod,Nat.mul_mod q l,hq,hl]
  norm_num

lemma tiny (hq : q%4=3) (hl : l%4=3) (h : small q x y) (he : D x y=q*(l*k)) : l<q := by
  obtain ⟨hc,_,hp,hu,ht⟩ := h
  have hk : 0<k := by rw [he] at hp;exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hp)
  by_contra! hh
  have hm : q^2*k≤D x y := by
    rw [he,← mul_assoc,sq]
    gcongr
  have h₁ : k<7 := by
    by_contra! h'
    nlinarith [Nat.mul_le_mul_left (q^2) h']
  have h₂ : D x y%4=k%4 := he ▸ mod_product hq hl k
  rcases ht with hf|⟨hf,ha⟩|⟨ha,hb⟩
  · nlinarith [Nat.mul_le_mul_left (q^2) hk]
  · have he : k=1 := by
      by_contra h
      nlinarith [Nat.mul_le_mul_left (q^2) (show 2≤k by omega)]
    have := (residues x y).1 ha
    omega
  have := (residues x y).2 ha hb
  have hk' : k=3 := by omega
  apply no_three hc
  rw [he,hk']
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma get_prime [Fact p.Prime] (h : MinimalFailure p m)
    (hq : eligible p q) (hm : 27*q≤ m) (ht : small q x y) :
    ∃ l, l.Prime ∧ l ∣ D x y ∧ l<7*q ∧ ¬IsSquare (l:ZMod p) ∧
      ∃ k : ℕ, D x y=q*(l*k) := by
  have hp := (Fact.out : p.Prime)
  have hh : 7*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨_,⟨n,he⟩,hpos,hu,_⟩ := ht
  have hk : 100*D x y< m^2 := by nlinarith
  have hs : IsSquare (D x y:ZMod p) := by
    unfold D at hk ⊢
    simpa using Oriented.ten_square h hp x y (by exact_mod_cast hk)
  rw [he] at hu hpos hs
  have hq' := hq.1.pos
  have hn : n<7*q := by apply lt_of_mul_lt_mul_left _ hq'.le;nlinarith
  have hn' : 0<n := Nat.pos_of_mul_pos_left hpos
  have hz : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn' (hn.trans hh)
  have hn'' : ¬IsSquare (n:ZMod p) := by
    intro h'
    rw [Nat.cast_mul] at hs
    exact hq.2.2.2 (by simpa [mul_div_cancel_right₀ _ hz] using hs.div h')
  obtain ⟨l,hl,hd,hl'⟩ := Sieve.factor hn''
  refine ⟨l,hl,he ▸ dvd_mul_of_dvd_right hd _,(Nat.le_of_dvd hn' hd).trans_lt hn,hl',?_⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by rw [he,hk]⟩
end FourSquareRefinement.TenSieve

namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

lemma drop (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 27*q≤ m) (ht : small q x y) :
    ∃ l, eligible p l ∧ l<q := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p%8=7 := by have := h.residual.prime_case hp;omega
  have hh : 7*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨l,hl,hd,hl',hs,k,hk⟩ := get_prime h hq hm ht
  by_cases hw : l%4=3
  · exact ⟨l,⟨hl,hw,divisor ht.1 hl hd,hs⟩,tiny hq.2.1 hw ht hk⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨a,ha,hb,hg⟩ := QuarticEdge.by_split ho hh
    (show Sieve.Eligible p l from ⟨hl,ZMod.exists_sq_eq_neg_one_iff.mpr hw,hs⟩) hl'
  have := h.least.least a ha hg
  omega

theorem obstruction (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 27*q≤ m) :
    ∃ l, eligible p l ∧ l≤q ∧ (∀ a, eligible p a → l≤a) ∧ ∀ x y, ¬small l x y := by
  classical
  have hh : ∃ l, eligible p l := ⟨q,hq⟩
  let l := Nat.find hh
  have hl : l≤q := Nat.find_min' hh hq
  have he := Nat.find_spec hh
  refine ⟨l,he,hl,fun _ ha => Nat.find_min' hh ha,?_⟩
  intro x y ht
  obtain ⟨a,ha,hh'⟩ := drop h hp he (by change 27*l≤ m;omega) ht
  exact Nat.find_min hh hh' ha
end FourSquareRefinement.TenSieve

namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

def smooth (q x y a b : ℕ) :=
  x.Coprime y ∧ 0<D x y ∧ D x y<12*q^2 ∧ D x y=q*(a*b) ∧ a<q ∧ b<q

lemma drop_smooth {a b : ℕ} (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 35*q≤ m) (ht : smooth q x y a b) :
    ∃ l, eligible p l ∧ l<q := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p%8=7 := by have := h.residual.prime_case hp;omega
  have hh : 12*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨hc,hpos,hu,he,ha,hb⟩ := ht
  have hk : 100*D x y< m^2 := by nlinarith
  have hs : IsSquare (D x y:ZMod p) := by
    unfold D at hk ⊢
    simpa using Oriented.ten_square h hp x y (by exact_mod_cast hk)
  rw [he] at hu hpos hs
  have hq' := hq.1.pos
  have hn : a*b<12*q := by apply lt_of_mul_lt_mul_left _ hq'.le;nlinarith
  have hn' : 0<a*b := Nat.pos_of_mul_pos_left hpos
  have hz : ((a*b:ℕ):ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn' (hn.trans hh)
  have hn'' : ¬IsSquare ((a*b:ℕ):ZMod p) := by
    intro h'
    rw [Nat.cast_mul] at hs
    exact hq.2.2.2 (by simpa only [mul_div_cancel_right₀ _ hz] using hs.div h')
  obtain ⟨l,hl,hd,hn'⟩ := Sieve.factor hn''
  have hl' : l<q := by
    rcases hl.dvd_mul.mp hd with hd|hd
    · exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hpos)) hd).trans_lt ha
    exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hpos)) hd).trans_lt hb
  by_cases hw : l%4=3
  · exact ⟨l,⟨hl,hw,divisor hc hl (he ▸ dvd_mul_of_dvd_right hd _),hn'⟩,hl'⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨r,hr,ht,hg⟩ := QuarticEdge.by_split ho (show 7*q<p by omega)
    (show Sieve.Eligible p l from ⟨hl,ZMod.exists_sq_eq_neg_one_iff.mpr hw,hn'⟩) (by omega)
  have := h.least.least r hr hg
  omega
end FourSquareRefinement.TenSieve
open FourSquareRefinement

theorem OMA.solution : type_of% @OMA.S_oeis_a270073.main := by
  intro n
  by_contra hn
  obtain ⟨k,m,hk⟩ := minimalFailure smallGood ⟨n,hn⟩
  obtain ⟨hmiss,hm,hdet⟩ := Oriented.failure hk
  apply hmiss
  by_cases hp : k.Prime
  · have hr := hk.residual.prime_case hp
    have hroot (q : ℕ) := TenSieve.obstruction (q:=q) hk hp
    have hsmooth (q x y a b : ℕ) := TenSieve.drop_smooth (q:=q) (x:=x) (y:=y) (a:=a) (b:=b) hk hp
    have hquartic := Oriented.ten_square hk hp
    have ht := LongSum.fourth hk hp
    have hline (v u w : Point) (c : ℤ) := Ratios.uniform (v:=v) (u:=u) (w:=w) (c:=c) hk hp
    have hc : Oriented.Score k m := hm.resolve_right (by
      rw [hp.minFac_eq];have := hk.small;omega)
  · have hf := hk.residual.sf
    have hl := hk.lower
    have ht := hk.first
    have hconj (x y : ℤ) := Oriented.ten_bound (x:=x) (y:=y) hk.least (show 0<k by have := hk.large;omega)
