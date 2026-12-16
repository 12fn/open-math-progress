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

