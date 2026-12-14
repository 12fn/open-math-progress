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

lemma castForm {n : ℕ} {a b c u v : ℤ} (h : (n:ℤ) = a*u^2+2*b*u*v+c*v^2) (m : ℕ) :
    (n : ZMod m) = (a:ZMod m)*u^2+2*b*u*v+c*v^2 := by
  have ht := congrArg (fun x : ℤ => (x : ZMod m)) h
  push_cast at ht
  exact ht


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

