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

