import Mathlib
namespace FourSquareRefinement

def poly {R : Type*} [CommRing R] (a b e k : R) :=
  a^2+b^2+(e^2*a+2*k*b)^2+k^2*a^2

def Loc (n m : ℕ) : Prop :=
  ∃ a b e k : ZMod m, poly a b e k = n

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

lemma modPrime {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    ∃ a b e : ZMod p, b ≠ 0 ∧ poly a b e 0 = n := by
  by_cases h : n = 0
  · subst n
    by_cases h' : IsSquare (-1 : ZMod p)
    · obtain ⟨b,hb⟩ := h'
      refine ⟨1,b,0,?_,?_⟩
      · rintro rfl
        simp at hb
      · simp [poly,sq,← hb]
    · obtain ⟨b,c,he⟩ := ZMod.sq_add_sq p (-1)
      have hb : b ≠ 0 := by
        rintro rfl
        exact h' ⟨c,by simpa [sq] using he.symm⟩
      rcases sqSign h' c with ⟨e,rfl⟩|⟨e,he'⟩
      · exact ⟨1,b,e,hb,by unfold poly; linear_combination he⟩
      · replace he' : c = -(e*e) := by rw [← he',neg_neg]
        rw [he'] at he
        exact ⟨1,b,e,hb,by unfold poly; linear_combination he⟩
  · obtain ⟨a,b,he⟩ := ZMod.sq_add_sq p n
    by_cases hb : b = 0
    · subst b
      refine ⟨0,a,0,?_,by simpa [poly] using he⟩
      rintro rfl
      exact h (by simpa using he.symm)
    · exact ⟨a,b,0,hb,by simpa [poly] using he⟩


lemma oddLift {p n b : ℤ} (hb : IsCoprime p (2*b)) (h : p ∣ n-b^2) (r : ℕ) :
    ∃ z : ℤ, IsCoprime p (2*z) ∧ p^(r+1) ∣ n-z^2 := by
  induction r with
  | zero => exact ⟨b,hb,by simpa⟩
  | succ r ih =>
    obtain ⟨z,⟨u,v,hu⟩,s,hs⟩ := ih
    refine ⟨z + p^(r+1)*v*s, ⟨u - 2*p^r*v^2*s,v,?_⟩,
      u*s-p^r*(v*s)^2,?_⟩
    · rw [pow_succ]
      linear_combination hu
    · simp only [pow_succ] at hs ⊢
      linear_combination hs - (p^r*p*s)*hu

lemma oddPrimePower {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (r n : ℕ) :
    Loc n (p^r) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,e,hb,he⟩ := modPrime (n : ZMod p)
  let t := (n : ℤ) - (a.val : ℤ)^2 - ((e.val:ℤ)^2*a.val)^2
  have h : (p:ℤ) ∣ t - (b.val:ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold t
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← he]
    unfold poly
    ring
  have hcop : IsCoprime (p:ℤ) (2*b.val) := by
    rw [← ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h₂' : (2 : ZMod p) ≠ 0 := by
      have h' : ¬p ∣ 2 := by
        intro hd
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
        · exact hp.ne_one h
        · exact h₂ h
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h'
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero h₂' hb)
  obtain ⟨z,_,hz⟩ := oddLift hcop h r
  have hv := (pow_dvd_pow (p:ℤ) (Nat.le_succ r)).trans hz
  have hv' : ((p^r:ℕ):ℤ) ∣ (t-z^2:ℤ) := by push_cast; exact hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hv'
  unfold t at hv'
  push_cast at hv'
  refine ⟨a.val,z,e.val,0,?_⟩
  unfold poly
  linear_combination -hv'


lemma twoLift {n C D : ℤ} (hd : ∃ v : ℤ, D = 1+2*v)
    (h : 8 ∣ n-C-D) (r : ℕ) :
    ∃ z : ℤ, (∃ u : ℤ, z = 1+2*u) ∧ 8*2^r ∣ n-C-D*z^2 := by
  obtain ⟨v,rfl⟩ := hd
  induction r with
  | zero => exact ⟨1,⟨0,by ring⟩,by simpa⟩
  | succ r ih =>
    obtain ⟨_,⟨u,rfl⟩,s,hs⟩ := ih
    refine ⟨1+2*u+4*2^r*s,⟨u+2*2^r*s,by ring⟩,
      -s*(u+v+2*u*v+(1+2*v)*2^r*s),?_⟩
    rw [pow_succ]
    linear_combination hs


lemma twoPrimePower {n : ℕ} (hn : ¬4 ∣ n) (r : ℕ) : Loc n (2^r) := by
  have pick : ∃ a e k C D : ℤ, (∃ v : ℤ, D=1+2*v) ∧ 8 ∣ (n:ℤ)-C-D ∧
      ∀ b : ℤ, poly a b e k = C+D*b^2 := by
    rcases (show n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 by omega)
      with h|h|h|h|h|h
    · exact ⟨0,0,0,0,1,⟨0,rfl⟩,by omega,fun b => by unfold poly; ring⟩
    · exact ⟨1,0,0,1,1,⟨0,rfl⟩,by omega,fun b => by unfold poly; ring⟩
    · exact ⟨1,1,0,2,1,⟨0,rfl⟩,by omega,fun b => by unfold poly; ring⟩
    · exact ⟨2,0,0,4,1,⟨0,rfl⟩,by omega,fun b => by unfold poly; ring⟩
    · exact ⟨1,0,2,5,17,⟨8,rfl⟩,by omega,fun b => by unfold poly; ring⟩
    · exact ⟨1,0,1,2,5,⟨2,rfl⟩,by omega,fun b => by unfold poly; ring⟩
  obtain ⟨a,e,k,C,D,hD,h,hf⟩ := pick
  obtain ⟨z,_,hz⟩ := twoLift hD h r
  have hv : ((2^r:ℕ):ℤ) ∣ (n:ℤ) - poly a z e k := by
    rw [hf,← sub_sub]
    push_cast
    exact dvd_trans (dvd_mul_left _ _) hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
  unfold poly at hv
  push_cast at hv
  exact ⟨a,z,e,k,(sub_eq_zero.mp hv).symm⟩


lemma combineLoc {n m l : ℕ} (hc : m.Coprime l) (h : Loc n m) (h' : Loc n l) :
    Loc n (m*l) := by
  obtain ⟨a,b,e,k,he⟩ := h
  obtain ⟨a',b',e',k',he'⟩ := h'
  let f := ZMod.chineseRemainder hc
  refine ⟨f.symm (a,a'), f.symm (b,b'), f.symm (e,e'), f.symm (k,k'),f.injective ?_⟩
  unfold poly
  simp only [map_add,map_pow,map_mul,map_ofNat,map_natCast,RingEquiv.apply_symm_apply]
  exact Prod.ext he he'

lemma localNotFour {n : ℕ} (hn : ¬4 ∣ n) (m : ℕ) (hm : m ≠ 0) : Loc n m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact (hm rfl).elim
  | prime_pow p r hp =>
    by_cases h : p = 2
    · subst p
      exact twoPrimePower hn r
    · exact oddPrimePower hp h r n
  | coprime a b ha hb hc ia ib =>
    exact combineLoc hc (ia (by omega)) (ib (by omega))

lemma everyResidue (n m : ℕ) (hm : m ≠ 0) : Loc n m := by
  obtain ⟨a,s,rfl,ha⟩ := Nat.sq_mul_squarefree n
  have h : ¬4 ∣ a := fun hh => (show ¬IsUnit (2:ℕ) by simp) (ha 2 hh)
  obtain ⟨x,y,e,k,he⟩ := localNotFour h m hm
  refine ⟨s*x,s*y,e,k,?_⟩
  push_cast
  rw [← he]
  unfold poly
  ring


def value (a b e k : ℕ) := a^2+b^2+(e^2*a+2*k*b)^2+k^2*a^2

lemma progression (n m M : ℕ) (hm : m ≠ 0) :
    ∃ a b e k : ℕ, M < value a b e k ∧ value a b e k ≡ n [MOD m] := by
  let : NeZero m := ⟨hm⟩
  obtain ⟨a,b,e,k,he⟩ := everyResidue n m hm
  refine ⟨a.val+m*(M+1),b.val,e.val,k.val,?_,?_⟩
  · have h : M < a.val+m*(M+1) := by
      have := Nat.mul_le_mul_right (M+1) (show 1 ≤ m by omega)
      omega
    unfold value
    nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) (a.val+m*(M+1))]
  · rw [← ZMod.natCast_eq_natCast_iff]
    unfold value
    push_cast
    simpa [poly] using he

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


lemma goodValue (a b e k : ℕ) : Good (value a b e k) := by
  refine ofInt a ((e:ℤ)^2*a+2*k*b) b (-((k:ℤ)*a)) (e*a) (by positivity) ?_ ?_
  · unfold value
    push_cast
    ring
  · ring

theorem unboundedInProgression (n m M : ℕ) (hm : m ≠ 0) :
    ∃ N : ℕ, M < N ∧ N ≡ n [MOD m] ∧ Good N := by
  obtain ⟨a,b,e,k,h,h'⟩ := progression n m M hm
  exact ⟨_,h,h',goodValue a b e k⟩


lemma missesFourteen (a b e k : ℕ) : value a b e k ≠ 14 := by
  intro h
  unfold value at h
  have hb : b ≤ 3 := by nlinarith
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · have h₁ : 4 ∣ 14 - b^2 := by
      refine ⟨(k*b)^2,?_⟩
      have hh : b^2+4*(k*b)^2=14 := by simpa [mul_pow,mul_assoc] using h
      omega
    interval_cases b <;> omega
  have ha' : a ≤ 3 := by nlinarith
  have hk : k ≤ 3 := by
    have := Nat.mul_le_mul_left (k^2) (show 1 ≤ a^2 by nlinarith)
    nlinarith
  have he : e ≤ 1 := by
    have ht : e^2*a+2*k*b ≤ 3 := by nlinarith
    have := Nat.mul_le_mul_left (e^2) ha
    nlinarith
  have hcheck : ∀ a b k : Fin 4, ∀ e : Fin 2, value a b e k ≠ 14 := by decide
  exact hcheck ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ⟨e,by omega⟩ h


lemma evenEntries {a b c d : ℕ} (h : 8 ∣ a^2+b^2+c^2+d^2) : 2 ∣ a ∧ 2 ∣ b := by
  have hs (x : ℕ) : (2 ∣ x ∧ (x^2%8 = 0 ∨ x^2%8 = 4)) ∨ x^2%8 = 1 := by
    rw [Nat.pow_mod]
    have : x%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases hx : x%8 <;> norm_num <;> omega
  have ha := hs a
  have hb := hs b
  have hc := hs c
  have hd := hs d
  omega

lemma scaledMisses (r a b e k : ℕ) : value a b e k ≠ 4^r*14 := by
  induction r generalizing a b with
  | zero => simpa using missesFourteen a b e k
  | succ r ih =>
    intro h
    have h₈ : 8 ∣ value a b e k := ⟨7*4^r,by rw [h]; ring⟩
    unfold value at h₈
    rw [← mul_pow] at h₈
    obtain ⟨⟨a',rfl⟩,⟨b',rfl⟩⟩ := evenEntries h₈
    apply ih a' b'
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      _ = value (2*a') (2*b') e k := by unfold value; ring
      _ = _ := by rw [h]; ring

