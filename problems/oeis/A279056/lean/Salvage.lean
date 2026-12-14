import Mathlib

namespace CubicRepresentation

def Represents (n : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
    IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

lemma quartic {a c : ℕ} (ha : 0 < a) (hc : c = 1 ∨ c = 2) (b t : ℕ) :
    Represents (a^2 + b^2 + c*t^4) := by
  rcases hc with rfl | rfl
  · exact ⟨a,t^2,b,0,ha,by ring,(t : ℤ)^3,by push_cast; ring⟩
  · exact ⟨a,t^2,b,t^2,ha,by ring,(t : ℤ)*(2*b-t^2),by push_cast; ring⟩

lemma equal_pair {a : ℕ} (ha : 0 < a) (b t : ℕ) :
    Represents (a^2 + 2*b^2 + t^4) := by
  exact ⟨a,t^2,b,b,ha,by ring,(t : ℤ)^3,by push_cast; ring⟩

lemma difference {a : ℕ} (ha : 0 < a) (b t : ℕ) :
    Represents (a^2 + t^4 + (b+t^2)^2 + b^2) := by
  exact ⟨a,t^2,b+t^2,b,ha,by ring,(t : ℤ)*(2*b+t^2),by push_cast; ring⟩

lemma digit {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (k : ℤ) :
    ∃ d : ℕ, (p : ℤ) ∣ k - ↑(u*d) := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (u : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff u p).mp hu
  refine ⟨((k : ZMod p) / u).val, ?_⟩
  rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ h]

lemma lift_square {p a B n g q u : ℕ} (hp : p.Prime)
    (ha : 2*a = g*u) (hu : ¬ p ∣ u) (hq : g*p ∣ q)
    (h : a^2+B ≡ n [MOD g*q]) (k : ℕ) :
    ∃ x : ℕ, x^2+B ≡ n [MOD g*q*p^k] := by
  induction k generalizing a q u with
  | zero => simpa using (show ∃ x : ℕ, x^2+B ≡ n [MOD g*q] from ⟨a,h⟩)
  | succ k ih =>
    obtain ⟨s, rfl⟩ := hq
    obtain ⟨v, hv⟩ := h.dvd
    obtain ⟨d, r, hr⟩ := digit hp hu v
    rw [pow_succ', ← mul_assoc, mul_assoc g (g*p*s) p]
    apply ih (a := a+g*p*s*d) (u := p*(2*s*d)+u)
    · linear_combination ha
    · have he : p*(2*s*d)+u ≡ u [MOD p] := Nat.ModEq.modulus_mul_add
      exact mt (he.dvd_iff (dvd_refl p)).mp hu
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · apply Nat.modEq_of_dvd
      refine ⟨r - s*d^2, ?_⟩
      zify at ha
      push_cast at hv hr ⊢
      linear_combination hv + (g^2*p*s)*hr - (g*p*s*d)*ha

def LocalForm (n c m : ℕ) : Prop :=
  ∃ a b t : ℕ, a^2 + (b^2 + c*t^4) ≡ n [MOD m]

lemma seed_two (n : ℕ) (hn : ¬ 16 ∣ n) :
    ∃ c a b t g u : ℕ, (c=1 ∨ c=2) ∧ 2*a=g*u ∧ ¬ 2 ∣ u ∧
      g*2 ∣ 32/g ∧ g*(32/g)=32 ∧ a^2+(b^2+c*t^4) ≡ n [MOD 32] := by
  suffices h : ∃ c a b t g u : ℕ, (c=1 ∨ c=2) ∧ 2*a=g*u ∧ ¬ 2 ∣ u ∧
      g*2 ∣ 32/g ∧ g*(32/g)=32 ∧ a^2+(b^2+c*t^4) ≡ n%32 [MOD 32] by
    obtain ⟨c,a,b,t,g,u,hc,ha,hu,hq,hg,he⟩ := h
    exact ⟨c,a,b,t,g,u,hc,ha,hu,hq,hg,he.trans (Nat.mod_modEq _ _)⟩
  have hlt := Nat.mod_lt n (by decide : 0 < 32)
  interval_cases h : n % 32
  · omega
  · exact ⟨1,1,0,0,2,1,by decide⟩
  · exact ⟨1,1,1,0,2,1,by decide⟩
  · exact ⟨1,1,1,1,2,1,by decide⟩
  · exact ⟨1,2,0,0,4,1,by decide⟩
  · exact ⟨1,1,2,0,2,1,by decide⟩
  · exact ⟨1,1,2,1,2,1,by decide⟩
  · exact ⟨2,1,2,1,2,1,by decide⟩
  · exact ⟨1,2,2,0,4,1,by decide⟩
  · exact ⟨1,3,0,0,2,3,by decide⟩
  · exact ⟨1,1,3,0,2,1,by decide⟩
  · exact ⟨1,1,3,1,2,1,by decide⟩
  · exact ⟨2,1,3,1,2,1,by decide⟩
  · exact ⟨1,2,3,0,4,1,by decide⟩
  · exact ⟨1,2,3,1,4,1,by decide⟩
  · exact ⟨2,2,3,1,4,1,by decide⟩
  · omega
  · exact ⟨1,1,4,0,2,1,by decide⟩
  · exact ⟨1,1,7,0,2,1,by decide⟩
  · exact ⟨1,1,7,1,2,1,by decide⟩
  · exact ⟨1,2,4,0,4,1,by decide⟩
  · exact ⟨1,2,7,0,4,1,by decide⟩
  · exact ⟨1,2,7,1,4,1,by decide⟩
  · exact ⟨2,2,7,1,4,1,by decide⟩
  · exact ⟨1,2,2,2,4,1,by decide⟩
  · exact ⟨1,3,4,0,2,3,by decide⟩
  · exact ⟨1,1,5,0,2,1,by decide⟩
  · exact ⟨1,1,5,1,2,1,by decide⟩
  · exact ⟨2,1,5,1,2,1,by decide⟩
  · exact ⟨1,2,5,0,4,1,by decide⟩
  · exact ⟨1,2,5,1,4,1,by decide⟩
  · exact ⟨2,2,5,1,4,1,by decide⟩

lemma local_two (n : ℕ) (hn : ¬ 16 ∣ n) :
    ∃ c : ℕ, (c=1 ∨ c=2) ∧ ∀ k : ℕ, LocalForm n c (2^k) := by
  obtain ⟨c,a,b,t,g,u,hc,ha,hu,hq,hg,he⟩ := seed_two n hn
  refine ⟨c,hc,fun k => ?_⟩
  obtain ⟨x,hx⟩ := lift_square Nat.prime_two ha hu hq (by rw [hg]; exact he :
      a^2 + (b^2+c*t^4) ≡ n [MOD g*(32/g)]) k
  exact ⟨x,b,t,hx.of_dvd (dvd_mul_left _ _)⟩

lemma seed_odd (n c p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hc : c=1 ∨ c=2) :
    ∃ a b t : ℕ, ¬ p ∣ a ∧ a^2 + (b^2 + c*t^4) ≡ n [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : ∃ t : ℕ, (n : ZMod p) - c * (t : ZMod p)^4 ≠ 0 := by
    by_cases h : (n : ZMod p) = 0
    · have hcp : (c : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        have := hp.two_le
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact ⟨1,by simp [h,hcp]⟩
    · exact ⟨0, by simpa⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨a,b,he⟩ := ZMod.sq_add_sq p ((n : ZMod p) - c * (t : ZMod p)^4)
  suffices h : ∃ x y : ZMod p, x ≠ 0 ∧ x^2+y^2 = (n : ZMod p) - c * (t : ZMod p)^4 by
    obtain ⟨x,y,hx,hy⟩ := h
    refine ⟨x.val,y.val,t,?_,?_⟩
    · rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← add_assoc,hy,sub_add_cancel]
  by_cases h : a = 0
  · refine ⟨b,a,?_,by rw [add_comm, he]⟩
    intro hb
    apply ht
    rw [← he,h,hb]
    simp
  · exact ⟨a,b,h,he⟩

lemma local_odd (n c p k : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hc : c=1 ∨ c=2) :
    LocalForm n c (p^k) := by
  obtain ⟨a,b,t,ha,he⟩ := seed_odd n c p hp h2 hc
  have h : ¬ p ∣ 2*a := by
    rw [hp.dvd_mul, Nat.dvd_prime Nat.prime_two]
    simp [ha,h2,hp.ne_one]
  obtain ⟨x,hx⟩ := lift_square (g:=1) (q:=p) hp (one_mul _).symm h
    (by simp) (by simpa using he : a^2+(b^2+c*t^4) ≡ n [MOD 1*p]) k
  exact ⟨x,b,t,hx.of_dvd (dvd_mul_left _ _)⟩

lemma local_mul {n c u v : ℕ} (h : u.Coprime v) (hu : LocalForm n c u)
    (hv : LocalForm n c v) : LocalForm n c (u*v) := by
  obtain ⟨a,b,t,ha⟩ := hu
  obtain ⟨d,e,f,hd⟩ := hv
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder h a d
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder h b e
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder h t f
  exact ⟨x,y,z,(Nat.modEq_and_modEq_iff_modEq_mul h).mp
    ⟨((hx.pow 2).add ((hy.pow 2).add ((hz.pow 4).mul_left c))).trans ha,
     ((hx'.pow 2).add ((hy'.pow 2).add ((hz'.pow 4).mul_left c))).trans hd⟩⟩

lemma local_all (n : ℕ) :
    ∃ c : ℕ, (c=1 ∨ c=2) ∧ ∀ m : ℕ, 0 < m → LocalForm n c m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨1,Or.inl rfl,fun m _ => ⟨0,0,0,by simp [Nat.ModEq]⟩⟩
    by_cases h16 : 16 ∣ n
    · obtain ⟨r,rfl⟩ := h16
      obtain ⟨c,hc,hr⟩ := ih r (by omega)
      refine ⟨c,hc,fun m hm => ?_⟩
      obtain ⟨a,b,t,he⟩ := hr m hm
      refine ⟨4*a,4*b,2*t,?_⟩
      convert he.mul_left 16 using 1
      ring
    obtain ⟨c,hc,ht⟩ := local_two n h16
    refine ⟨c,hc,?_⟩
    intro m
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p k hp =>
      intro _
      by_cases h2 : p = 2
      · subst p
        exact ht k
      exact local_odd n c p k hp h2 hc
    | coprime a b ha hb hab hi hj => exact fun _ => local_mul hab (hi (by omega)) (hj (by omega))

theorem arbitrarily_large (n m B : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, B < N ∧ N ≡ n [MOD m] ∧ Represents N := by
  obtain ⟨c,hc,hl⟩ := local_all n
  obtain ⟨a,b,t,he⟩ := hl m hm
  let w := m*(B+1)+a
  have hw : B < w := by
    unfold w
    nlinarith
  have hh : w ≡ a [MOD m] := Nat.ModEq.modulus_mul_add
  refine ⟨w^2+b^2+c*t^4, ?_, ?_, quartic (by omega) hc b t⟩
  · exact hw.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) w).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · rw [add_assoc]
    exact ((hh.pow 2).add_right _).trans he


def TwoForms (n : ℕ) : Prop :=
  ∃ a b t c : ℕ, (c=1 ∨ c=2) ∧ n = a^2+b^2+c*t^4

lemma valuation_criterion {n c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : c*t^4 < n)
    (h : ∀ p ∈ (n-c*t^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-c*t^4))) :
    Represents n := by
  obtain ⟨a,b,he⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have hn : n = a^2+b^2+c*t^4 := by omega
  by_cases ha : a = 0
  · subst a
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hn
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hn; omega)
    simpa [hn] using quartic hb hc 0 t
  · rw [hn]
    exact quartic (Nat.pos_of_ne_zero ha) hc b t

lemma twoForms_descent {n : ℕ} (h : TwoForms (16*n)) : TwoForms n := by
  obtain ⟨a,b,t,c,hc,he⟩ := h
  have ht : t^4%16 = 0 ∨ t^4%16 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt t (by decide : 0 < 16)
    interval_cases t % 16 <;> decide
  have residues (x : ℕ) : x^2%16 = 0 ∨ x^2%16 = 1 ∨ x^2%16 = 4 ∨ x^2%16 = 9 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 16)
    interval_cases x % 16 <;> decide
  have hz : a^2%16 = 0 ∧ b^2%16 = 0 ∧ t^4%16 = 0 := by
    have ha := residues a
    have hb := residues b
    rcases hc with rfl|rfl <;> omega
  have hd (x : ℕ) (hx : x^2%16 = 0) : 4 ∣ x :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (show 4^2 ∣ x^2 from Nat.dvd_of_mod_eq_zero hx)
  have h2 : 2 ∣ t :=
    Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ t^4 by omega)
  obtain ⟨u,rfl⟩ := hd a hz.1
  obtain ⟨v,rfl⟩ := hd b hz.2.1
  obtain ⟨s,rfl⟩ := h2
  exact ⟨u,v,s,c,hc,by nlinarith [he]⟩

lemma not_twoForms_79 : ¬ TwoForms 79 := by
  have test : ∀ a b : Fin 9, ∀ t : Fin 3,
      79 ≠ a.val^2+b.val^2+t.val^4 ∧ 79 ≠ a.val^2+b.val^2+2*t.val^4 := by decide
  rintro ⟨a,b,t,c,hc,he⟩
  have ht : t^4 ≤ 79 := by rcases hc with rfl|rfl <;> omega
  have ha : a < 9 := by nlinarith [show a^2 ≤ 79 by omega]
  have hb : b < 9 := by nlinarith [show b^2 ≤ 79 by omega]
  have ht' : t < 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have h := test ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht'⟩
  dsimp at h
  rcases hc with rfl|rfl <;> omega

theorem quartic_exceptions (k : ℕ) :
    Represents (79*16^k) ∧ ¬ TwoForms (79*16^k) := by
  constructor
  · have h : 79*16^k = 79*(2^k)^4 := by rw [← pow_mul, mul_comm k, pow_mul]; rfl
    rw [h]
    generalize hu : 2^k = u
    have hp : 0 < u := hu ▸ by positivity
    refine ⟨7*u^2,u^2,5*u^2,2*u^2,by positivity,by ring,11*(u:ℤ)^3,?_⟩
    push_cast
    ring
  · induction k with
    | zero => simpa using not_twoForms_79
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ 16]
      exact mt twoForms_descent ih


/-- The middle polynomial in Sun, Refining Lagrange's four-square theorem,
Conjecture 4.10(iii), https://arxiv.org/pdf/1604.06723#page=21. -/
def SunMiddle : Prop :=
  ∀ N : ℤ, 0 < N → ∃ w x y z r : ℤ,
    0 < w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ r ∧
    N = w^2+x^2+y^2+z^2 ∧ x^3+4*y*z*(y-z) = r^2

theorem sun_iff :
    (∀ n : ℕ, 0 < n → ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)) ↔ SunMiddle := by
  constructor
  · intro h N hN
    obtain ⟨w,x,y,z,hw,he,r,hr⟩ := h N.toNat (by omega)
    refine ⟨w,x,y,z,|r|,by omega,by positivity,by positivity,by positivity,abs_nonneg _,?_,?_⟩
    · zify at he
      rwa [Int.toNat_of_nonneg hN.le] at he
    · rw [sq_abs, sq r]
      exact hr
  · intro h n hn
    obtain ⟨w,x,y,z,r,hw,hx,hy,hz,_,he,hr⟩ := h n (by omega)
    refine ⟨w.toNat,x.toNat,y.toNat,z.toNat,by omega,?_,r,?_⟩
    · zify
      simpa only [Int.toNat_of_nonneg hw.le,Int.toNat_of_nonneg hx,
        Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz] using he
    · simpa only [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,
        sq r] using hr

end CubicRepresentation
#print axioms CubicRepresentation.sun_iff
#print axioms CubicRepresentation.arbitrarily_large
#print axioms CubicRepresentation.quartic_exceptions
#print axioms CubicRepresentation.valuation_criterion
#print axioms CubicRepresentation.equal_pair
#print axioms CubicRepresentation.difference
