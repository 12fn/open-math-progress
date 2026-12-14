import ShortArc
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

structure EarlierPair (p c k : ℕ) : Prop where
  time : 3 ≤ k
  value : a k = p*c
  low : a (k+1) < p
  enter : joint (k-1) ∣ c
  leave : joint k ∣ c
  change : joint (k-1) ≠ joint k

lemma earlier_pair (hp : p.Prime) (hg : 35 < p) (hi : a i = p)
    (hk : 1 ≤ k) (hki : k+1 < i) (hc : 2 ≤ c) (he : a k = p*c) :
    EarlierPair p c k := by
  have hbig := lt_mul_of_one_lt_right hp.pos (by omega : 1 < c)
  have hk3 : 3 ≤ k := by
    by_contra! ht
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  have hp' : p ∣ a i := by rw [hi]
  have hpk : p ∣ a k := by rw [he]; exact dvd_mul_right _ _
  have hlow := (later_ge (by omega : 2 ≤ k) (by omega) hp hpk hp').lt_of_ne
    (a_ne_of_lt (by omega : 1 ≤ k+1) hki)
  rw [hi] at hlow
  have hj := joint_spec (by omega : 2 ≤ k-1)
  have hu := joint_spec (by omega : 2 ≤ k)
  have hkm : k-1+1 = k := by omega
  have he1 := hj.2.2.2
  have he2 := hu.2.2.1
  rw [hkm,he] at he1
  rw [he] at he2
  have hn : joint (k-1) ≠ p := by
    intro hh
    have hh' := hj.2.2.1
    rw [hh] at hh'
    have hle := later_ge hj.1 (by omega) hp hh' hp'
    rw [hkm] at hle
    omega
  have hm : joint k ≠ p := by
    intro hh
    have hgt := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
    have hl := Nat.le_of_dvd (by omega : 0 < a (k+1)) hu.2.2.2
    omega
  refine ⟨hk3,he,hlow,(hj.2.1.dvd_mul.mp he1).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq hj.2.1 hp).mp hn),
    (hu.2.1.dvd_mul.mp he2).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq hu.2.1 hp).mp hm),?_⟩
  intro hh
  have hd := hu.2.2.2
  rw [← hh] at hd
  have hle := later_ge hj.1 (by omega) hj.2.1 hj.2.2.1 hd
  rw [hkm] at hle
  omega

def TwoFactors (c : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q*r ∣ c

lemma EarlierPair.factors (h : EarlierPair p c k) : TwoFactors c := by
  have hk := h.time
  have hq := (joint_spec (by omega : 2 ≤ k-1)).2.1
  have hr := (joint_spec (by omega : 2 ≤ k)).2.1
  exact ⟨_,_,hq,hr,h.change,((Nat.coprime_primes hq hr).mpr h.change).mul_dvd_of_dvd_of_dvd
    h.enter h.leave⟩

lemma TwoFactors.not_power (h : TwoFactors c) (hq : q.Prime) (n : ℕ) : c ≠ q^n := by
  rintro rfl
  obtain ⟨s,t,hs,ht,hne,hd⟩ := h
  have he1 := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow
    ((dvd_mul_right s t).trans hd))
  have he2 := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow
    ((dvd_mul_left t s).trans hd))
  exact hne (he1.trans he2.symm)

lemma TwoFactors.not_prime (h : TwoFactors c) : ¬c.Prime :=
  fun hc => h.not_power hc 1 (pow_one _).symm

#print axioms earlier_pair
#print axioms TwoFactors.not_power

lemma earlier_success (hp : p.Prime) (hg : 35 < p) (hi : 2 ≤ i) (hx : a i = p)
    (hy : a (i+1) = p*d) (hc : 2 ≤ c) (hcd : c < d) (hpr : (p*c-32).Prime) :
    a (i-1) = p*c ∨ ∃ k, k+1 < i ∧ EarlierPair p c k := by
  have hm := hpr.two_le
  have he : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ := saturated hi hp (by rw [hx]) hpr (by rw [he]; exact dvd_mul_right _ _)
    (by rw [he,hy]; exact Nat.mul_lt_mul_of_pos_left hcd hp.pos)
  rw [he] at hke
  have hlt := lt_mul_of_one_lt_right hp.pos (by omega : 1 < c)
  have hne : i ≠ k := fun he => hlt.ne (hx.symm.trans ((congrArg a he).trans hke))
  rcases (show k+1 = i ∨ k+1 < i by omega) with hh|hh
  · exact Or.inl (by rwa [show i-1=k by omega])
  exact Or.inr ⟨_,hh,earlier_pair hp hg hx hk hh hc hke⟩

lemma earlier_prime_power (hp : p.Prime) (hg : 35 < p) (hi : 2 ≤ i) (hx : a i = p)
    (hy : a (i+1) = p*d) (hq : q.Prime) (hc : 2 ≤ q^n)
    (hcd : q^n < d) (hpr : (p*q^n-32).Prime) : a (i-1) = p*q^n := by
  rcases earlier_success hp hg hi hx hy hc hcd hpr with he|⟨k,_,h⟩
  · exact he
  exact (h.factors.not_power hq n rfl).elim

structure FirstTwo (p q r : ℕ) : Prop where
  singleton : (p-32).Prime
  common : p.Prime
  entry : q.Prime
  exit : r.Prime
  increasing : q < r
  first : (p*q-32).Prime
  second : (p*r-32).Prime
  only : ∀ c ≥ 2, c ≤ r → (p*c-32).Prime → c = q ∨ c = r

lemma singleton_first_two (hp : p.Prime) (hg : 35 < p) (hi : 2 ≤ i) (hx : a i = p)
    (hw : a (i-1) = p*q) (hy : a (i+1) = p*r)
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hpure : ∀ c ≥ 2, c ≤ r → (p*c-32).Prime → c.Prime) : FirstTwo p q r := by
  refine ⟨?_,hp,hq,hr,hqr,?_,?_,fun c hc hcr hpr => ?_⟩
  · rw [← hx]
    exact sub_32_mapsTo (show 1 ≤ i by omega)
  · rw [← hw]
    exact sub_32_mapsTo (show 1 ≤ i-1 by omega)
  · rw [← hy]
    exact sub_32_mapsTo (show 1 ≤ i+1 by omega)
  refine or_iff_not_imp_right.mpr (fun hn => ?_)
  rcases earlier_success hp hg hi hx hy hc (hcr.lt_of_ne hn) hpr with he|⟨k,_,h⟩
  · exact Nat.eq_of_mul_eq_mul_left hp.pos (he.symm.trans hw)
  exact (h.factors.not_prime (hpure c hc hcr hpr)).elim

#print axioms earlier_prime_power
#print axioms singleton_first_two
