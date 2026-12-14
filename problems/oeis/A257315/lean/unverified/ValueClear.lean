import ValueFamily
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

lemma ValueFamily.smooth (h : ValueFamily l A b S X₂ Y₂) (hi : i ∈ S)
    (hp : p.Prime) (hd : p ∣ X₂ i)
    (hc : (p*c-32).Prime) (hle : p*c ≤ Y₂ i)
    (hs : ∀ q : ℕ, q.Prime → q ∣ c → q ≤ A^l) : ¬Small A (p*c) := by
  intro hm
  obtain ⟨_,_,_,q,hq,_,hdq,_,hg,_⟩ := h.charge hi hp hd hc hle hm
  exact hg.not_ge (hs q hq hdq)

lemma ValueFamily.short (h : ValueFamily l A b S X₂ Y₂) (hi : i ∈ S)
    (hp : p.Prime) (hd : p ∣ X₂ i)
    (hc : (p*c-32).Prime) (hle : p*c ≤ Y₂ i) (hsm : c ≤ A^l) :
    ¬Small A (p*c) := by
  have hc' : 0 < c := Nat.pos_of_mul_pos_left (by have := hc.two_le; omega : 0 < p*c)
  exact h.smooth hi hp hd hc hle fun _ _ hq => (Nat.le_of_dvd hc' hq).trans hsm

lemma ValueFamily.clear (h : ValueFamily l A b S X₂ Y₂) (hi : i ∈ S)
    (hp : p.Prime) (hd : p ∣ X₂ i) : ClearTo A p (min (Y₂ i) (p*A^l)) := by
  rintro z hz ⟨c,hc⟩ hle
  rw [hc] at hle ⊢
  exact h.short hi hp hd (by rw [← hc,Nat.add_sub_cancel]; exact hz)
    (le_min_iff.mp hle).1 (Nat.le_of_mul_le_mul_left (le_min_iff.mp hle).2 hp.pos)

lemma ValueDatum.factor (h : ValueDatum l A b x y)
    (hp : p.Prime) (hd : p ∣ x) (hn : x ≠ p) : p*A^l < x := by
  obtain ⟨c,rfl⟩ := hd
  have hc := h.first.two_le
  have hg : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < p*c)
  have hnc : c ≠ 1 := by intro he; exact hn (by rw [he,mul_one])
  have hh := (h.all c.minFac (Nat.minFac_prime hnc)
    ((Nat.minFac_dvd _).trans (dvd_mul_left _ _))).1
  exact Nat.mul_lt_mul_of_pos_left (hh.trans_le (Nat.minFac_le hg)) hp.pos

lemma ValueFamily.above (h : ValueFamily l A b S X₂ Y₂) (hl : 2 ≤ l)
    (hi : i ∈ S) (hp : p.Prime) (hd : p ∣ X₂ i) : p*A < Y₂ i := by
  have hf := h.data i hi
  have hxy := hf.low.trans_lt hf.high
  have ha := Nat.le_self_pow (by omega : l ≠ 0) A
  by_cases hx : X₂ i = p
  · obtain ⟨q,hq,hqx,hqy⟩ := hf.shared
    rw [hx] at hqx hxy
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqx
    obtain ⟨c,hc⟩ := hqy
    rw [hc] at hxy ⊢
    have hgt : 1 < c := Nat.lt_of_mul_lt_mul_left
      (show q*1 < q*c by rwa [mul_one])
    apply Nat.mul_lt_mul_of_pos_left _ hq.pos
    by_contra! hle
    exact h.short hi hq hd (by rw [← hc]; exact hf.second) hc.ge (hle.trans ha)
      ⟨c.minFac,Nat.minFac_prime (by omega),(Nat.minFac_le (by omega)).trans hle,
        (Nat.minFac_dvd _).trans (dvd_mul_left _ _)⟩
  exact (Nat.mul_le_mul_left p ha).trans_lt ((hf.factor hp hd hx).trans hxy)

lemma ValueFamily.barren (h : ValueFamily l A b S X₂ Y₂) (hl : 2 ≤ l)
    (hi : i ∈ S) (hp : p.Prime) (hd : p ∣ X₂ i) (hc : 2 ≤ c) (hpr : (p*c-32).Prime) :
    A < c := by
  by_contra! hle
  exact h.short hi hp hd hpr ((Nat.mul_le_mul_left _ hle).trans (h.above hl hi hp hd).le)
    (hle.trans (Nat.le_self_pow (by omega) _))
    ⟨c.minFac,Nat.minFac_prime (by omega),(Nat.minFac_le (by omega)).trans hle,
      (Nat.minFac_dvd _).trans (dvd_mul_left _ _)⟩
#print axioms ValueFamily.barren

def FamilyLeast (S : Finset ℕ) (X : ℕ → ℕ) (i p : ℕ) : Prop :=
  i ∈ S ∧ (X i).minFac = p ∧ ∀ j ∈ S, p ≤ (X j).minFac

lemma ValueFamily.least (h : ValueFamily l A b S X₂ Y₂) :
    ∃ i p, FamilyLeast S X₂ i p := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S (fun i => (X₂ i).minFac) h.many.nonempty
  exact ⟨i,_,hi,rfl,hm⟩

lemma ValueFamily.greater (h : ValueFamily l A b S X₂ Y₂)
    (hl : FamilyLeast S X₂ i p)
    (hc : (p*c-32).Prime) (hle : p*c ≤ Y₂ i) (hm : Small A (p*c)) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ c ∧ p*c ≤ q^l := by
  obtain ⟨hi,rfl,hmin⟩ := hl
  have hx := (h.data i hi).first.two_le
  obtain ⟨j,hj,_,q,hq,hqj,hd,hne,_,_,hb⟩ :=
    h.charge hi (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) hc hle hm
  exact ⟨q,hq,((hmin j hj).trans (Nat.minFac_le_of_dvd hq.two_le hqj)).lt_of_ne
    hne.symm,hd,hb⟩

lemma ValueFamily.square (h : ValueFamily l A b S X₂ Y₂)
    (hl : FamilyLeast S X₂ i p) : ClearTo A p (min (Y₂ i) (p^2)) := by
  have hx := (h.data i hl.1).first.two_le
  have hp : p.Prime := hl.2.1 ▸ Nat.minFac_prime (by omega : X₂ i ≠ 1)
  rintro z hz ⟨c,hc⟩ hle hm
  rw [hc] at hle hm
  obtain ⟨q,_,hg,hd,_⟩ := h.greater hl (by rw [← hc,Nat.add_sub_cancel]; exact hz)
    (le_min_iff.mp hle).1 hm
  have hbc := (le_min_iff.mp hle).2
  rw [sq] at hbc
  have hc' : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < p*c)
  exact hg.not_ge ((Nat.le_of_dvd hc' hd).trans (Nat.le_of_mul_le_mul_left hbc hp.pos))

lemma ValueFamily.least_short (h : ValueFamily l A b S X₂ Y₂)
    (hl : 2 ≤ l) (hmin : FamilyLeast S X₂ i p)
    (hc : 2 ≤ c) (hpr : (p*c-32).Prime) :
    p < c^(l^2) ∧ (¬(X₂ i).Prime → p^2 < c^(l^2)) := by
  obtain ⟨hi,rfl,_⟩ := hmin
  have hh := h.data _ hi
  have hg := hh.first.two_le
  have ha := h.barren hl hi (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) hc hpr
  have hb := hh.low.trans_lt (Nat.pow_lt_pow_left
    (Nat.pow_lt_pow_left ha (by omega : l ≠ 0)) (by omega : l ≠ 0))
  rw [← pow_mul,← sq] at hb
  exact ⟨(Nat.minFac_le (by omega)).trans_lt hb,
    fun hn => (Nat.minFac_sq_le_self (by omega : 0 < X₂ i) hn).trans_lt hb⟩
#print axioms ValueFamily.least_short
#print axioms ValueFamily.square
