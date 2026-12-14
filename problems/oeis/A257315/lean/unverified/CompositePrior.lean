import NaturalTest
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

lemma cofactor_size (hs : s.Prime) (hsd : s ∣ c) (hc : ¬c.Prime)
    (hc2 : 2 ≤ c) : s*c.minFac ≤ c := by
  obtain ⟨t,rfl⟩ := hsd
  have ht : t ≠ 1 := by intro he; rw [he,mul_one] at hc; exact hc hs
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < s*t)
  exact Nat.mul_le_mul_left s (Nat.minFac_le_of_dvd (by omega : 2 ≤ t) (dvd_mul_left _ _))

lemma LiftGap.prior_power (h : LiftGap l B p i j) (hr : Regime l B) (hg : B^(l^2) < p)
    (hy : a (j+1) < p^2) (hc : 2 ≤ c) (hm : p*c < a (j+1)) (hpr : (p*c-32).Prime)
    (hn : ¬c.Prime) : (p*c)^3 < c^(2*l) := by
  obtain ⟨_,_,he⟩ := h.small_source hr hy
  have ht := h.last.time
  have hp := h.last.fact.1
  have hc' := Nat.lt_of_mul_lt_mul_left ((hm.trans hy).trans_eq (sq p))
  have hh := h.below_power hr hg hy (show LiftBill p (a (j+1)) c from ⟨hc,hc',hpr,hm.le⟩)
  have h1 := hpr.two_le
  have heq : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hkj,hk'⟩ := saturated (by omega : 2 ≤ j) hp h.last.fact.2.1 hpr
    (by rw [heq]; exact dvd_mul_right _ _) (by rwa [heq])
  obtain ⟨s,_,hs,hd,hb,_⟩ := entered_before hr.2.1 h.last.large (hr.past h.last.large)
    (fun n hn => (hr.2.2.1 _ hn).2) hp he hk hkj hc (hk'.trans heq)
  have hpow := Nat.pow_le_pow_left hb 2
  rw [← pow_mul,mul_comm l 2] at hpow
  have hpos := Nat.mul_pos hp.pos (by omega : 0 < c)
  rw [pow_succ]
  exact ((Nat.mul_lt_mul_of_pos_left hh (pow_pos hpos 2)).trans_le
    (Nat.mul_le_mul_right _ hpow)).trans_le
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left (cofactor_size hs hd hn hc) _)

lemma LiftGap.cubic_prior (h : LiftGap 3 B p i j) (hr : Regime 3 B) (hg : B^(3^2) < p)
    (hy : a (j+1) < p^2) (hc : 2 ≤ c) (hm : p*c < a (j+1)) (hpr : (p*c-32).Prime) :
    c.Prime := by
  by_contra hn
  have hh := h.prior_power hr hg hy hc hm hpr hn
  have hlt := Nat.lt_of_mul_lt_mul_left ((hm.trans hy).trans_eq (sq p))
  rw [show c^(2*3) = (c*c)^3 by ring] at hh
  exact hh.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_right c hlt.le) _  )
#print axioms LiftGap.cubic_prior

set_option maxRecDepth 8192 in
lemma first_523 (hc : 2 ≤ c) (hp : (523*c-32).Prime) : 25 ≤ c := by
  by_contra! hn
  interval_cases c <;> norm_num at hp

set_option maxRecDepth 8192 in
lemma candidate_523 : BareTest 3 523 := by
  have h (c : ℕ) (hc : 2 ≤ c) (hp : (523*c-32).Prime) : 523*c ≤ c^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 523 ≤ 25^2).trans
      (Nat.pow_le_pow_left (first_523 hc hp) 2))
  refine ⟨by norm_num,fun c hc hp => from_large_hit (by decide) hc (h c hc hp),
    Or.inr ⟨⟨by norm_num,h⟩,37,by decide,by decide,by norm_num,by norm_num,?_⟩⟩
  intro c hc hle hp
  have h25 := first_523 hc hp
  interval_cases c <;> norm_num at hp <;> norm_num
#print axioms candidate_523

def RefinedTest (l p : ℕ) : Prop :=
  BareTest l p ∧
  ((∀ c ≥ 2, c < p → (p*c-32).Prime → p*c < c.minFac^(l^2)) ∨
    (∃ e ≥ 2, e < p ∧ (p*e-32).Prime ∧ p < e.minFac^l ∧
      ∀ c ≥ 2, c < e → (p*c-32).Prime → ¬c.Prime → (p*c)^3 < c^(2*l)))

lemma LiftGap.refined (h : LiftGap l B p i j) (hr : Regime l B) (hg : B^(l^2) < p)
    (hs : Sealed b D) (hd : D < p) : RefinedTest l p := by
  have ht := h.test hr hg hs hd
  refine ⟨ht.bare,?_⟩
  rcases lt_or_ge (a (j+1)) (p^2) with hy|hy
  · obtain ⟨_,e,he⟩ := h.short_end hr hg hy
    exact .inr ⟨e,he.low,he.high,he.prime,he.power,fun c hc hce hpr hn =>
      h.prior_power hr hg hy hc ((Nat.mul_lt_mul_of_pos_left hce ht.prime.pos).trans_eq
        he.value.symm) hpr hn⟩
  exact .inl fun c hc hlt hpr => (ht.through c hc hlt
    ((Nat.mul_le_mul_left _ hlt.le).trans (by rw [← sq]; exact hy)) hpr).1

theorem refined_test (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, RefinedTest l p := by
  obtain ⟨D,hs⟩ := seal_exists hnp 3
  obtain ⟨p,hp,i,j,h⟩ := lift_gap hnp hr (max M (max D (B^(l^2))))
  exact ⟨p,by omega,h.refined hr (by omega) hs (by omega)⟩

lemma refined_523 : ¬RefinedTest 3 523 := by
  rintro ⟨_,h|⟨e,he,_,hpr,hpow,hh⟩⟩
  · have := h 51 (by decide) (by decide) (by norm_num)
    norm_num at this
  rcases (first_523 he hpr).eq_or_lt with rfl|hlt
  · norm_num at hpow
  have := hh 25 (by decide) hlt (by norm_num) (by norm_num)
  norm_num at this
#print axioms refined_523
#print axioms refined_test
