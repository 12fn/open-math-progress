import GainBlock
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

lemma PrimeGain.desert (h : PrimeGain p i) (hr : Regime l B)
    (hg : B^l < p) (hc : 2 ≤ c) (hpr : (p*c-32).Prime) : p*c ≤ c^l := by
  obtain ⟨hi,hgain,hp,rfl⟩ := h
  have hl := hr.1
  obtain ⟨d,hd⟩ := (prime_neighbors hi hp).2
  have hlow (v : ℕ) (hv : 2 ≤ v) (hvd : v < d) (hs : (a i*v-32).Prime) :
      a i*v ≤ v^l := by
    obtain ⟨s,_,_,hs',hh,_⟩ := prior_multipliers hr.2.1 hg (hr.past hg)
      (fun n hn => (hr.2.2.1 _ hn).2) hp (by omega : 2 ≤ i) rfl hd hv hvd hs
    exact hh.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs') _)
  rcases lt_or_ge c d with hlt|hge
  · exact hlow c hc hlt hpr
  rcases le_or_gt (a i) d with hle|hlt
  · exact (Nat.mul_le_mul_right c (hle.trans hge)).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hl)
  have hy : a (i+1) < a i^2 := by rw [hd,sq]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
  have hh := (gain_prime hi hgain hp hy).1
  obtain ⟨v,hv⟩ := (prime_neighbors hi hp).1
  rw [hv,hd] at hh
  have hvd := Nat.lt_of_mul_lt_mul_left hh
  have hv' : 2 ≤ v := by
    have hne := a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i)
    have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    by_contra! hn
    interval_cases v
    · simp at hv; omega
    exact hne (by simpa using hv)
  have hs : (a i*v-32).Prime := by
    rw [← hv]
    exact sub_32_mapsTo (show 1 ≤ i-1 by omega)
  have hb := hlow v hv' hvd hs
  rw [show l = l-1+1 by omega,pow_succ] at hb ⊢
  exact Nat.mul_le_mul_right _ ((Nat.le_of_mul_le_mul_right hb (by omega)).trans
    (Nat.pow_le_pow_left (by omega : v ≤ c) _))

lemma Underpaid.weight (h : Underpaid l B p) (hr : Regime l B) (hg : B^l < p) :
    p.Prime ∧ 2 < l ∧ hitTotal l B p < Real.log l - Real.log 2 := by
  obtain ⟨i,j,hi,hj,_,hh⟩ := h
  have hp := hi.spec.1
  have hlo := height_mono (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)) hi.spec.2.2.1
  have hu := hj.power hr hg
  have h2 := hj.1
  have hgt := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
  have hhi := height_mono (by omega : 1 < a (j+1)) hu
  have hl := hr.1
  have hl' := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (hj.spec.2.2.1.trans_lt (hj.spec.2.2.2.1.trans_le hu))
  rw [height_power hp.one_lt (by omega),Nat.cast_ofNat] at hlo
  rw [height_power hp.one_lt (by omega)] at hhi
  exact ⟨hp,hl',by linarith⟩

#print axioms PrimeGain.desert
#print axioms Underpaid.weight

lemma WeightedHit.inequality (h : WeightedHit l p c) (hr : Regime l B)
    (hgt : B^l < p) (hu : Underpaid l B p) : (p*c)^2 < (hitCeiling l B c)^l := by
  obtain ⟨hp,hl,hw⟩ := hu.weight hr hgt
  have hc := h.two
  have hpc : 1 < p*c := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hD : 1 < hitCeiling l B c := (one_lt_pow₀ (by omega : 1 < c)
    (by decide : 2 ≠ 0)).trans_le (le_max_left _ _)
  by_contra! hle
  have hh := height_mono (one_lt_pow₀ hD (by omega : l ≠ 0)) hle
  rw [height_power hD (by omega),height_power hpc (by omega),Nat.cast_ofNat] at hh
  linarith [h.total B]

lemma ceiling_bound (hl : 2 ≤ l) (hc : 2 ≤ c) :
    (hitCeiling l B c)^l ≤ (max B c)^(l^2) := by
  rw [sq l,pow_mul]
  exact Nat.pow_le_pow_left (max_le
    ((Nat.pow_le_pow_right (by omega : 0 < c) hl).trans (Nat.pow_le_pow_left (le_max_right _ _) _))
    (Nat.pow_le_pow_left (max_le_max_left B (Nat.minFac_le (by omega : 0 < c))) l)) _

lemma from_large_hit (hl : 2 ≤ l) (hc : 2 ≤ c) (hh : p*c ≤ c^l) :
    (p*c)^2 ≤ c^(l^2) := by
  rw [sq l,pow_mul]
  exact (Nat.pow_le_pow_left hh 2).trans (Nat.pow_le_pow_right
    (pow_pos (by omega) l) hl)

lemma Underpaid.gap (h : Underpaid l B p) (hr : Regime l B)
    (hg : B^(l^2) < p) (hc : 2 ≤ c) (hpr : (p*c-32).Prime) :
    (p*c)^2 < c^(l^2) := by
  have hB := hr.2.1
  have hgt := (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_self_pow (by decide : 2 ≠ 0) l)).trans_lt hg
  obtain ⟨hp,hl,hw⟩ := h.weight hr hgt
  rcases lt_or_ge (c^l) (p*c) with ht|ht
  · have hcp : c < p := by
      by_contra! hge
      exact ht.not_ge ((Nat.mul_le_mul_right _ hge).trans
        (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hl.le))
    have hh := (WeightedHit.inequality ⟨hc,hcp,hpr,Or.inl ht⟩ hr hgt h).trans_le
      (ceiling_bound hr.1 hc)
    have hp' := (Nat.le_mul_of_pos_right p (by omega : 0 < c)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (p*c))
    rcases le_total B c with hb|hb
    · rwa [max_eq_right hb] at hh
    rw [max_eq_left hb] at hh
    exact (hh.not_ge (hg.le.trans hp')).elim
  rw [sq l,pow_mul]
  exact (Nat.pow_le_pow_left ht 2).trans_lt (Nat.pow_lt_pow_right
    (one_lt_pow₀ (by omega : 1 < c) (by omega : l ≠ 0)) hl)

#print axioms Underpaid.gap

def GainTest (l B p : ℕ) : Prop :=
  p.Prime ∧ (∀ c ≥ 2, (p*c-32).Prime → (p*c)^2 ≤ c^(l^2)) ∧
    (((p-32).Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p*c ≤ c^l) ∨
      (2 < l ∧ hitTotal l B p < Real.log l - Real.log 2 ∧
       ∀ c ≥ 2, (p*c-32).Prime → (p*c)^2 < c^(l^2)))

lemma gain_test (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, GainTest l B p := by
  obtain ⟨p,hm,hg,h⟩ := gain_cases hnp hr (max M (B^(l^2)))
  refine ⟨p,by omega,?_⟩
  rcases h with ⟨i,hi⟩|hu
  · have hh := fun c hc hpr => hi.desert hr hg (c := c) hc hpr
    have he := hi.2.2.2
    refine ⟨he ▸ hi.2.2.1,fun c hc hpr => from_large_hit hr.1 hc (hh c hc hpr),
      Or.inl ⟨?_,hh⟩⟩
    rw [← he]
    exact sub_32_mapsTo (show 1 ≤ i by have := hi.1; omega)
  obtain ⟨hp,hl,hw⟩ := hu.weight hr hg
  have hh := fun c hc hpr => hu.gap hr (by omega) (c := c) hc hpr
  exact ⟨hp,fun c hc hpr => (hh c hc hpr).le,Or.inr ⟨hl,hw,hh⟩⟩

lemma gain_gap (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, p.Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p^2 ≤ c^(l^2-2) := by
  obtain ⟨p,hg,hp,hh,_⟩ := gain_test hnp hr M
  refine ⟨p,hg,hp,fun c hc hpr => ?_⟩
  have h := hh c hc hpr
  have hl := hr.1
  rw [mul_pow,show c^(l^2) = c^(l^2-2)*c^2 by
    rw [← pow_add,Nat.sub_add_cancel (by nlinarith : 2 ≤ l^2)]] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem perm_of_weight (h : ∀ l B : ℕ, 2 ≤ l → 35 ≤ B →
    ∃ M, ∀ p > M, ¬GainTest l B p) : Perm := by
  by_contra hn
  obtain ⟨l,B,hr⟩ := exists_regime hn
  obtain ⟨M,hM⟩ := h l B hr.1 hr.2.1
  obtain ⟨p,hp,hh⟩ := gain_test hn hr M
  exact hM p hp hh
#print axioms gain_gap
#print axioms perm_of_weight
