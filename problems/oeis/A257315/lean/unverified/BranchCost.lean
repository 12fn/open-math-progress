import GainGap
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

def branchPower (l K : ℕ) := l*2*l^(2*K)

lemma branch_le (hl : 2 ≤ l) (K : ℕ) : l ≤ branchPower l K :=
  (show l ≤ l*2 by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < l) (2*K)))

def RootPayment (l K N p : ℕ) : Prop :=
  p.Prime ∧ ∃ k < N, 3 ≤ k ∧ 2*K*lg l ≤ loss k ∧
    ((p ∣ a k ∧ a k < p^2) ∨ joint k = p)

lemma branch_loss (hi : 3 ≤ i) (hc : ¬(a i).Prime) (hy : a (i+1) ≤ c^l)
    (hx : c^(branchPower l K) ≤ a i) : 2*K*lg l ≤ loss i := by
  have hh := (Nat.pow_le_pow_left (Nat.pow_le_pow_left hy 2) (l^(2*K)))
  rw [← pow_mul c,← pow_mul c] at hh
  have hb := deep_loss hi hc (hh.trans hx)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hb
  exact hb

lemma root_by_success (hr : Regime l B) (hi : 2 ≤ i) (hp : p.Prime)
    (hd : p ∣ a i) (hg : B^(branchPower l K) < p)
    (hc : 2 ≤ c) (hpr : (p*c-32).Prime) (hs : c^(branchPower l K) ≤ p)
    (hle : p*c ≤ a (i+1)) (hn : i+1 < N) :
    RootPayment l K N p := by
  have hl := hr.1
  have hb := hr.2.1
  have he := branch_le hl K
  have hp' := (Nat.le_self_pow (by omega : branchPower l K ≠ 0) B).trans_lt hg
  have hc' := (Nat.pow_lt_pow_right (by omega : 1 < c)
    (show 1 < branchPower l K by omega)).trans_le hs
  rw [pow_one] at hc'
  have hm := hpr.two_le
  have hsub : p*c-32+32 = p*c := by omega
  have hk : ∃ k ≥ 1, k ≤ i+1 ∧ a k = p*c := by
    rcases hle.eq_or_lt with hh|hh
    · exact ⟨i+1,by omega,le_rfl,hh.symm⟩
    obtain ⟨k,hk,hki,hke⟩ := saturated hi hp hd hpr
      (by rw [hsub]; exact dvd_mul_right _ _) (by rwa [hsub])
    exact ⟨k,hk,by omega,hke.trans hsub⟩
  obtain ⟨k,hk,hki,hke⟩ := hk
  have hmp : p ≤ p*c := Nat.le_mul_of_pos_right _ (by omega)
  have hk' : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  have hco : ¬(a k).Prime := by rw [hke]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hy := hr.at_divisor (by omega : 2 ≤ k) hc (by rw [hke]; exact dvd_mul_left _ _)
  have hx : (max B c)^(branchPower l K) ≤ a k := by
    rcases le_total B c with h|h
    · rw [max_eq_right h,hke]; exact hs.trans hmp
    rw [max_eq_left h,hke]; exact hg.le.trans hmp
  refine ⟨hp,k,hki.trans_lt hn,hk',branch_loss hk' hco hy hx,Or.inl ?_⟩
  rw [hke,sq]
  exact ⟨dvd_mul_right _ _,Nat.mul_lt_mul_of_pos_left hc' hp.pos⟩

#print axioms root_by_success

lemma root_by_gain (hr : Regime l B) (hi : 3 ≤ i) (hn : i+1 < N)
    (hg : B^(branchPower l K) < joint i) (hgain : 0 < gain i)
    (hnd : ¬Desert (branchPower l K) (joint i)) :
    RootPayment l K N (joint i) := by
  unfold Desert at hnd
  push Not at hnd
  obtain ⟨c,hc,hs,hpr⟩ := hnd
  have he := branch_le hr.1 K
  have hp := joint_spec (by omega : 2 ≤ i)
  have hb := hr.2.1
  have hcl := (Nat.pow_le_pow_right (by omega : 0 < c) he).trans hs
  have hbl := (Nat.pow_le_pow_right (by omega : 0 < B) he).trans_lt hg
  have hlt := (adjusted_bounds hi).1.trans_lt (gain_spec hi hgain).1
  have hgt := (Nat.le_of_dvd (by have := (a_odd_and_ge_35 hp.1).2; omega : 0 < a i)
    hp.2.2.1).trans_lt hlt
  by_cases ha : (a i).Prime
  · have hpg : PrimeGain (joint i) i :=
      ⟨hi,hgain,ha,((Nat.prime_dvd_prime_iff_eq hp.2.1 ha).mp hp.2.2.1).symm⟩
    exact ((lt_mul_of_one_lt_right hp.2.1.pos (by omega : 1 < c)).not_ge
      ((hpg.desert hr hbl hc hpr).trans hcl)).elim
  obtain ⟨v,hv⟩ := hp.2.2.1
  have hv' : 2 ≤ v := by
    have hx := (a_odd_and_ge_35 hp.1).2
    by_contra! ht
    interval_cases v
    · simp at hv; omega
    apply ha; rw [hv,mul_one]; exact hp.2.1
  have hy := hr.at_divisor hp.1 hv' (by rw [hv]; exact dvd_mul_left _ _)
  have hvh : c ≤ v := by
    rcases le_total B v with h|h
    · rw [max_eq_right h] at hy
      exact le_of_not_gt fun hc' => (hcl.trans_lt (hgt.trans_le hy)).not_ge
        (Nat.pow_le_pow_left hc'.le _)
    rw [max_eq_left h] at hy
    omega
  apply root_by_success hr hp.1 hp.2.1 hp.2.2.1 hg hc hpr hs _ hn
  exact (Nat.mul_le_mul_left _ hvh).trans (hv.ge.trans hlt.le)

lemma root_by_drop (hr : Regime l B) (h : JChange i)
    (hb : B ≤ joint (i+1)) (hn : i+1 < N)
    (hgt : joint (i+1)^(branchPower l K) < joint i) :
    RootPayment l K N (joint (i+1)) := by
  have hi := h.1
  have hp := joint_spec hi
  have hq := joint_spec (Nat.le_succ_of_le hi)
  have hx := (a_odd_and_ge_35 hq.1).2
  have hc : ¬(a (i+1)).Prime := by
    intro ha
    exact h.2 (((Nat.prime_dvd_prime_iff_eq hp.2.1 ha).mp hp.2.2.2).trans
      ((Nat.prime_dvd_prime_iff_eq hq.2.1 ha).mp hq.2.2.1).symm)
  have hy := (hr.2.2.1 _ hb).2 _ hq.1 _ hq.2.1 hq.2.2.1 le_rfl
  have hh := hgt.le.trans (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hp.2.2.2)
  exact ⟨hq.2.1,i+1,hn,by omega,branch_loss (by omega : 3 ≤ i+1) hc hy hh,Or.inr rfl⟩
#print axioms root_by_gain
#print axioms root_by_drop
