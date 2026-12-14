import HoleCut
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

structure AboveGap (U i : ℕ) : Prop where
  time : 2 ≤ i
  low : joint i ≤ U
  high : U < joint (i+1)

structure FirstGap (U i : ℕ) : Prop extends AboveGap U i where
  initial : ∀ k ≥ 2, k ≤ i → joint k ≤ U

lemma first_above (hnp : ¬Perm) (ht : 2 ≤ t) (hu : joint t ≤ U) :
    ∃ i ≥ t, AboveGap U i ∧ ∀ k ≥ t, k ≤ i → joint k ≤ U := by
  obtain ⟨N,_,hh⟩ := tail_joint hnp U
  have hex : ∃ i ≥ t, U < joint (i+1) := ⟨max N t,by omega,hh _ (by omega)⟩
  obtain ⟨hi,hg⟩ := Nat.find_spec hex
  have hb (k) (hk : k ≥ t) (hle : k ≤ Nat.find hex) : joint k ≤ U := by
    rcases hk.eq_or_lt with rfl|hlt
    · exact hu
    exact le_of_not_gt fun h => (show k-1 < Nat.find hex by omega).not_ge
      (Nat.find_min' hex ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩)
  exact ⟨_,hi,⟨ht.trans hi,hb _ hi le_rfl,hg⟩,hb⟩

lemma AboveGap.link (h : AboveGap U i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U) :
    JointLink l b X (joint i) (joint (i+1)) (a (i+1)) (a (i+2)) := by
  have hi := h.time
  have h1 := (hr.2.2.1 _ hx).1
  have h2 := (hr.2.2.1 _ (hx.trans h1)).1
  have hp := joint_spec hi
  have hq := joint_spec (Nat.le_succ_of_le hi)
  have hv := (a_odd_and_ge_35 hq.1).2
  have hw := h.high.trans_le (Nat.le_of_dvd (by omega) hq.2.2.1)
  have hh : X^l < joint i := by
    by_contra! hh
    exact hw.not_ge (((hr.2.2.1 _ (hx.trans h1)).2 _ hi _ hp.2.1 hp.2.2.1 hh).trans hu)
  have ht : JHigh (X^l) i := ⟨⟨hi,(h.low.trans_lt h.high).ne⟩,hh,h2.trans_lt (hu.trans_lt h.high)⟩
  exact ht.link hr hx hs hd

lemma FirstGap.entry (h : FirstGap U i) (hr : Regime l B) (hb : B^l ≤ U)
    (hc : LeastMultiplier (joint (i+1)) c) (hc' : c^l ≤ U)
    (hk : 1 ≤ k) (he : a k = joint (i+1)*c) : i+1 < k := by
  have hi := h.time
  have hp := joint_spec (by omega : 2 ≤ i+1)
  have hbig := h.high.trans (hc.strict hp.2.1)
  have h35 := (hr.2.1.trans (hr.2.2.1 B le_rfl).1).trans hb
  have h3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  have hj := joint_spec (by omega : 2 ≤ k-1)
  have hd := hj.2.2.2
  rw [Nat.sub_add_cancel hk,he] at hd
  rcases hj.2.1.dvd_mul.mp hd with hd|hd
  · have hh := (Nat.prime_dvd_prime_iff_eq hj.2.1 hp.2.1).mp hd
    by_contra! hle
    exact h.high.not_ge (hh ▸ h.initial (k-1) hj.1 (by omega))
  have hh := hr.at_divisor hj.1 hj.2.1.two_le hj.2.2.1
  rw [Nat.sub_add_cancel hk,he] at hh
  have hle := Nat.le_of_dvd (by have := hc.1; omega : 0 < c) hd
  rcases le_total B (joint (k-1)) with ha|ha
  · rw [max_eq_right ha] at hh
    exact (hbig.not_ge (hh.trans ((Nat.pow_le_pow_left hle l).trans hc'))).elim
  rw [max_eq_left ha] at hh
  exact (hbig.not_ge (hh.trans hb)).elim
#print axioms FirstGap.entry

lemma FirstGap.return_low (h : FirstGap U i) (hr : Regime l B) (hb : B^l ≤ U)
    (hc : LeastMultiplier (joint (i+1)) c) (hc' : c^l ≤ U) :
    ∃ u, i+1 < u ∧ (a (i+2) = joint (i+1) ∨ a (i+2) = joint (i+1)*c) ∧
      a u = joint (i+1)*c ∧ joint u ≤ U := by
  have hi := h.time
  have hp := joint_spec (by omega : 2 ≤ i+1)
  obtain ⟨u,ha⟩ := after_exists (joint (i+1)) (i+1)
  obtain ⟨k,hk,hku,he⟩ := hp.after_use ha hc
  have hlt := h.entry hr hb hc hc' hk he
  have he' : a (i+2) = joint (i+1) ∨ a (i+2) = joint (i+1)*c := by
    rcases ha with ⟨ha,_⟩|⟨_,ha⟩
    · exact .inr (by rwa [show i+2 = k by omega])
    exact .inl ha
  have h1 := joint_spec (by omega : 2 ≤ k)
  have h2 := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  have hh := hr.at_divisor h1.1 hc.1 (by rw [he]; exact dvd_mul_left _ _ : c ∣ a k)
  refine ⟨k,hlt,he',he,(Nat.le_of_dvd (by omega) h1.2.2.2).trans (hh.trans ?_)⟩
  rcases le_total B c with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]
#print axioms FirstGap.return_low
