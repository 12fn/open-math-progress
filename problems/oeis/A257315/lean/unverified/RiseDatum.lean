import RiseTags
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
variable {w : ℕ → ℕ}

structure RiseDatum (l b A V : ℕ) (w : ℕ → ℕ) (p q x y : ℕ) : Prop where
  outPrime : p.Prime
  entPrime : q.Prime
  source : (x-32).Prime
  target : (y-32).Prime
  enter : q ∣ x
  leave : p ∣ x
  next : p ∣ y
  small : x ≤ (V^l)^2
  large : p*V^l < y
  entry : x ≤ q^l
  old : ClearTo b q x
  pay : (smallSet A q x).card ≤ w q
  every : ∀ s : ℕ, s.Prime → s ∣ x → V < s ∧ s ≤ V^l ∧ y ≤ s^l ∧
    ClearTo b s y ∧ (smallSet A s y).card ≤ w s

lemma FUp.datum (h : FUp (V^l) i) (hnp : ¬Perm) (hr : Regime l B)
    (hb : Sealed b D) (ha : B ≤ A) (hd : D ≤ A) (hv : A^l ≤ V) :
    RiseDatum l b A V (fFee hnp l (A^l)) (joint i) (joint (i-1)) (a i) (a (i+1)) := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hq := joint_spec (by omega : 2 ≤ i-1)
  have he : i-1+1 = i := by omega
  have hav := (hr.2.2.1 _ ha).1.trans hv
  have hbv := ha.trans hav
  have hdx := (hd.trans hav).trans_lt (h.own hr hbv).1
  have hx := (a_odd_and_ge_35 hp.1).2
  have hgt := hdx.trans_le (Nat.le_of_dvd (by omega) hp.2.2.1)
  have hh := (h.source hr hbv (entering hi).1 (entering hi).2).1
  have hx' := (a_odd_and_ge_35 hq.1).2
  have hgt' := ((hd.trans hav).trans_lt hh).trans_le
      (Nat.le_of_dvd (by omega) hq.2.2.1)
  refine ⟨hp.2.1,hq.2.1,sub_32_mapsTo (show 1 ≤ i by omega),
    sub_32_mapsTo (show 1 ≤ i+1 by omega),(entering hi).2,hp.2.2.1,hp.2.2.2,
    (incoming_bounds hi).2.2.trans (Nat.pow_le_pow_left h.2.1 2),
    h.depart.2.2,?_,?_,?_,fun s hs hdiv => ?_⟩
  · have hh' := (hr.2.2.1 _ (hbv.trans hh.le)).2 _ hq.1 _ hq.2.1 hq.2.2.1 le_rfl
    rwa [he] at hh'
  · have hh' := hb.2 _ hq.1 hgt' _ hq.2.1 hq.2.2.1
    rwa [he] at hh'
  · have hh' := small_fFee hnp hr ha hq.1 hq.2.1 hq.2.2.1 (hv.trans_lt hh)
    rwa [he] at hh'
  · have hf := h.source hr hbv hs hdiv
    exact ⟨hf.1,hf.2.1,hf.2.2,hb.2 _ hp.1 hgt _ hs hdiv,
      small_fFee hnp hr ha hp.1 hs hdiv (hv.trans_lt hf.1)⟩

#print axioms FUp.datum

lemma RiseDatum.bounds (h : RiseDatum l b A V w p q x y) :
    V < p ∧ p ≤ V^l ∧ V < q ∧ q ≤ V^l ∧ p^2 < y := by
  have hp := h.every _ h.outPrime h.leave
  have hq := h.every _ h.entPrime h.enter
  refine ⟨hp.1,hp.2.1,hq.1,hq.2.1,?_⟩
  rw [sq]
  exact (Nat.mul_le_mul_left p hp.2.1).trans_lt h.large

lemma RiseDatum.positive (h : RiseDatum l b A V w p q x y)
    (hn : ¬ClearTo A p y) : 0 < w p := by
  have hh := (h.every _ h.outPrime h.leave).2.2.2.2
  exact (Nat.pos_of_ne_zero (mt smallSet_empty_iff.mp hn)).trans_le hh

lemma RiseDatum.minimal (h : RiseDatum l b A V w p q x y) :
    V < x.minFac ∧ x.minFac ≤ p ∧ y ≤ x.minFac^l ∧
    ClearTo b x.minFac y ∧ (smallSet A x.minFac y).card ≤ w x.minFac := by
  have hp := h.source.two_le
  have hh := h.every _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  exact ⟨hh.1,Nat.minFac_le_of_dvd h.outPrime.two_le h.leave,hh.2.2⟩

structure RiseOrder (q x y x' y' : ℕ)  : Prop extends JointOrder q x y x' y' where
  xx : x ≠ y'
  yy : y ≠ y'
  yx : y ≠ x'

lemma FUp.ordered (hi : FUp U i) (hj : FUp U j) (hij : i < j) :
    RiseOrder (joint (i-1)) (a i) (a (i+1)) (a j) (a (j+1)) := by
  have hi' := hi.1
  have hj' := hj.1
  have hne : i+1 ≠ j := by
    rintro rfl
    exact hi.2.2.not_ge hj.2.1
  have hh := joint_order (by omega : 2 ≤ i-1) (by omega : i-1 < j-1)
  rw [show i-1+2 = i+1 by omega,show j-1+2 = j+1 by omega,
    show i-1+1 = i by omega,show j-1+1 = j by omega] at hh
  exact ⟨hh,a_ne_of_lt (by omega) (by omega),a_ne_of_lt (by omega) (by omega),
    a_ne_of_lt (by omega) (by omega)⟩

#print axioms FUp.ordered
