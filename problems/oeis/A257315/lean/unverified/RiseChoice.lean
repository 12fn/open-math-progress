import RiseDatum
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
variable {w : ℕ → ℕ} {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

structure RiseFamily (l b A V d : ℕ) (w : ℕ → ℕ) (S : Finset ℕ)
    (P Q X Y : ℕ → ℕ) : Prop where
  present : S.Nonempty
  data : ∀ i ∈ S, RiseDatum l b A V w (P i) (Q i) (X i) (Y i)
  triple : ∀ i ∈ S, ∃ t, TripleRise (V^l) (P i) (Q i) (X i) (Y i) t ∧ V < t ∧ Y i ≤ t^l
  order : ∀ i ∈ S, ∀ j ∈ S, i < j → RiseOrder (Q i) (X i) (Y i) (X j) (Y j)
  dirty : ∀ i ∈ S, ¬ClearTo A (P i) (Y i)
  outgoing : ∀ i ∈ S, d*w (P i) < (S.filter fun j => P j = P i).card
  entering : ∀ i ∈ S, d*w (Q i) < (S.filter fun j => Q j = Q i).card
  least : ∀ i ∈ S, d*w (X i).minFac < (S.filter fun j => (X j).minFac = (X i).minFac).card
  factors : ∀ i ∈ S, ∀ s ∈ (X i).primeFactors,
    d*w s < (S.filter fun j => s ∈ (X j).primeFactors).card

def RiseChoice (l b A V d : ℕ) : Prop :=
  (∃ w p q x y, RiseDatum l b A V w p q x y ∧ ClearTo A p y) ∨
    ∃ w S P Q X Y, RiseFamily l b A V d w S P Q X Y

lemma choose_rise (hnp : ¬Perm) (hr : Regime l B)
    (hb : Sealed b D) (ha : B ≤ A) (hd : D ≤ A) (hv : A^l ≤ V)
    (hS : ∀ i ∈ S, FUp (V^l) i)
    (h : (4*(d+1)+1)*(∑ p ∈ Finset.Ioc V (V^l), fFee hnp l (A^l) p) < S.card) :
    RiseChoice l b A V d := by
  have hm i hi := (hS i hi).datum hnp hr hb ha hd hv
  by_cases hc : ∃ i ∈ S, ClearTo A (joint i) (a (i+1))
  · obtain ⟨i,hi,hc⟩ := hc
    exact Or.inl ⟨_,_,_,_,_,hm i hi,hc⟩
  push Not at hc
  have hbv := ha.trans ((hr.2.2.1 _ ha).1.trans hv)
  obtain ⟨E,he,hE,hx,ht⟩ := extra_tags hr hbv hS (fun i hi =>
    (hm i hi).positive (hc i hi)) h
  refine Or.inr ⟨_,E,joint,fun i => joint (i-1),a,fun i => a (i+1),hE,
    fun i hi => hm i (he hi),?_,fun i hi j hj hij =>
    (hS _ (he hi)).ordered (hS _ (he hj)) hij,fun i hi => hc i (he hi),?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨t,ht⟩ := (hx i hi).triple
    exact ⟨t,ht,(hx i hi).extra_dvd hr hbv ht⟩
  · intro i hi
    simpa only [rise_out] using ht i hi (0,joint i) (rise_out.mpr rfl)
  · intro i hi
    simpa only [rise_in] using ht i hi (1,joint (i-1)) (rise_in.mpr rfl)
  · intro i hi
    simpa only [rise_min] using ht i hi (2,(a i).minFac) (rise_min.mpr rfl)
  · intro i hi s hs
    simpa only [rise_fac] using ht i hi (3,s) (rise_fac.mpr hs)

#print axioms choose_rise

def RiseTest (l : ℕ) : Prop :=
  ∀ b d M : ℕ, ∃ A ≥ M, ∃ V ≥ A^l, V ≤ levelF l (A^l) (riseDepth l d) ∧
    RiseChoice l b A V d

lemma rise_test (hnp : ¬Perm) (hr : Regime l B) : RiseTest l := by
  intro b d M
  obtain ⟨D,hb⟩ := seal_exists hnp b
  obtain ⟨A,ha,hm⟩ := fmin_power l (max (max M B) (max D (incoming 3)))
  obtain ⟨V,hv,hv',hc⟩ := cheap_flevel hnp hr.1 (A^l) d
  have hav := (hr.2.2.1 A (by omega)).1.trans hv
  have hin := (show incoming 3 ≤ A by omega).trans (hav.trans (hr.2.2.1 V (by omega)).1)
  obtain ⟨S,hs,hS⟩ := f_up_set hnp hin
  have hh := hm V hav
  exact ⟨A,by omega,V,hv,hv',choose_rise hnp hr hb (by omega) (by omega) hv hS
    (hc.trans_le (by omega))⟩

lemma RiseFamily.many (h : RiseFamily l b A V d w S P₂ Q₂ X₂ Y₂) (hi : i ∈ S) :
    d < (S.filter fun j => P₂ j = P₂ i).card := by
  have hh := (h.data i hi).positive (h.dirty i hi)
  exact (Nat.le_mul_of_pos_right _ hh).trans_lt (h.outgoing i hi)

lemma RiseFamily.high (h : RiseFamily l b A V d w S P₂ Q₂ X₂ Y₂) (hl : 2 ≤ l) (hi : i ∈ S) :
    P₂ i^(2*l) < Y₂ i^(l-1) ∧ (X₂ i).minFac^3 < X₂ i ∧ (X₂ i).minFac^3 < Y₂ i := by
  obtain ⟨t,ht,_,hy⟩ := h.triple i hi
  have hp := (h.data i hi).outPrime
  have hh := ht.cubes hp.two_le
  exact ⟨ht.power hl hp.pos hy,hh.trans_lt ht.prev,hh.trans_lt ht.next⟩

#print axioms rise_test
#print axioms RiseFamily.high
