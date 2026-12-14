import JointPass
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}

lemma Ramp.larger (w : Ramp joint H₁ C) (o : Outer H₁ F e) : Ramp joint F C := by
  refine ⟨w.low,o.le,w.common,w.escapes,w.initial,?_,w.cross⟩
  intro U hu i hi p hp hd hle
  exact (w.bound _ hu _ hi _ hp hd hle).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (o.larger U)))

lemma SlowJoint.outer (h : SlowJoint) (he : 3 ≤ e) :
    ∃ (H₁ F : ℕ → ℕ) (C : ℕ), Ramp joint F C ∧ Outer H₁ F e := by
  obtain ⟨H₁,C,w,hp⟩ := h e he
  obtain ⟨F,o⟩ := make_outer hp he le_rfl
  exact ⟨H₁,F,C,w.larger o,o⟩

lemma falls_minimum (F : ℕ → ℕ) (M : ℕ) :
    ∃ A ≥ M, ∀ X ≥ A, Nat.card (Falls joint F A) ≤ Nat.card (Falls joint F X) := by
  let Z := {v | ∃ A ≥ M, Nat.card (Falls joint F A) = v}
  obtain ⟨A,hA,he⟩ := Nat.sInf_mem (show Z.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨A,hA,fun X hx => he.le.trans
    (Nat.sInf_le (show Nat.card (Falls joint F X) ∈ Z from ⟨X,hA.trans hx,rfl⟩))⟩

lemma many_falls (hf : ¬RareFalls k) (w : Ramp joint F C) (he : 9*k ≤ e)
    (hp : ∀ U, F U ^ e ≤ U^(e+1)) (K : ℕ) :
    ∃ M, ∀ A ≥ M, K < Nat.card (Falls joint F A) := by
  by_contra! h
  exact hf ⟨e,C,K,F,he,w,hp,h⟩

open scoped Classical in
noncomputable def badPrimes (F : ℕ → ℕ) (A X Y R₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc X Y).filter (fun p : ℕ => p.Prime ∧ Stained joint F A R₁ p)

lemma mem_badPrimes : p ∈ badPrimes F A X Y R₁ ↔
    X < p ∧ p ≤ Y ∧ p.Prime ∧ Stained joint F A R₁ p := by
  simp only [badPrimes,Finset.mem_filter,Finset.mem_Ioc,and_assoc]

lemma Ramp.bad_bound (w : Ramp joint F C) (ha : C ≤ A) (hR : R₁^4 ≤ A^5)
    (hx : A ≤ X) (Y : ℕ) :
    (badPrimes F A X Y R₁).card ≤ 2 * Nat.card (Falls joint F A) := by
  classical
  have hs (p : ℕ) (hp : p ∈ badPrimes F A X Y R₁) := mem_badPrimes.mp hp
  have h := w.stain_bound ha hR _ (fun p hp => show A < p ∧ p.Prime from
    ⟨hx.trans_lt (hs p hp).1,(hs p hp).2.2.1⟩)
  rwa [Finset.filter_true_of_mem (fun p hp => (hs p hp).2.2.2)] at h

lemma bad_split (h : X ≤ U) (h' : U ≤ Y) :
    (badPrimes F A X Y R₁).card =
      (badPrimes F A X U R₁).card + (badPrimes F A U Y R₁).card := by
  have he : badPrimes F A X Y R₁ = badPrimes F A X U R₁ ∪ badPrimes F A U Y R₁ := by
    ext p
    simp only [mem_badPrimes,Finset.mem_union]
    grind
  have hd : Disjoint (badPrimes F A X U R₁) (badPrimes F A U Y R₁) :=
    Finset.disjoint_left.mpr fun p hp hq =>
      (mem_badPrimes.mp hq).1.not_ge (mem_badPrimes.mp hp).2.1
  rw [he,Finset.card_union_of_disjoint hd]

#print axioms bad_split


lemma bad_lower (o : Outer H₁ F e)
    (h : ∀ j < n, K ≤ 2*(badPrimes F A (F^[j+2] A) (F^[j+3] A) R₁).card) :
    n*K ≤ 2*(badPrimes F A (F^[2] A) (F^[n+2] A) R₁).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [bad_split (o.iter (show 2 ≤ n+2 by omega))
      (o.iter (show n+2 ≤ n+1+2 by omega)),Nat.succ_mul,mul_add]
    exact Nat.add_le_add h1 h2

structure SweepBand (F : ℕ → ℕ) (C A X Y R₁ K : ℕ) : Prop where
  base : C^4 ≤ A
  lower : F (F A) ≤ X
  upper : F X = Y
  ceiling : F Y ≤ R₁
  narrow : R₁^4 ≤ A^5
  large : K ≤ Nat.card (Falls joint F X)
  few : 2*(badPrimes F A X Y R₁).card < K

lemma Ramp.five (w : Ramp joint F C) (o : Outer H₁ F e) (ha : C^4 ≤ A)
    (hR : (F^[8] A)^4 ≤ A^5)
    (he : Nat.card (Falls joint F A) = K) (hk : 0 < K)
    (hmin : ∀ V ≥ A, K ≤ Nat.card (Falls joint F V)) :
    ∃ X Y, SweepBand F C A X Y (F^[8] A) K := by
  let Z := F^[8] A
  have hex : ∃ j < 5, 2*(badPrimes F A (F^[j+2] A) (F^[j+3] A) Z).card < K := by
    by_contra! h
    have ht := bad_lower o h
    have hx : A ≤ F^[2] A := o.iter (Nat.zero_le 2)
    have hb := w.bad_bound ((Nat.le_self_pow (by decide) _).trans ha) hR hx (F^[5+2] A)
    unfold Z at ht
    omega
  obtain ⟨j,hj,h⟩ := hex
  refine ⟨F^[j+2] A,F^[j+3] A,ha,o.iter (show 2 ≤ j+2 by omega),?_,?_,hR,
    hmin _ (w.iter_le A _),h⟩
  · exact (Function.iterate_succ_apply' F (j+2) A).symm
  rw [← Function.iterate_succ_apply' F (j+3) A]
  exact o.iter (by omega)

#print axioms Ramp.five

