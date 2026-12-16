import CubeTest
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {b d C U V q c k m A n R : ℕ} {H G : ℕ → ℕ}

lemma Ramp.finite_falls (w : Ramp G H C) (ha : C ≤ A) : Finite (Falls G H A) := by
  obtain ⟨f⟩ := w.falls_injection ha
  exact Finite.of_injective f f.injective

open scoped Classical in
lemma Ramp.stain_bound (w : Ramp G H C) (ha : C ≤ A)
    (hA : R^4 ≤ A^5) (S : Finset ℕ) (hs : ∀ q ∈ S, A < q ∧ q.Prime) :
    (S.filter (Stained G H A R)).card ≤ 2 * Nat.card (Falls G H A) := by
  classical
  let T := S.filter (Stained G H A R)
  have he (x : ↥T) : Stained G H A R x.val := (Finset.mem_filter.mp x.property).2
  unfold Stained at he
  choose j c hj using he
  have hx (x : ↥T) := hs x.val (Finset.mem_filter.mp x.property).1
  let _ := w.finite_falls ha
  let f (x : ↥T) : Bool × Falls G H A :=
    (decide (x.val = G (j x).val),j x)
  have hf : Function.Injective f := by
    intro x y heq
    have hjxy : j x = j y := congrArg Prod.snd heq
    have hd : decide (x.val = G (j x).val) = decide (y.val = G (j y).val) :=
      congrArg Prod.fst heq
    rw [hjxy] at hd
    have hc : x.val*c x = y.val*c y := by
      rw [← (hj x).2,← (hj y).2,hjxy]
    have hs' := w.common _ (j y).property.1
    have hv : a ((j y).val+1) = x.val*c x := by rw [← (hj x).2,hjxy]
    have hlow := w.low
    have hg := (a_odd_and_ge_35 (Nat.le_succ_of_le (j y).property.1)).2
    apply Subtype.ext
    by_cases hxy : x.val = G (j y).val
    · simp [hxy] at hd
      exact hxy.trans hd.symm
    have hy : y.val ≠ G (j y).val := by intro h; simp [hxy,h] at hd
    exact cofactor_single (by omega) hA hs'.2.1 ((w.grows A).trans_lt (j y).property.2.1)
      (hx x).2 (hx y).2 (hx y).1 hxy hy (by rw [← hv]; exact lt_of_lt_of_le (by decide : 0 < 35) hg) (hj x).1 (hv ▸ hs'.2.2.2) hc
  let _ := Fintype.ofFinite (Falls G H A)
  have hbound := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hbound
  rw [Nat.card_eq_fintype_card]
  exact hbound



variable {K p j i X Y Z e : ℕ} {J L₀ : ℕ → ℕ}

def Entire (A X Y R : ℕ) := ∀ p : ℕ, p.Prime → X < p → p ≤ Y →
  ∀ c ≥ 2, c ≤ R → (∃ i ≥ 1, a i = p*c) → A < c ∧ c.Prime

lemma Ramp.entire (w : Ramp G H C) (hd : 1 ≤ d)
    (hp : ∀ U : ℕ, H U ^ d ≤ U^(d+1)) (ha : C^4 ≤ A)
    (hA : R^4 ≤ A^5) (hx : H (H A) ≤ X)
    (hgood : ∀ p : ℕ, X < p → p ≤ Y → p.Prime → ¬Stained G H A R p) :
    Entire A X Y R := by
  rintro p hpr hl hu c h2 hcr ⟨i,hi,he⟩
  by_contra hbad
  have hb := w.low.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha)
  have hgt := ((w.grows A).trans (w.grows _)).trans_lt (hx.trans_lt hl)
  have hle := (Nat.le_mul_of_pos_right p (by omega : 0 < c)).trans_eq he.symm
  have hi3 : 3 ≤ i := by
    by_contra! hlt
    interval_cases i
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have hf := w.composite_fall hd hp ha hA hpr (hx.trans_lt hl)
    (by omega : 2 ≤ j) he h2 hcr hbad
  exact hgood p hl hu hpr ⟨⟨j,by omega,hf⟩,c,hcr,he⟩

lemma Ramp.unstained (w : Ramp G H C) (ha : C ≤ A) (hA : R^4 ≤ A^5)
    (o : Outer L₀ J b) (hU : A ≤ U) (hf : Nat.card (Falls G H A) ≤ K) :
    ∃ j < 2*K+1, ∀ p : ℕ, J^[j] U < p → p ≤ J^[j+1] U → p.Prime → ¬Stained G H A R p := by
  classical
  by_contra! h
  choose! f ht using h
  let S := Finset.range (2*K+1)
  have hlt (i j : ℕ) (hij : i < j) (hj : j ∈ S) : f i < f j := by
    have hj' := Finset.mem_range.mp hj
    exact ((ht i (hij.trans hj')).2.1.trans (o.iter (show i+1 ≤ j from hij))).trans_lt
      (ht j hj').1
  have hi : Set.InjOn f ↑S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((hlt i j h hj).ne he).elim
    · exact h
    exact ((hlt j i h hi).ne he.symm).elim
  have hT (p : ℕ) (hp : p ∈ S.image f) : A < p ∧ p.Prime ∧ Stained G H A R p := by
    obtain ⟨i,hmem,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hl,_,hpr,hst⟩ := ht i (Finset.mem_range.mp hmem)
    exact ⟨hU.trans_lt ((o.iter (Nat.zero_le i)).trans_lt hl),hpr,hst⟩
  have hb := w.stain_bound ha hA (S.image f) (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩)
  rw [Finset.filter_true_of_mem (fun p hp => (hT p hp).2.2),Finset.card_image_of_injOn hi] at hb
  unfold S at hb
  rw [Finset.card_range] at hb
  omega

#print axioms Ramp.unstained

