import LowInvoice
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma twin_subsets (hnp : ¬Perm) (P T : Finset ℕ) (hdis : Disjoint P T)
    (hP : P.card = M+1) (hT : T.card = capCount R+1)
    (hJ : capCount J ≤ M)
    (hp : ∀ p ∈ P, ¬Unmarked l H p → Owes J p ∧ Owes R p)
    (ht : ∀ p ∈ T, ¬Unmarked l R p → Owes J p) :
    (∃ S : Finset ℕ, S ⊆ P ∧ M+1 ≤ 3*S.card ∧ ∀ p ∈ S, Unmarked l H p) ∨
    (∃ S : Finset ℕ, S ⊆ T ∧ M+1 ≤ 3*S.card ∧ ∀ p ∈ S, Unmarked l R p) := by
  classical
  let P' := P.filter (fun p => ¬Unmarked l H p)
  let T' := T.filter (fun p => ¬Unmarked l R p)
  have hle := owes_count hnp P' (J := R) (fun p h => (hp p
    (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2).2)
  have hle' : (P' ∪ T').card ≤ capCount J := by
    apply owes_count hnp
    intro p h
    rcases Finset.mem_union.mp h with h|h
    · exact (hp p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2).1
    exact ht p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have hd : Disjoint P' T' := hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint hd] at hle'
  unfold P' T' at *
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (Unmarked l H)
  have h2 := Finset.card_filter_add_card_filter_not (s := T) (Unmarked l R)
  by_cases h : M+1 ≤ 3*(P.filter (Unmarked l H)).card
  · exact Or.inl ⟨_,Finset.filter_subset _ _,h,fun _ hs => (Finset.mem_filter.mp hs).2⟩
  exact Or.inr ⟨T.filter (Unmarked l R),Finset.filter_subset _ _,by omega,
    fun _ hs => (Finset.mem_filter.mp hs).2⟩

lemma choose_counted (P : Finset ℕ) (hQ : 0 < K)
    (hm : M+1 ≤ 3*P.card)
    (ht : ∑ p ∈ P, ((paySet H b n p).card - 1) ≤ K*M) :
    ∃ S : Finset ℕ, S ⊆ P ∧ M+1 ≤ 6*S.card ∧
      ∀ p ∈ S, (paySet H b n p).card ≤ 6*K := by
  classical
  let f p := (paySet H b n p).card ≤ 6*K
  let Q := P.filter (fun p => ¬f p)
  have hlt : 6*K*Q.card ≤ K*M := by
    apply le_trans _ ht
    rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show Q ⊆ P from Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _))
    exact Finset.sum_le_sum (fun p hp => Nat.le_sub_one_of_lt
      (lt_of_not_ge (Finset.mem_filter.mp hp).2))
  have hle : 6*Q.card ≤ M := Nat.le_of_mul_le_mul_left (by
    rw [mul_left_comm, ← mul_assoc]; exact hlt) hQ
  have hh := Finset.card_filter_add_card_filter_not (s := P) f
  unfold Q at hle
  exact ⟨P.filter f,Finset.filter_subset _ _,by omega,fun _ h => (Finset.mem_filter.mp h).2⟩


lemma twin_family (hnp : ¬Perm) (hr : Regime l B)
    (h3 : a 3 ≤ D) (hBD : B ≤ D) (hJ : 2*l*lg D ≤ J)
    (ht : HighEnough l B J) (hr' : R = l*J) (hh : H = l*R)
    (hmax : capCount J ≤ capCount H) :
    ∃ U : ℝ, R ≤ U ∧ U ≤ H ∧ ∃ S : Finset ℕ, capCount H+1 ≤ 3*S.card ∧
      ∀ p ∈ S, FromUp l U p ∧ Unmarked l U p := by
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hr.1
  have hle : J ≤ R := by nlinarith [ht.positive]
  have hrh : R ≤ H := by nlinarith [ht.positive]
  have ha : H = l^2*J := by rw [hh,hr',pow_two,mul_assoc]
  have hub : H ≤ l^2*R := by rw [ha]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  obtain ⟨P,hP,hp⟩ := min_up_family hnp hr (ht.up (hle.trans hrh))
  obtain ⟨T,hT,ht'⟩ := min_up_family hnp hr (ht.up hle)
  have hp' (p : ℕ) (hx : p ∈ P) : R < lg p :=
    lt_of_mul_lt_mul_left (hh.ge.trans_lt (hp p hx).lo) (by positivity)
  have ht'' (p : ℕ) (hx : p ∈ T) : J < lg p :=
    lt_of_mul_lt_mul_left (hr'.ge.trans_lt (ht' p hx).lo) (by positivity)
  have hd : Disjoint P T := Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
    (hp' p hp₁).not_ge (ht' p hp₂).hi
  have h₁ (p : ℕ) (hx : p ∈ P) (ho : ¬Unmarked l H p) : Owes J p ∧ Owes R p :=
    ⟨(hp p hx).owes hr h3 hBD hJ (hle.trans_lt (hp' p hx)) ((hp p hx).hi.trans_eq ha) ho,
     (hp p hx).owes hr h3 hBD (hJ.trans hle) (hp' p hx) ((hp p hx).hi.trans hub) ho⟩
  have h₂ (p : ℕ) (hx : p ∈ T) (ho : ¬Unmarked l R p) : Owes J p :=
    (ht' p hx).owes hr h3 hBD hJ (ht'' p hx) (((ht' p hx).hi.trans hrh).trans_eq ha) ho
  rcases twin_subsets hnp P T hd hP hT hmax h₁ h₂ with
    ⟨S,hS,hc,hs⟩|⟨S,hS,hc,hs⟩
  · exact ⟨H,hrh,le_rfl,S,hc,fun p h => ⟨hp p (hS h),hs p h⟩⟩
  exact ⟨R,le_rfl,hrh,S,hc,fun p h => ⟨ht' p (hS h),hs p h⟩⟩

lemma counted_family (hnp : ¬Perm) (hr : Regime l B) (hn : l ≤ n)
    (hs : Sealed b D) (h3 : a 3 ≤ D) (hBD : B^(2*l) ≤ D) (hJ : 2*l*lg D ≤ J)
    (ht : HighEnough l B J) (hh : H = l*(l*J))
    (hmax : ∀ R ≤ H, capCount R ≤ capCount H) :
    ∃ U : ℝ, l*J ≤ U ∧ U ≤ H ∧ ∃ S : Finset ℕ, capCount H+1 ≤ 6*S.card ∧
      ∀ p ∈ S, FromUp l U p ∧ Unmarked l U p ∧
        (paySet U b n p).card ≤ 6*divisions l n := by
  have hl := hr.1
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hle : J ≤ l*J := by nlinarith [ht.positive]
  have hjh : J ≤ H := by nlinarith [ht.positive]
  have hb := (Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans hBD
  obtain ⟨U,hu,hhu,P,hP,hp⟩ := twin_family hnp hr h3 hb hJ ht rfl hh (hmax J hjh)
  have hdu : l*lg D ≤ U := by
    have hlD : 0 ≤ lg D := Real.log_natCast_nonneg _
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hlD]
  have hsum := counted_total hnp hr (ht.positive.trans_le (hle.trans hu)) hn hs hBD hdu h3
    (fun R hR => hmax R (hR.trans hhu)) P (fun _ h => (hp _ h).1)
  obtain ⟨S,hS,hc,hs'⟩ := choose_counted P (divisions_pos hl n) hP hsum
  exact ⟨U,hu,hhu,S,hc,fun p h => ⟨(hp _ (hS h)).1,(hp _ (hS h)).2,hs' p h⟩⟩

#print axioms counted_family

