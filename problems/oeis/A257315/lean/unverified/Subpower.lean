import Positions
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma Few.mul {f g : ℕ → ℕ} (hf : Few f) (hg : Few g) :
    Few (fun X => f X * g X) := by
  apply ((hf.add hg).power (by decide : 1 ≤ 2)).smaller
  intro X _
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)

lemma pos_few (hr : Regime l B) (hd : Few (desertCount l)) : Few (posBudget l) := by
  have hl := hr.1
  have hp : Few (modBudget l) :=
    ((budget_few hr hd).add (Few.const 1)).power (show 1 ≤ l^11 from
      Nat.one_le_pow _ _ (by omega))
  exact hp.add ((Few.const _).mul hp)

def SparseIntervals (W : ℕ) : Prop :=
  ∀ k ≥ 1, ∃ T, ∀ X ≥ T, ∀ S : Finset ℕ,
    (∀ i ∈ S, X < a i ∧ a i ≤ X^W) → S.card^k < X

lemma square_at (h : Regime l B) (ha : B ≤ A)
    (hlo : A^(l^4) ≤ X) (hhi : X ≤ A^(l^5)) (S : Finset ℕ)
    (hs : ∀ i ∈ S, X < a i ∧ a i ≤ X^2) :
    S.card ≤ posBudget l A + posBudget l A := by
  classical
  have hax := hlo
  have hp := h.1
  have hax' := Nat.le_self_pow (by positivity : l^4 ≠ 0) A
  have hA := h.2.1.trans ha
  have hc (j : ℕ) (hj : j ∈ S) :
      CountableAt l A j ∨ (3 ≤ j ∧ CountableAt l A (j-1)) := by
    obtain ⟨h1,h2⟩ := hs j hj
    have h3 : 3 ≤ j := by
      by_contra! hle
      have he : a j ≤ 35 := by
        interval_cases j
        · exact (by decide : 34 ≤ 35)
        · exact (by decide : 34 ≤ 35)
        · exact le_rfl
      omega
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    rcases h.charge_one ha hlo hhi (by omega : 2 ≤ i) h1 h2 with h0 | h0
    · exact Or.inr ⟨h3,h0⟩
    exact Or.inl h0
  let T := (S ∪ S.image (fun i => i-1)).filter (CountableAt l A)
  have ht := h.charges ha T (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hsub : S ⊆ T ∪ T.image Nat.succ := by
    intro j hj
    rcases hc j hj with h1 | ⟨hpos,h1⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hj,h1⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j-1,Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j,hj,rfl⟩),h1⟩,by omega⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ht (Finset.card_image_le.trans ht)))

lemma sparse_square (h : Regime l B) (hd : Few (desertCount l)) : SparseIntervals 2 := by
  classical
  intro k hk
  obtain ⟨D,hD⟩ := ((pos_few h hd).add (pos_few h hd)) k hk
  refine ⟨(max B D)^(l^4),?_⟩
  intro X hx S hs
  have hb : 35 ≤ max B D := h.2.1.trans (le_max_left _ _)
  obtain ⟨A,ha',hax,hlo,hhi⟩ := root_cut h.1 hb (by decide : 1 ≤ 4) hx
  exact ((Nat.pow_le_pow_left (square_at h (by omega) hlo hhi S hs) k).trans_lt
    (hD A (by omega))).trans hax

lemma add_sparse_power (hk : 1 ≤ k) (hx : 2^(2*k) < X)
    (hm : M^(2*k) < X) (hn : N^(2*k) < X) (hs : A ≤ M+N) : A^k < X := by
  have hmax : (max M N)^(2*k) < X := by
    rcases le_total M N with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm k 2,pow_two X]
  apply (Nat.pow_le_pow_left (show A ≤ 2*max M N by omega) _).trans_lt
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_le hx hmax.le (by omega)

lemma SparseIntervals.iter (h : SparseIntervals 2) (m : ℕ) : SparseIntervals (2^m) := by
  classical
  induction m with
  | zero =>
    intro k hk
    refine ⟨1,fun X hX S hs => ?_⟩
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa using (hs i hi).1.trans_le (hs i hi).2
    simpa [he,zero_pow (by omega : k ≠ 0)] using (show 0 < X by omega)
  | succ m ih =>
    intro k hk
    obtain ⟨U,hU⟩ := h (2*k) (by omega)
    obtain ⟨V,hV⟩ := ih ((2*k)*2) (by omega)
    refine ⟨max U (max V (2^(2*k)+1)),fun X hX S hs => ?_⟩
    let P := fun i => a i ≤ X^2
    have hle := hU X (by omega) (S.filter P) (fun i hi =>
      ⟨(hs i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
    have hXX := Nat.le_self_pow (by decide : 2 ≠ 0) X
    have hhi := hV (X^2) (by omega) (S.filter (fun i => ¬P i)) (by
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
      rw [← pow_mul,← pow_succ']
      exact ⟨lt_of_not_ge hn,(hs i hi).2⟩)
    rw [pow_mul _ (2*k),Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)] at hhi
    exact add_sparse_power hk (by omega) hle hhi
      (Finset.card_filter_add_card_filter_not (s := S) P).symm.le

lemma sparse_powers (hr : Regime l B) (hd : Few (desertCount l))
    (W : ℕ) : SparseIntervals W := by
  intro k hk
  obtain ⟨T,hT⟩ := (sparse_square hr hd).iter W k hk
  exact ⟨max T 1,fun X hx S hs => hT X (by omega) S (fun i hi =>
    ⟨(hs i hi).1,(hs i hi).2.trans (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)⟩)⟩

#print axioms sparse_powers
