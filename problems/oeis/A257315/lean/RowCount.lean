import Rows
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

structure RowsAt (H₁ : ℕ → ℕ) (X Y n : ℕ) (S : Finset ℕ)
    (t₁ t₂ : ℕ → ℕ) (marks : ℕ → ℕ → ℕ) : Prop where
  row : ∀ i ∈ S, Row H₁ X Y n (t₁ i) (t₂ i) (marks i)
  sep : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j

lemma SweepBand.rows (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (w' : Ramp joint H₁ B) (hb : B ≤ X) (hY : H₁^[n] X ≤ Y) :
    ∃ S : Finset ℕ, K ≤ S.card ∧ ∃ t₁ t₂ marks, RowsAt H₁ X Y n S t₁ t₂ marks := by
  classical
  obtain ⟨hc,ha,_⟩ := h.ax w
  let _ := w.finite_falls (hc.trans ha)
  let _ := Fintype.ofFinite (Falls joint F X)
  let val : Falls joint F X → ℕ := fun j => j.val
  let S := (Finset.univ : Finset (Falls joint F X)).image val
  have hs : K ≤ S.card := by
    unfold S
    rw [Finset.card_image_of_injective _ (show Function.Injective val from Subtype.val_injective),Finset.card_univ,← Nat.card_eq_fintype_card]
    exact h.large
  have hh (i : ℕ) (hi : i ∈ S) : ∃ t u f,
      joint (i+1) ≤ X ∧ SweepAt X Y i t u ∧ Row H₁ X Y n t u f := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t,u,hsw⟩ := h.sweep w x
    obtain ⟨f,hrow⟩ := hsw.toSweep.row w' hb hY
    exact ⟨t,u,f,x.property.2.2,hsw,hrow⟩
  choose! t₁ t₂ marks hm using hh
  exact ⟨S,hs,t₁,t₂,marks,fun _ hi => (hm _ hi).2.2,
    fun _ hi _ hj hij => (hm _ hi).2.1.separate (hm _ hj).2.1 (hm _ hi).1 hij⟩

lemma RowsAt.distinct (h : RowsAt H₁ X Y n S t₁ t₂ marks) (w : Ramp joint H₁ B)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hk : k < n) (hl : l < n) :
    joint (marks i k+1) ≠ joint (marks j l+1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h.row i hi).distinct (h.row j hj) w (h.sep i hi j hj hlt) hk hl
  exact ((h.row j hj).distinct (h.row i hi) w (h.sep j hj i hi hgt) hl hk).symm

lemma RowsAt.avoid (h : RowsAt H₁ X Y n S t₁ t₂ marks) (w : Ramp joint H₁ B)
    (D : Finset ℕ) : ∃ T : Finset ℕ, S.card ≤ D.card + T.card ∧
      RowsAt H₁ X Y n T t₁ t₂ marks ∧ ∀ i ∈ T, ∀ j < n, joint (marks i j+1) ∉ D := by
  classical
  let Bad (i : ℕ) := ∃ j < n, joint (marks i j+1) ∈ D
  have hh (i : ℕ) (hi : i ∈ S.filter Bad) : ∃ j < n, joint (marks i j+1) ∈ D :=
    (Finset.mem_filter.mp hi).2
  choose! f hf using hh
  have hb : (S.filter Bad).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun i => joint (marks i (f i)+1))
      (fun i hi => (hf i hi).2)
    intro i hi j hj he
    exact Classical.byContradiction fun hne => h.distinct w (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      hne (hf _ hi).1 (hf _ hj).1 he
  refine ⟨S.filter (fun i => ¬Bad i),?_,⟨?_,?_⟩,?_⟩
  · have hh := Finset.card_filter_add_card_filter_not (s := S) Bad
    omega
  · exact fun i hi => h.row i (Finset.mem_filter.mp hi).1
  · exact fun i hi j hj => h.sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
  exact fun i hi j hj hmem => (Finset.mem_filter.mp hi).2 ⟨j,hj,hmem⟩

#print axioms RowsAt.avoid


def AllUsedPure (A R₁ p : ℕ) : Prop :=
  ∀ c ≥ 2, c ≤ R₁ → (∃ i ≥ 1, a i = p*c) → A < c ∧ c.Prime

structure CleanRows (H₁ : ℕ → ℕ) (A X Y R₁ n : ℕ) (S : Finset ℕ)
    (t₁ t₂ : ℕ → ℕ) (marks : ℕ → ℕ → ℕ) : Prop extends RowsAt H₁ X Y n S t₁ t₂ marks where
  simple : ∀ i ∈ S, ∀ j, t₁ i < j → j < t₂ i → SimpleStep A R₁ j
  good : ∀ i ∈ S, ∀ j < n, GoodCenter A R₁ (H₁^[j] X) (t₂ i) (marks i j)
  clean : ∀ i ∈ S, ∀ j < n, AllUsedPure A R₁ (joint (marks i j+1))
  common : ∃ D : Finset ℕ, D.card < S.card ∧
    ∀ p : ℕ, X < p → p ≤ Y → p.Prime → p ∉ D → AllUsedPure A R₁ p

lemma SweepBand.all_pure (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1))
    (hl : X < p) (hu : p ≤ Y) (hpr : p.Prime)
    (hno : p ∉ badPrimes F A X Y R₁) : AllUsedPure A R₁ p := by
  have hv := h.lower.trans (by omega : X ≤ p-1)
  have ht : ¬Stained joint F A R₁ p :=
    fun hs => hno (mem_badPrimes.mpr ⟨hl,hu,hpr,hs⟩)
  exact w.entire he hp h.base h.narrow hv
    (Y := p) (fun q hlo hup _ => by rwa [show q = p by omega]) p hpr (by omega) le_rfl

lemma SweepBand.clean_rows (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1))
    (w' : Ramp joint H₁ B) (hb : B ≤ X) (hY : H₁^[n] X ≤ Y) :
    ∃ S : Finset ℕ, K < 2*S.card ∧ ∃ t₁ t₂ marks, CleanRows H₁ A X Y R₁ n S t₁ t₂ marks := by
  obtain ⟨S,hs,t₁,t₂,marks,hr⟩ := h.rows w w' hb hY
  obtain ⟨T,ht,hrow,hgood⟩ := hr.avoid w' (badPrimes F A X Y R₁)
  have hf := h.few
  have htop (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j < n) :
      joint (marks i j+1) ≤ Y :=
    ((hrow.row i hi).marks j hj).hi.trans ((w'.iter_mono X hj).trans hY)
  refine ⟨T,by omega,t₁,t₂,marks,hrow,?_,?_,?_,badPrimes F A X Y R₁,by omega,?_⟩
  · exact fun i hi _ hj hj' => h.simple w he hp (hrow.row i hi).toSweep hj hj'
  · intro i hi j hj
    exact h.chosen w he hp (hrow.row i hi).toSweep (w'.iter_le X j)
      ((hrow.row i hi).marks j hj).rise (htop i hi j hj) (hgood i hi j hj)
  · intro i hi j hj
    have hm := (hrow.row i hi).marks j hj
    exact h.all_pure w he hp ((w'.iter_le X j).trans_lt hm.lo) (htop i hi j hj)
      (joint_spec (Nat.le_succ_of_le hm.rise.1)).2.1 (hgood i hi j hj)
  exact fun _ hl hu hpr => h.all_pure w he hp hl hu hpr

#print axioms SweepBand.clean_rows

