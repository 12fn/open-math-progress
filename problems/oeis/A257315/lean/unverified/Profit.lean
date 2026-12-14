import RaisedTest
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
variable {w : ℕ → ℝ}

def PrimeOption (l p : ℕ) := (p-32).Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p*c ≤ c^l

open scoped Classical in
noncomputable def floorBonus (l p : ℕ) : ℝ :=
  if PrimeOption l p then bonus l else Real.log 2

noncomputable def profit (l B p Y : ℕ) :=
  height Y - (height p + floorBonus l p) - fullSum l B p Y

def CoversProfit (l B b : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ p, 0 ≤ w p) ∧ ∀ p x Y, RaisedTest l B b p x Y → profit l B p Y ≤ w p

lemma LiftGain.floor_bonus (h : LiftGain l B p i) (hr : Regime l B) :
    height p + floorBonus l p ≤ raised l i := by
  classical
  unfold floorBonus
  split
  · exact h.floor hr
  rename_i hn
  have hx : ¬(a i).Prime := by
    intro hp
    have he := hp.minFac_eq.symm.trans h.factor
    exact hn ⟨by rw [← he]; exact sub_32_mapsTo (show 1 ≤ i by have := h.time; omega),
      fun c hc hpr => h.prime_gap hr hp hc hpr⟩
  have ha := (a_odd_and_ge_35 (by have := h.time; omega : 2 ≤ i)).2
  have hb : p^2 ≤ a i := by rw [← h.factor]; exact Nat.minFac_sq_le_self (by omega) hx
  have hh := height_mono (one_lt_pow₀ h.fact.1.one_lt (by decide : 2 ≠ 0)) hb
  rw [height_power h.fact.1.one_lt (by decide),Nat.cast_ofNat] at hh
  exact hh.trans (raised_bounds hr.1 i).1

lemma LiftGap.surplus (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hs : Sealed b D) (hd : D < p) (hw : CoversProfit l B b w) :
    height (a (j+1)) - raised l i ≤ chargedLoss l p j + w p := by
  have hh := hw.2 _ _ _ (h.test hr hg hs hd)
  unfold profit at hh
  linarith [h.first.floor_bonus hr,h.last.full_charged hr]

lemma cover_group (hr : Regime l B) (hs : ∀ i ∈ S, LiftGain l B p i)
    (hj : j ∈ S) (hm : ∀ i ∈ S, i ≤ j)
    (hg : B^(l^2) < p) (hb : Sealed b D) (hd : D < p) (hw : CoversProfit l B b w) :
    ∑ i ∈ S, riseAmt l i ≤ chargedLoss l p j + w p := by
  have hne : S.Nonempty := ⟨j,hj⟩
  let i := S.min' hne
  have hi : i ∈ S := S.min'_mem _
  have hu (k) (hk : k ∈ S) : height (a (k+1)) ≤ height (a (j+1)) := by
    rcases (hm k hk).eq_or_lt with rfl|hlt
    · exact le_rfl
    exact ((hs k hk).ordered (hs j hj) hr hlt).trans (hs j hj |>.change hr).1.le
  have hh : raised l i ≤ height (a (j+1)) := ((hs i hi).change hr).1.le.trans (hu i hi)
  refine (LiftGain.total hr (fun k hk => ⟨hs k hk,?_,hu k hk⟩) hh).trans ?_
  · rcases (show i ≤ k from S.min'_le k hk).eq_or_lt with he|hlt
    · rw [he]
    exact ((hs i hi).change hr).1.le.trans ((hs i hi).ordered (hs k hk) hr hlt)
  rcases lt_or_ge (chargedLoss l p j) (height (a (j+1)) - raised l i) with ht|ht
  · have h : LiftGap l B p i j := ⟨hs i hi,hs j hj,hm _ hi,((hs j hj).full_charged hr).trans_lt ht,ht⟩
    exact h.surplus hr hg hb hd hw
  linarith [hw.1 p]
#print axioms cover_group

lemma cover_groups (hr : Regime l B) (hs : S ⊆ Finset.range N)
    (hS : ∀ i ∈ S, LiftGain l B (a i).minFac i ∧ B^(l^2) < (a i).minFac ∧
      D < (a i).minFac ∧ (a i).minFac ≤ X)
    (hb : Sealed b D) (hw : CoversProfit l B b w) :
    ∑ i ∈ S, riseAmt l i ≤ ∑ i ∈ Finset.range (N+1), fallAmt l i + ∑ p ∈ Finset.range (X+1), w p := by
  let P (i : ℕ) := (a i).minFac
  let T := S.image P
  have hmax (p : ℕ) (hp : p ∈ T) :
      ∃ j ∈ S, P j = p ∧ ∀ i ∈ S, P i = p → i ≤ j := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hp
    let E := S.filter (fun i => P i = p)
    have hn : E.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (E.max'_mem hn)
    exact ⟨_,hj,hj',fun i hi he => E.le_max' _ (Finset.mem_filter.mpr ⟨hi,he⟩)⟩
  choose! f hf using hmax
  have ha : ∀ p ∈ T, f p < N ∧ LiftGain l B p (f p) := by
    intro p hp
    obtain ⟨hj,hj',_⟩ := hf p hp
    have hh : LiftGain l B (P (f p)) (f p) := (hS _ hj).1
    rw [hj'] at hh
    exact ⟨Finset.mem_range.mp (hs hj),hh⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := P)
    (fun i hi => Finset.mem_image_of_mem P hi) (riseAmt l)]

  have hT : T ⊆ Finset.range (X+1) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hS _ hi).2.2.2)
  refine le_trans ?_ (add_le_add (sum_charged ha)
    (Finset.sum_le_sum_of_subset_of_nonneg hT (f := w) (fun p _ _ => hw.1 p)))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hj,he,hmax⟩ := hf p hp
  have hl : B^(l^2) < p := (hS _ hj).2.1.trans_eq he
  have hd : D < p := (hS _ hj).2.2.1.trans_eq he
  apply cover_group hr _ (Finset.mem_filter.mpr ⟨hj,he⟩) _ hl hb hd hw
  · intro i hi
    obtain ⟨hi,he'⟩ := Finset.mem_filter.mp hi
    rw [← he']
    exact (hS _ hi).1
  intro i hi
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hi
  exact hmax i hi hp'
#print axioms cover_groups
