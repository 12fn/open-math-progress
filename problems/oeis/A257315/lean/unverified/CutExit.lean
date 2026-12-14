import FinalTests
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

def UpCut (U i : ℕ) : Prop :=
  2 ≤ i ∧ joint i ≤ U ∧ U < joint (i+1) ∧ a (i+1) = joint i * joint (i+1)

def LowFirst (U p i : ℕ) : Prop :=
  UpCut U i ∧ joint i = p ∧ ∀ j < i, UpCut U j → joint j ≠ p

def HighLast (U p i : ℕ) : Prop :=
  UpCut U i ∧ joint (i+1) = p ∧ ∀ j > i, UpCut U j → joint (j+1) ≠ p

def OnceCut (U p i : ℕ) : Prop := LowFirst U p i ∨ HighLast U p i

lemma OnceCut.unique (h : OnceCut U p i) (h' : OnceCut U p j) : i = j := by
  rcases h with ⟨hi,he,hmin⟩|⟨hi,he,hmax⟩ <;>
    rcases h' with ⟨hj,hf,hmin'⟩|⟨hj,hf,hmax'⟩
  · exact le_antisymm (le_of_not_gt fun h => hmin j h hj hf)
      (le_of_not_gt fun h => hmin' i h hi he)
  · exact ((hj.2.2.1.trans_eq hf).not_ge (he ▸ hi.2.1)).elim
  · exact ((hi.2.2.1.trans_eq he).not_ge (hf ▸ hj.2.1)).elim
  exact le_antisymm (le_of_not_gt fun h => hmax' i h hi he)
    (le_of_not_gt fun h => hmax j h hj hf)

def SafeSweep (E : Finset ℕ) (U t u : ℕ) : Prop :=
  ∀ p ∈ E, ∀ i, t < i → i < u → ¬OnceCut U p i

lemma choose_safe (S E : Finset ℕ) (U : ℕ) (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j) :
    ∃ T₁ ⊆ S, S.card ≤ T₁.card + E.card ∧ ∀ i ∈ T₁, SafeSweep E U (t₁ i) (t₂ i) := by
  classical
  let Good (i : ℕ) := SafeSweep E U (t₁ i) (t₂ i)
  have hh (i : ℕ) (hi : i ∈ S.filter (fun i => ¬Good i)) :
      ∃ p ∈ E, ∃ j, t₁ i < j ∧ j < t₂ i ∧ OnceCut U p j := by
    have he := (Finset.mem_filter.mp hi).2
    unfold Good SafeSweep at he
    push Not at he
    exact he
  have hhex (i : ℕ) (hi : i ∈ S.filter (fun i => ¬Good i)) :
      ∃ p j, p ∈ E ∧ t₁ i < j ∧ j < t₂ i ∧ OnceCut U p j := by
    obtain ⟨p,hp,j,hj,hj',he⟩ := hh i hi
    exact ⟨p,j,hp,hj,hj',he⟩
  choose! p f h using hhex
  have hb : (S.filter (fun i => ¬Good i)).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn p (fun _ hi => (h _ hi).1)
    intro i hi j hj he
    obtain ⟨_,hi1,hi2,hi'⟩ := h i hi
    obtain ⟨_,hj1,hj2,hj'⟩ := h j hj
    rw [he] at hi'
    have hfj := hi'.unique hj'
    have hiS := (Finset.mem_filter.mp hi).1
    have hjS := (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with hlt|he|hlt
    · have := hs i hiS j hjS hlt; omega
    · exact he
    have := hs j hjS i hiS hlt
    omega
  exact ⟨S.filter Good,Finset.filter_subset _ _,by
    have := Finset.card_filter_add_card_filter_not (s := S) Good
    omega,fun _ hi => (Finset.mem_filter.mp hi).2⟩

#print axioms choose_safe

structure CutWalk (X Y U t u : ℕ) : Prop extends Sweep X Y t u where
  base : X ≤ U
  ceiling : U ≤ Y
  enter : joint (t+1) ≤ U
  prod : ∀ i, t ≤ i → i < u → joint i ≠ joint (i+1) → a (i+1) = joint i * joint (i+1)
  wall : ∀ i, t < i → i < u → UpCut U i → joint (i+1) ≤ Y

lemma SweepBand.cut (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X) (hu : H₁ X ≤ U) (hy : H₁ U ≤ Y)
    (hs : Sweep X Y t u) : CutWalk X Y U t u := by
  have hx' := (w'.grows X).trans hu
  have hy' := (w'.grows U).trans hy
  have ht := hs.start
  refine ⟨hs,hx',hy',(w'.follow hx ht hs.low).trans hu,?_,?_⟩
  · intro i hi hi' hne
    rcases hi.eq_or_lt with rfl|hlt
    · exact w'.cross X hx _ ht hs.low (hs.above (hx'.trans hy') (by omega) hi')
    exact (h.simple w he hp hs hlt hi').product ⟨by omega,hne⟩
  exact fun i _ _ hi => (w'.follow (hx.trans hx') hi.1 hi.2.1).trans hy

def Still (p i j : ℕ) : Prop := ∀ k, i ≤ k → k ≤ j → joint k = p

lemma CutWalk.up (h : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hl : joint i ≤ U) (hu : U < joint (i+1)) : UpCut U i :=
  ⟨h.start.trans hi.le,hl,hu,h.prod i hi.le hi' (hl.trans_lt hu).ne⟩

lemma CutWalk.first_rise (h : CutWalk X Y U t u) :
    ∃ i, t < i ∧ i < u ∧ UpCut U i ∧ ∀ j, t < j → j < i → ¬UpCut U j := by
  have hex : ∃ k, t < k ∧ U < joint k := ⟨u,h.lt,h.ceiling.trans_lt h.high⟩
  obtain ⟨hk,hgt⟩ := Nat.find_spec hex
  have hu := Nat.find_min' hex (show t < u ∧ U < joint u from ⟨h.lt,h.ceiling.trans_lt h.high⟩)
  set k := Nat.find hex
  have hne : t+1 ≠ k := by intro he; rw [← he] at hgt; exact hgt.not_ge h.enter
  have hlow (j : ℕ) (hj : t < j) (hj' : j < k) : joint j ≤ U :=
    le_of_not_gt (fun hlt => hj'.not_ge (Nat.find_min' hex ⟨hj,hlt⟩))
  refine ⟨k-1,by omega,by omega,h.up (by omega) (by omega) (hlow _ (by omega) (by omega))
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]),?_⟩
  exact fun j hj hj' h' => h'.2.2.1.not_ge (hlow (j+1) (by omega) (by omega))

#print axioms CutWalk.first_rise
