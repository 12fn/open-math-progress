import Lc4
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def pairTag (v : ℕ) := (carmichael v,v.totient / carmichael v)
def volume (a : ℕ × ℕ) := a.1 * a.2
lemma volume_tag (v : ℕ) : volume (pairTag v) = v.totient :=
  Nat.mul_div_cancel' (carmichael_dvd_totient v)

def roomTags (R Y : ℕ) :=
  ((Icc 1 Y).filter (fun x => 100*R ≤ x.primeFactors.card)) ×ˢ (Icc 1 Y)

def membersOf (Y : ℕ) (a : ℕ × ℕ) :=
  (Icc 1 Y).filter fun v => pairTag v = a

def PrimeEdge (u v w : ℕ) :=
  let k := u*v*w
  Squarefree k ∧ (gapPrime k).Prime ∧ k < gapPrime k ^ 2 ∧
  v.primeFactors.card = parcelN ∧ w.primeFactors.card = parcelN

def Rectangle (u v w : ℕ) :=
  ∃ x < v, ∃ y < w, pairTag x = pairTag v ∧ pairTag y = pairTag w ∧
    PrimeEdge u x w ∧ PrimeEdge u v y ∧ PrimeEdge u x y

open scoped Classical in
noncomputable def solitary (Y u : ℕ) (b : ℕ × ℕ) (v : ℕ) :=
  (membersOf Y b).filter fun w => u*v*w ≤ Y ∧ PrimeEdge u v w ∧ ¬Rectangle u v w

lemma solitary_unique {Y u v x w y : ℕ} {b : ℕ × ℕ} (hx : x < v) (he : pairTag x = pairTag v)
    (hw : w ∈ solitary Y u b v) (hy : y ∈ solitary Y u b v)
    (hw' : w ∈ solitary Y u b x) (hy' : y ∈ solitary Y u b x) : w = y := by
  classical
  obtain ⟨hw,_,hew,hnw⟩ := mem_filter.mp hw
  obtain ⟨hy,_,hey,hny⟩ := mem_filter.mp hy
  have ht := (mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm
  have hew' := (mem_filter.mp hw').2.2.1
  have hey' := (mem_filter.mp hy').2.2.1
  rcases lt_trichotomy w y with h|h|h
  · exact False.elim (hny ⟨x,hx,w,h,he,ht,hey',hew,hew'⟩)
  · exact h
  · exact False.elim (hnw ⟨x,hx,y,h,he,ht.symm,hew',hey,hey'⟩)

noncomputable def loneOutputs (Y u : ℕ) (a b : ℕ × ℕ) :=
  (membersOf Y a).biUnion fun v => (solitary Y u b v).image fun w => gapPrime (u*v*w)

lemma lone_bound (Y u : ℕ) (a b : ℕ × ℕ) {B : ℝ} (hb : 0 < B) :
    ((loneOutputs Y u a b).card:ℝ) ≤ 2*(membersOf Y a).card + B*(membersOf Y b).card +
      ((membersOf Y a).card:ℝ)*(membersOf Y b).card/B := by
  classical
  have hd : (↑(membersOf Y a) : Set ℕ).PairwiseDisjoint fun v =>
      (solitary Y u b v).offDiag := by
    intro v hv x hx hne
    refine disjoint_left.mpr ?_
    rintro ⟨w,y⟩ h1 h2
    obtain ⟨hw,hy,hwy⟩ := mem_offDiag.mp h1
    obtain ⟨hw',hy',_⟩ := mem_offDiag.mp h2
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hv).2.symm
    rcases lt_or_gt_of_ne hne with h|h
    · exact hwy (solitary_unique h he.symm hw' hy' hw hy)
    · exact hwy (solitary_unique h he hw hy hw' hy')
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))) ?_
  rw [Nat.cast_sum]
  exact four_bound _ _ _ (fun _ _ => filter_subset _ _) hd hb
#print axioms lone_bound

end OMA.A277312
