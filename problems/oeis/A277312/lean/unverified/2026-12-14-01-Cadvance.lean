import Cstage
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def gain (W : Finset ℕ) (r : ℕ) := (5000 * mass (sliceAt W r) - 2) / (r:ℝ)

lemma advance {W : Finset ℕ} {n T r : ℕ} {F : ℕ → Finset ℕ} (hs : InRange W n T r F)
    (hu : Setup n T) {w : ℕ → ℕ} (hw : Protected w W T) (hr : n ≤ r) (ht : r+1 ≤ T) :
    ∃ G, InRange W n T (r+1) G ∧
      (∑ i ∈ range (T^2), mass (F i)) + (range (T^2)).card * gain W (r+1) ≤
        ∑ i ∈ range (T^2), mass (G i) := by
  have hn := hu.large
  have hok := hu.ok (r+1) (by omega)
  obtain ⟨hf,ha⟩ := hs.prepare hu hw hr ht
  let I := range (T^2)
  let B := fun i => choicesAt w (sliceAt W (r+1)) (F i)
  obtain ⟨D,hD⟩ := thin_family (by omega : 2 ≤ T) (Nat.succ_pos r) ht
    (B:=B) (a:=fun i => share (r+1) (F i)) (fun i hi => ⟨share_nonneg _ _,ha i hi⟩)
    (fun i _ p hp => hw.big p (mem_filter.mp (mem_filter.mp hp).1).1)
  have hd (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) : Disjoint (F i) (D j) := by
    apply disjoint_left.mpr
    intro p hp hpd
    have := (hs.1 i hi).2.2 p hp
    have := (mem_filter.mp (mem_filter.mp (hD.sub j hj hpd)).1).2
    omega
  refine ⟨fun i => F i ∪ D i,⟨fun i hi => hw.extend (by omega) (hs.1 i hi) (hD.sub i hi),?_⟩,?_⟩
  · intro i hi j hj hne
    have hpair := pair_control hw hok hf hD hi hj hne (ha i hi) (ha j hj)
      (hs.cap hu hi hj hne)
    have hsub : (F i ∪ D i) ∩ (F j ∪ D j) ⊆ (F i ∩ F j) ∪ (D i ∩ D j) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_inter.mp hp
      rcases mem_union.mp ha with h1|h1 <;> rcases mem_union.mp hb with h2|h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1,h2⟩)
      · exact (disjoint_left.mp (hd i hi j hj) h1 h2).elim
      · exact (disjoint_left.mp (hd j hj i hi) h2 h1).elim
      · exact mem_union_right _ (mem_inter.mpr ⟨h1,h2⟩)
    exact (mass_mono hsub).trans ((mass_union_le ..).trans
      ((add_le_add (hs.2 i hi j hj hne) hpair).trans (charge_step (by omega) n)))
  · refine (add_le_add le_rfl (thinned_weight hok (by omega) hw hf
      (fun i hi => (hs.1 i hi).2.1) hD)).trans ?_
    rw [← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i hi => (sum_union (hd i hi i hi)).symm)

lemma build_family {W : Finset ℕ} {n T : ℕ} (hu : Setup n T) {w : ℕ → ℕ}
    (hw : Protected w W T) {r : ℕ} (hr : n ≤ r) (ht : r ≤ T) :
    ∃ F, InRange W n T r F ∧ (range (T^2)).card * (∑ s ∈ Icc (n+1) r, gain W s) ≤
      ∑ i ∈ range (T^2), mass (F i) := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ∅,⟨?_,?_⟩,?_⟩
    · simp [Stage,Independent]
    · simp [mass]
    · simp [mass]
  | succ r hr ih =>
    obtain ⟨F,hF,hf⟩ := ih (by omega)
    obtain ⟨G,hG,hg⟩ := advance hF hu hw hr ht
    refine ⟨G,hG,?_⟩
    rw [sum_Icc_succ_top (by omega),mul_add]
    exact (add_le_add hf le_rfl).trans hg

#print axioms build_family
