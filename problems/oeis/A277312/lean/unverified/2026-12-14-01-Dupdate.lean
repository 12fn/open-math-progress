import Dwindow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma spread_step {W : Finset ℕ} {n T r : ℕ} {b : ℝ} {F : ℕ → Finset ℕ}
    (hs : Spread W T r b F) (hu : Horizon n T b) {w : ℕ → ℕ}
    (hw : Protected w W T) (hc : Under T W) (hr : n ≤ r) (ht : r+1 ≤ T) :
    ∃ G, Spread W T (r+1) b G ∧
      (∑ i ∈ range (T^2), energy b (F i)) +
        (range (T^2)).card * (5000 * mass (sliceAt W (r+1)) - 2) ≤
        ∑ i ∈ range (T^2), energy b (G i) := by
  have hn := hu.large
  have hok := hu.ok (r+1) (by omega)
  have hf := hs.prepare hu hw ht hc
  let I := range (T^2)
  let B := fun i => choicesAt w (sliceAt W (r+1)) (F i)
  obtain ⟨D,hD⟩ := thin_family (by omega : 2 ≤ T) (Nat.succ_pos r) ht
    (B:=B) (a:=fun i => fraction b (F i)) (fun i _ => fraction_bounds hu.pos _)
    (fun i _ p hp => hw.big p (mem_filter.mp (mem_filter.mp hp).1).1)
  have hd (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) : Disjoint (F i) (D j) := by
    apply disjoint_left.mpr
    intro p hp hpd
    have := (hs.1 i hi).2.2 p hp
    have := (mem_filter.mp (mem_filter.mp (hD.sub j hj hpd)).1).2
    omega
  refine ⟨fun i => F i ∪ D i,⟨fun i hi => hw.extend (by omega) (hs.1 i hi) (hD.sub i hi),?_⟩,?_⟩
  · intro i hi j hj hne
    have hbr := hu.small.trans (Nat.cast_le.mpr (show n ≤ r+1 by omega))
    have hpair := fraction_overlap hw hok hu.pos hbr hf hD hi hj hne
      (hs.cap hu (by omega) hi hj hne)
    have hsub : (F i ∪ D i) ∩ (F j ∪ D j) ⊆ (F i ∩ F j) ∪ (D i ∩ D j) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_inter.mp hp
      rcases mem_union.mp ha with h1|h1 <;> rcases mem_union.mp hb with h2|h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1,h2⟩)
      · exact (disjoint_left.mp (hd i hi j hj) h1 h2).elim
      · exact (disjoint_left.mp (hd j hj i hi) h2 h1).elim
      · exact mem_union_right _ (mem_inter.mpr ⟨h1,h2⟩)
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact (mass_mono hsub).trans ((mass_union_le ..).trans
      (add_le_add (hs.2 i hi j hj hne) hpair))
  · refine energy_gain hok (by omega) hw hu.pos hf (fun i hi => (hs.1 i hi).2.1)
      hD (fun i hi => hd i hi i hi) ?_
    intro i hi
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hc _ (hs.1 i hi).2.1 (hs.1 i hi).1) (by norm_num))).trans
      (hu.error.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _))

lemma spread_build {W : Finset ℕ} {n T : ℕ} {b : ℝ} (hu : Horizon n T b)
    {w : ℕ → ℕ} (hw : Protected w W T) (hc : Under T W)
    {r : ℕ} (hr : n ≤ r) (ht : r ≤ T) :
    ∃ F, Spread W T r b F ∧
      (range (T^2)).card * (∑ s ∈ Icc (n+1) r, (5000 * mass (sliceAt W s) - 2)) ≤
      ∑ i ∈ range (T^2), energy b (F i) := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ∅,⟨?_,?_⟩,?_⟩
    · simp [Stage,Independent]
    · simp only [inter_self,mass,sum_empty]
      intros
      have := stepCost_pos
      positivity
    · simp only [Icc_eq_empty_of_lt (Nat.lt_succ_self _),sum_empty,mul_zero,energy,mass,
        mul_zero,Real.exp_zero,mul_one,zero_add]
      apply sum_nonneg
      intros; norm_num
  | succ r hr ih =>
    obtain ⟨F,hF,hf⟩ := ih (by omega)
    obtain ⟨G,hG,hg⟩ := spread_step hF hu hw hc hr ht
    refine ⟨G,hG,?_⟩
    rw [sum_Icc_succ_top (by omega),mul_add]
    exact (add_le_add hf le_rfl).trans hg
#print axioms spread_build
end OMA.A277312
