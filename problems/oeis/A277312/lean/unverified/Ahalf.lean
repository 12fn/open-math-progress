import Aend
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def target (n : ℕ) := (n:ℝ)*Real.log 2 - Real.log (20*Real.log n)

def Limited (n : ℕ) (F : ℕ → Finset ℕ) :=
  Sep (palette n) F ∧ ∀ i ∈ palette n, mass (F i) ≤ target n

open scoped Classical in
noncomputable def colorCo (F : ℕ → Finset ℕ) (C : Finset ℕ) (R Y : ℕ) :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ Hits C F m.primeFactors ∧ ∃ k, Ordinary R Y k ∧ m ∣ k

open scoped Classical in
noncomputable def splitCo (n : ℕ) (F : ℕ → Finset ℕ) (R Y : ℕ) :=
  (Icc 3 (Y / boost R ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ (∃ i ∈ palette n, Hits ((palette n).erase i) F m.primeFactors) ∧
      ∃ k, Ordinary R Y k ∧ m ∣ k

noncomputable def splitCover (n : ℕ) (F : ℕ → Finset ℕ) (R Y : ℕ) :=
  sharpCover R Y (boost R) (splitCo n F R Y)

lemma half_decay {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-Real.exp (-target n))^(2^(n-1):ℕ) = 1 / (n:ℝ)^10 := by
  have h1 : Real.exp (-target n) = 20*Real.log n / (2:ℝ)^n := by
    have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    unfold target
    rw [neg_sub,Real.exp_sub,Real.exp_log (by positivity),Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have h2 : (2:ℝ)^(n-1) * (20*Real.log n / 2^n) = 10*Real.log n := by
    rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    field_simp
    <;> ring
  rw [h1,← Real.exp_nat_mul,Nat.cast_pow,Nat.cast_ofNat,mul_neg,h2,Real.exp_neg,one_div]
  congr 1
  simpa using (Real.exp_nat_mul (Real.log n) 10).trans
    (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (n:ℝ))))

lemma colorCo_mass {n R Y : ℕ} {F : ℕ → Finset ℕ} {C : Finset ℕ}
    (hn : 2 ≤ n) (hf : Limited n F) (hc : C ⊆ palette n) (hc' : C.card = 2^(n-1))
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) :
    mass (colorCo F C R Y) ≤ 1/(n:ℝ)^10 * (Real.exp 5 * Real.log (sizeR R)) := by
  classical
  have hs : Sep C F := fun i hi j hj => hf.1 i (hc hi) j (hc hj)
  have hb := coupon_numbers (A := colorCo F C R Y) (X := sizeR R)
    hs (fun i hi => hf.2 i (hc hi)) (by
      intro m hm
      obtain ⟨hm,hs,ht,_⟩ := mem_filter.mp hm
      exact ⟨hs,((mem_Icc.mp hm).2.trans (Nat.div_le_self ..)).trans hy,ht⟩)
  rw [hc',half_decay hn] at hb
  unfold mass
  simp only [one_div] at *
  exact hb.trans (mul_le_mul_of_nonneg_left (subsetSum_size hx hl) (by positivity))

lemma splitCo_mass {n R Y : ℕ} {F : ℕ → Finset ℕ} (hn : 2 ≤ n) (hf : Limited n F)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) :
    (∑ m ∈ splitCo n F R Y, (m:ℝ)⁻¹) ≤
      (2*Real.exp 5/(n:ℝ)^10) * Real.log (sizeR R) := by
  classical
  have hcard : (palette n).card = 2^(n-1)+2^(n-1) := by
    rw [palette_card,← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq
    (show 2^(n-1) ≤ (palette n).card by omega)
  let D := palette n \ C
  have hd : D ⊆ palette n := sdiff_subset
  have hd' : D.card = 2^(n-1) := by unfold D; rw [card_sdiff_of_subset hc]; omega
  have hsub : splitCo n F R Y ⊆ colorCo F C R Y ∪ colorCo F D R Y := by
    intro m hm
    obtain ⟨hm,hs,⟨i,hi,h⟩,ho⟩ := mem_filter.mp hm
    by_cases hh : i ∈ C
    · refine mem_union_right _ (mem_filter.mpr ⟨hm,hs,?_,ho⟩)
      intro j hj
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      exact h j (mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨hm,hs,?_,ho⟩)
      intro j hj
      exact h j (mem_erase.mpr ⟨by rintro rfl; contradiction,hc hj⟩)
  have h1 := colorCo_mass hn hf hc hc' hx hl hy
  have h2 := colorCo_mass hn hf hd hd' hx hl hy
  have h3 := (mass_mono hsub).trans ((mass_union_le ..).trans (add_le_add h1 h2))
  unfold mass at h3
  simp only [one_div] at h3
  exact h3.trans (le_of_eq (by ring))

#print axioms splitCo_mass
