import Ordinary
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def fee (l K : ℕ) : ℕ := l*(2*K+1)
def runDepth (l K : ℕ) : ℕ := l*l*l^(fee l K+1)

lemma runDepth_large (hl : 2 ≤ l) : l < runDepth l K := by
  unfold runDepth
  exact (lt_mul_of_one_lt_right (by omega : 0 < l) hl).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < l) _))

lemma run_drop_power (hr : Regime l B) (hb : B^(runDepth l K) < p)
    (hk : 2 ≤ k) (hm : a (k+1) ∈ dirty (runDepth l K) p Y) :
    level l (k+1) ^ (l ^ (fee l K)) ≤ level l k := by
  obtain ⟨hl,hB,hc,_⟩ := hr
  obtain ⟨_,hd,hmp,s,hs,hsl,hsd⟩ := mem_dirty.mp hm
  have hpm := Nat.le_of_dvd (by have := hmp.two_le; omega : 0 < a (k+1)) hd
  have he := runDepth_large (K := K) hl
  have hbp := (Nat.pow_le_pow_right (by omega : 0 < B) he.le).trans_lt hb
  have hw := joint_spec hk
  have hbw : B < joint k := by
    by_contra! hle
    have hy := (hc B le_rfl).2 _ hk _ hw.2.1 hw.2.2.1 hle
    exact hbp.not_ge (hpm.trans hy)
  have hupper := (hc _ hbw.le).2 _ hk _ hw.2.1 hw.2.2.1 le_rfl
  have hk' : 2 ≤ k+1 := by omega
  have ht := joint_spec hk'
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ k+1+1)).2
  have hnext := (Nat.le_of_dvd (by omega : 0 < a (k+1+1)) ht.2.2.2).trans
    ((hc (max B s) (le_max_left _ _)).2 _ hk' _ hs hsd (le_max_right _ _))
  apply (Nat.pow_le_pow_iff_left (by omega : l ≠ 0)).mp
  rw [← pow_mul,← pow_succ]
  apply le_trans _ (hpm.trans (hupper.trans (Nat.pow_le_pow_left (joint_le_level hl k) _)))
  apply (Nat.pow_le_pow_left ((level_upper l (k+1)).trans
    (Nat.pow_le_pow_left hnext _)) _).trans
  rw [← pow_mul,← pow_mul,← mul_assoc]
  rcases le_total B s with h|h
  · rwa [max_eq_right h]
  rw [max_eq_left h]
  exact hb.le

lemma run_drop (hr : Regime l B) (hb : B^(runDepth l K) < p)
    (hk : 2 ≤ k) (hm : a (k+1) ∈ dirty (runDepth l K) p Y) :
    (fee l K : ℝ) * Real.log l ≤ decline l k := by
  have hl := hr.1
  have ht := level_gt hl (Nat.le_succ_of_le hk)
  have hp := pow_pos (by omega : 0 < l) (fee l K)
  have hd := height_mono (one_lt_pow₀ ht hp.ne') (run_drop_power hr hb hk hm)
  rw [height_power ht hp,Nat.cast_pow,Real.log_pow] at hd
  exact le_max_of_le_left (by linarith)


open scoped Classical in
noncomputable def dropValues (l K N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter
    (fun k => 0 < a (k+1) ∧ (fee l K : ℝ) * Real.log l ≤ decline l k)).image (fun k => a (k+1))

lemma dirty_subset_dropValues (hr : Regime l B) (hy : Reaches N p Y)
    (hb : B^(runDepth l K) < p) :
    dirty (runDepth l K) p Y ⊆ dropValues l K N := by
  classical
  intro m hm
  obtain ⟨k,hk,hkn,rfl⟩ := hy.sat hm
  have hpos := (mem_dirty.mp hm).2.2.1.two_le
  have hbp : 35 < p := (hr.2.1.trans (Nat.le_self_pow
    (by have := runDepth_large (K := K) hr.1; omega : runDepth l K ≠ 0) _)).trans_lt hb
  have hpm := Nat.le_of_dvd (by omega : 0 < a k) (mem_dirty.mp hm).2.1
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,run_drop hr hb (by omega) hm⟩,rfl⟩


lemma dropValues_bound (hl : 2 ≤ l) :
    ((dropValues l K N).card : ℝ) * ((fee l K : ℝ) * Real.log l) ≤
      ∑ i ∈ Finset.range N, decline l i := by
  classical
  let S := (Finset.range N).filter
    (fun k => 0 < a (k+1) ∧ (fee l K : ℝ) * Real.log l ≤ decline l k)
  have hle : (dropValues l K N).card ≤ S.card := Finset.card_image_le
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  apply (mul_le_mul_of_nonneg_right (show ((dropValues l K N).card : ℝ) ≤ S.card by
    exact_mod_cast hle) (by positivity : 0 ≤ (fee l K : ℝ) * Real.log l)).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.range N from
    Finset.filter_subset _ _) (fun i _ _ => decline_nonneg l i))
  exact Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2.2)

lemma count_run_dirty (hr : Regime l B)
    (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, B^(runDepth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    ∑ p ∈ P, (dirty (runDepth l K) p (Y p)).card ≤ l * (dropValues l K N).card := by
  classical
  let D (p : ℕ) := dirty (runDepth l K) p (Y p)
  let T (p : ℕ) := (D p).image (fun m => (m,p))
  have hd : Set.PairwiseDisjoint (↑P : Set ℕ) T := by
    intro p _ q _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Prod.snd he.symm)
  have ht (p : ℕ) : (dirty (runDepth l K) p (Y p)).card = (T p).card :=
    (Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)).symm
  simp_rw [ht]
  rw [← Finset.card_biUnion hd]
  have hmem (x : ℕ × ℕ) (hx : x ∈ P.biUnion T) :
      x.1 ∈ dropValues l K N ∧ x.2.Prime ∧ x.2 ∣ x.1 ∧ x.1 ≤ x.2^l := by
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hb,hy,hyl⟩ := h p hp
    obtain ⟨hm',hd,_⟩ := mem_dirty.mp hm
    exact ⟨dirty_subset_dropValues hr hy hb hm,hy.1,hd,hm'.trans hyl⟩
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun x hx => (hmem x hx).1)
  intro m hm
  let S := (P.biUnion T).filter (fun x => x.1 = m)
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have hpos : 0 < m := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hi).2.1
  rw [← Finset.card_image_of_injOn hinj]
  apply count_big_divisors hpos
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  rw [← he]
  exact (hmem _ hx).2



lemma drop_total (hr : Regime l B) (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, B^(runDepth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    (2*(K:ℝ)+1) * Real.log l *
      (∑ p ∈ P, ((dirty (runDepth l K) p (Y p)).card : ℝ)) ≤
      ∑ i ∈ Finset.range N, decline l i := by
  have hl := hr.1
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  have hle : ∑ p ∈ P, ((dirty (runDepth l K) p (Y p)).card : ℝ) ≤
      (l:ℝ) * (dropValues l K N).card := by exact_mod_cast count_run_dirty hr P Y h
  apply le_trans _ (dropValues_bound (K := K) hl)
  apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity :
    0 ≤ (2*(K:ℝ)+1) * Real.log l))
  unfold fee
  push_cast
  exact le_of_eq (by ring)

#print axioms drop_total

