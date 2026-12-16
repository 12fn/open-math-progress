import Wtile
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma failedTiles_mem {n W k Y : ℕ} {P : ℕ → Prop} (h : k ∈ Icc 1 Y ∧ P k ∧ ¬Tile n P W k) :
    k ∈ failedTiles n P W Y := by
  classical
  exact mem_filter.mpr h

lemma failedTiles_subset (n : ℕ) (P : ℕ → Prop) {W Y : ℕ} (hw : 0 < W) :
    failedTiles (n+1) P W Y ⊆ (Icc 1 Y).biUnion (bandHeads P W Y) ∪
      (Icc 1 Y).biUnion (bandTails n P W Y) := by
  classical
  intro k hk
  obtain ⟨hk,hp,hn⟩ := mem_filter.mp hk
  obtain ⟨hk0,hkY⟩ := mem_Icc.mp hk
  by_contra h
  rw [mem_union,not_or] at h
  apply hn
  refine ⟨hp,fun m q he hq hW => ?_⟩
  subst k
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m q) hk0
  have hmY := (Nat.le_mul_of_pos_right m hq.pos).trans hkY
  have hqY := (Nat.le_mul_of_pos_left q hm).trans hkY
  obtain ⟨r,hr,h1,h2,h3⟩ := not_head hw hm hq hW hkY hp (fun hh =>
    h.1 (mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,hmY⟩,hh⟩))
  refine ⟨r,hr,h1,h2,?_⟩
  by_contra hh
  apply h.2
  refine mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨hq.pos,hqY⟩,mem_biUnion.mpr
    ⟨r,mem_Ico.mpr ⟨by omega,hr⟩,mem_image.mpr ⟨m,failedTiles_mem
      ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hq.pos).mpr hkY⟩,⟨hp,h3⟩,hh⟩,rfl⟩⟩⟩

lemma band_union {Y W : ℕ} {f : ℕ → Finset ℕ}
    (h : ∀ i ∈ Icc 1 Y, ((f i).card:ℝ)*W*i ≤ Y) :
    (((Icc 1 Y).biUnion f).card:ℝ)*W ≤ Y*(1+Real.log Y) := by
  refine (mul_le_mul_of_nonneg_right (union_sum_real _ _) (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_interval Y) (Nat.cast_nonneg _))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h i hi

lemma heads_weight (P : ℕ → Prop) (W Y : ℕ) :
    (((Icc 1 Y).biUnion (bandHeads P W Y)).card:ℝ)*W ≤ Y*(1+Real.log Y) := by
  apply band_union
  intro m hm
  rw [mul_assoc,mul_comm (W:ℝ)]
  exact_mod_cast heads_card P W Y m
#print axioms failedTiles_subset
#print axioms heads_weight
end OMA.A277312
