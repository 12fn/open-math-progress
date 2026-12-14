import Major
namespace A270706
open Finset
noncomputable section

lemma den_one (D : ℕ) : denoms 1 D = Icc 1 D := by ext; simp [denoms]

lemma full_transform {D : ℕ} (hd : 0 < D) (m : ℤ) :
    (divisorWave 1 D m : ℝ) =
      ∑ q ∈ Icc 1 D, amp 1 D q*ram q m := by
  have he := congrArg Complex.re (transform 1 D m)
  simp only [Complex.intCast_re,Complex.add_re,Complex.ofReal_re,
    Complex.re_sum,Complex.re_ofReal_mul,freqs,den_one,sum_sigma] at he
  rw [he]
  simp only [ram,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',if_pos (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ D from ⟨le_rfl,hd⟩)),mul_sum]
  congr 1
  simp [amp,chi]

lemma wave_trunc_one {m : ℤ} (hm : 0 ≤ m) (D : ℕ) :
    divisorWave 1 D m = truncSum D m.toNat := by
  unfold divisorWave truncSum
  rw [den_one]
  refine sum_congr rfl fun d _ => ?_
  simp only [show d ∣ m.toNat ↔ (d:ℤ) ∣ m by rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hm]]

lemma rows_zero {D X b n : ℕ} (hd : 0 < D)
    (hz : ∀ x ∈ range X, divisorWave 1 D (shift n ((b*X+x:ℕ)+1:ℤ)) = 0) :
    ∑ q ∈ Icc 1 D, row n D X b q = 0 := by
  simp only [row,segment,mul_sum,rwave]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [←full_transform hd,hz x hx,Int.cast_zero]

lemma vanished_waves {n X : ℕ} (hg : G (3*X) < cutoff n) (hf : ¬DoubleRep n) :
    ∃ b ∈ range 3, ∀ x ∈ range X,
      divisorWave 1 (cutoff n) (shift n ((b*X+x:ℕ)+1:ℤ)) = 0 := by
  classical
  have ex : ∃ b ∈ range 3, ∀ x ∈ range X, ¬visible n (b*X+x+1) := by
    by_contra! h
    choose! f hfx hfv using h
    let g := fun b => b*X+f b+1
    have hi : Set.InjOn g (range 3) := by
      intro i hi j hj he
      have hfi := mem_range.mp (hfx i hi)
      have hfj := mem_range.mp (hfx j hj)
      unfold g at he
      rcases lt_trichotomy i j with h1|h1|h1
      · have e := Nat.mul_le_mul_right X h1; rw [Nat.succ_mul] at e; omega
      · exact h1
      · have e := Nat.mul_le_mul_right X h1; rw [Nat.succ_mul] at e; omega
    have hh := visible_bound hf ((range 3).image g) (by
      intro i hi; obtain ⟨b,hb,rfl⟩ := mem_image.mp hi; exact hfv b hb)
    rw [card_image_of_injOn hi,card_range] at hh
    omega
  obtain ⟨b,hb,hv⟩ := ex
  refine ⟨b,hb,?_⟩
  intro x hx
  have hi := Nat.mul_le_mul_right X (mem_range.mp hb)
  rw [Nat.succ_mul] at hi
  have h1 := mem_range.mp hx
  let i := b*X+x+1
  have h2 : G i < cutoff n := (G_mono (by unfold i; omega)).trans_lt hg
  have h3 := h2.trans_le (Nat.sqrt_le_self _)
  have hm : 0 ≤ shift n i := by
    unfold G at h3
    unfold shift
    apply sub_nonneg.mpr
    exact_mod_cast h3.le
  rw [←Nat.cast_add_one,wave_trunc_one hm]
  exact by_contra fun h => hv x hx ⟨by omega,h2,h⟩

lemma vanished {n X : ℕ} (hg : G (3*X) < cutoff n) (hf : ¬DoubleRep n) :
    ∃ b ∈ range 3, ∑ q ∈ Icc 1 (cutoff n), row n (cutoff n) X b q = 0 := by
  obtain ⟨b,hb,h⟩ := vanished_waves hg hf
  exact ⟨b,hb,rows_zero (lt_of_le_of_lt (Nat.zero_le _) hg) h⟩

def tailRows (n X b : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 (cutoff n) \ u, row n (cutoff n) X b q

theorem large_tail {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {n X : ℕ}, B^rangePower ≤ cutoff n → X ≤ cutoff n →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → G (3*X) < cutoff n →
      ¬ DoubleRep n → ∃ b ∈ range 3, (X:ℝ) ≤ -(8*penalty B*tailRows n X b u) := by
  obtain ⟨u,h1,h2,h3⟩ := major_lower hb
  refine ⟨u,h1,h2,?_⟩
  intro n X hd hx ht hg hf
  obtain ⟨b,hb',he⟩ := vanished hg hf
  refine ⟨b,hb',?_⟩
  have hh := h3 hd hx ht n b
  have hu : u ⊆ Icc 1 (cutoff n) := h2.trans (Icc_subset_Icc le_rfl hd)
  unfold tailRows
  rw [sum_sdiff_eq_sub hu,he,zero_sub,mul_neg,neg_neg]
  exact hh

end
end A270706

#print axioms A270706.large_tail
