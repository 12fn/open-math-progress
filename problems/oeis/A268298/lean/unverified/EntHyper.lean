import EntFibers
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_harm_cover {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → Prop) (C : ℝ) (hc0 : 0 ≤ C)
    (hc : ∀ n ∈ S, ∃ i ∈ Icc 1 K, p i n)
    (hb : ∀ i ∈ Icc 1 K, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ C/i) :
    (S.card:ℝ) ≤ C*(1+Real.log K) := by
  apply (ent_cover (Icc 1 K) p (fun i => C/i) hc hb).trans
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc0
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K

lemma ent_hyper_two {S : Finset ℕ} (K U : ℕ) (p : ℕ → ℕ → ℕ → Prop) (C : ℝ)
    (hc0 : 0 ≤ C) (hu : U ≤ K)
    (hc : ∀ n ∈ S, ∃ i j, 0 < i ∧ 0 < j ∧ i*j ≤ U ∧ p i j n)
    (hb : ∀ i j, ∀ T : Finset ℕ, (∀ n ∈ T, p i j n) → (T.card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ U*C*(1+Real.log K) := by
  apply ent_harm_cover K (fun i n => ∃ j ∈ Icc 1 (U/i), p i j n) _ (by positivity)
  · intro n hn
    obtain ⟨i,j,hi,hj,he,h⟩ := hc n hn
    exact ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i hj).trans (he.trans hu)⟩,j,
      mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm])⟩,h⟩
  intro i hi T ht
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  apply (ent_cover (Icc 1 (U/i)) (p i) (fun _ => C) ht (fun j _ => hb i j)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self U i) hc0

lemma ent_hyper_three {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ)
    (hc0 : 0 ≤ C) (hk : 1 ≤ K)
    (hc : ∀ n ∈ S, ∃ i j l, 0 < i ∧ 0 < j ∧ 0 < l ∧ i*(j*l) ≤ K ∧ p i j l n)
    (hb : ∀ i j l, ∀ T : Finset ℕ, (∀ n ∈ T, p i j l n) → (T.card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ K*C*(1+Real.log K)*(1+Real.log K) := by
  have hk' : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hk)
  apply ent_harm_cover K (fun i n => ∃ j l, 0<j ∧ 0<l ∧ j*l ≤ K/i ∧ p i j l n) _ (by positivity)
  · intro n hn
    obtain ⟨i,j,l,hi,hj,hl,he,h⟩ := hc n hn
    exact ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i (Nat.mul_pos hj hl)).trans he⟩,j,l,hj,hl,
      (Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm]),h⟩
  intro i hi T ht
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  apply (ent_hyper_two K (K/i) (p i) C hc0 (Nat.div_le_self _ _) ht (hb i)).trans
  rw [le_div_iff₀ (by positivity : (0:ℝ) < i),mul_right_comm,mul_right_comm _ C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.div_mul_le_self K i) hc0) (by positivity)

