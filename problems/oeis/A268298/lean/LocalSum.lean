import LocalLeaf
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_sum {R g h z : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 1 ≤ L) (hg : 0<g)
    (hc : ∀ n ∈ S, ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
      ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n) :
    (S.card:ℝ) ≤ 435568*L^2*(R:ℝ)^36/g*(1+Real.log ↑(R^24))^3 := by
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  rw [pow_succ _ 2,sq (1+Real.log ↑(R^24)),← mul_assoc,← mul_assoc]
  apply ent_harm_cover (R^24) (fun r n => ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n) _ (by positivity) hc
  intro r hr T ht
  rw [mul_div_right_comm,mul_div_right_comm _ _ (r:ℝ)]
  apply ent_harm_cover (R^24) (fun s n => ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n)
    _ (by positivity) ht
  intro s _ V hv
  rw [mul_div_right_comm]
  apply ent_harm_cover (R^24) (fun l n => localLeaf R L g h z r s l n) _ (by positivity) hv
  intro l _ W hw
  exact local_leaf_card hL hg (mem_Icc.mp hr).1 hw

lemma local_group_card {R g h : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 1 ≤ L) (hs : SmallRatio (R^2) L g h)
    (hc : ∀ n ∈ S, localGroup R L g h n) :
    (S.card:ℝ) ≤ 5226816*L^2*(R:ℝ)^36*(1+Real.log ↑(R^24))^3 := by
  have hg := hs.pos
  have hh : h ≤ 36*g := by
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (g:ℝ))).mp hs.tight.hi
  apply (ent_cover (g*h).divisors (fun z n => ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n)
    (fun _ => 435568*L^2*(R:ℝ)^36/g*(1+Real.log ↑(R^24))^3)
    hc (fun _ _ _ ht => local_sum hR hL hg ht)).trans
  rw [sum_const,nsmul_eq_mul]
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  apply (mul_le_mul_of_nonneg_right (divisor_window hh) (by positivity)).trans
  exact le_of_eq (by field_simp;ring)

lemma local_cluster_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0<R) (hL : 1 ≤ L)
    (hc : ∀ n ∈ S, localCluster R L n) :
    (S.card:ℝ) ≤ (72*(L+16)+2)*(5226816*L^2*(R:ℝ)^36*(1+Real.log ↑(R^24))^3) := by
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  apply count_layer (fun (z : ℕ × ℕ) n => SmallRatio (R^2) L z.1 z.2 ∧ localGroup R L z.1 z.2 n)
    (by positivity)
  · intro n hn
    obtain ⟨g,h,hh⟩ := hc n hn
    exact ⟨(g,h),hh⟩
  · intro I hi
    exact small_ratio_card (by linarith : 0 ≤ L) I (fun z hz => (hi z hz).choose_spec.1)
  intro z T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact local_group_card hR hL (ht n hn).1 fun i hi => (ht i hi).2
