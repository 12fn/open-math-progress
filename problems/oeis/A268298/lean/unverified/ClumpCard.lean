import ClumpSum
open Finset OMA.S_oeis_a268298
namespace A268298


def clustered (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h, SmallRatio R L g h ∧ clump R L g h n

lemma clump_card {R g h : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 0 ≤ L) (hs : SmallRatio R L g h)
    (hc : ∀ n ∈ S, clump R L g h n) :
    (S.card:ℝ) ≤ 1512*L*(R:ℝ)^24*(1+Real.log ↑(R^15))^2 := by
  have hg := hs.pos
  have hh : h ≤ 36*g := by
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (g:ℝ))).mp hs.tight.hi
  apply (ent_cover (g*h).divisors (fun z n => ∃ r ∈ Icc 1 (R^15), ∃ s ∈ Icc 1 (R^15),
    clumpEnd R L g h z r s n) (fun _ => 126*L*(R:ℝ)^24/g*(1+Real.log ↑(R^15))^2)
    hc (fun _ _ _ ht => clump_sum hR hL hg hs.small ht)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (divisor_window hh) (by positivity)).trans
  exact le_of_eq (by field_simp;ring)

lemma clustered_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0<R) (hL : 0 ≤ L)
    (hc : ∀ n ∈ S, clustered R L n) :
    (S.card:ℝ) ≤ (72*(L+16)+2)*(1512*L*(R:ℝ)^24*(1+Real.log ↑(R^15))^2) := by
  apply count_layer (fun (z : ℕ × ℕ) n => SmallRatio R L z.1 z.2 ∧ clump R L z.1 z.2 n)
    (by positivity)
  · intro n hn
    obtain ⟨g,h,hh⟩ := hc n hn
    exact ⟨(g,h),hh⟩
  · intro I hi
    exact small_ratio_card hL I (fun z hz => (hi z hz).choose_spec.1)
  intro z T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact clump_card hR hL (ht n hn).1 fun i hi => (ht i hi).2

