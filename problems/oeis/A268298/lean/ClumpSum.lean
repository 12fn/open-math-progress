import ClumpWidth
open Finset OMA.S_oeis_a268298
namespace A268298


lemma clump_fixed {R g h z r s : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 0 ≤ L) (hg : 0<g) (hg' : g ≤ R^2)
    (hr : 0<r) (hs : 0<s) (hc : ∀ n ∈ S, clumpEnd R L g h z r s n) :
    (S.card:ℝ) ≤ (126*L*(R:ℝ)^24/g/r)/s := by
  let W := radius R L
  have hw : 0 ≤ W := by unfold W radius;positivity
  have hh : (3*W/s)*(3*(R:ℝ)^11/((g:ℝ)*r))=126*L*(R:ℝ)^24/g/r/s := by
    unfold W radius
    ring
  rw [← hh]
  apply count_layer (fun (u n : ℕ) => z*r ≠ g*u ∧ |(z:ℝ)*r-g*u| * s ≤ W ∧
    r^2 ≤ R^15 ∧ ∃ t : ℕ, 3*n = g*h*(r*t)*(s*u) ∧ |(g:ℝ)*r*t-g*s*u| ≤ (R:ℝ)^11)
    (by positivity)
  · intro n hn
    obtain ⟨hr',t,u,he,h1,h2,h3⟩ := hc n hn
    exact ⟨u,h1,h2,hr',t,he,h3⟩
  · intro I hi
    apply clump_u hg hs hw
    intro i hi'
    obtain ⟨_,h1,h2,_⟩ := hi i hi'
    exact ⟨h1,h2⟩
  intro u T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  have hm := clump_scale hR hg' (ht n hn).2.2.1
  apply ent_card_image (fun t => |(g:ℝ)*r*t-g*s*u| ≤ (R:ℝ)^11) (fun t => g*h*(r*t)*(s*u))
  · intro n hn
    obtain ⟨_,_,_,t,h1,h2⟩ := ht n hn
    exact ⟨t,h2,h1⟩
  exact clump_t hg hr (by exact_mod_cast hm)

lemma clump_sum {R g h z : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 0 ≤ L) (hg : 0<g) (hg' : g ≤ R^2)
    (hc : ∀ n ∈ S, ∃ r ∈ Icc 1 (R^15), ∃ s ∈ Icc 1 (R^15), clumpEnd R L g h z r s n) :
    (S.card:ℝ) ≤ 126*L*(R:ℝ)^24/g*(1+Real.log ↑(R^15))^2 := by
  have hp : 0 ≤ Real.log ↑(R^15) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 15 R hR)
  rw [sq]
  rw [← mul_assoc]
  apply ent_harm_cover (R^15) (fun r n => ∃ s ∈ Icc 1 (R^15), clumpEnd R L g h z r s n)
    _ (by positivity) hc
  intro r hr T ht
  rw [mul_div_right_comm]
  apply ent_harm_cover (R^15) (fun s n => clumpEnd R L g h z r s n) _ (by positivity) ht
  intro s hs V hv
  exact clump_fixed hR hL hg hg' (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 hv

