import LocalLong
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_narrow_row {R g x : ℕ} {L : ℝ} {S : Finset ℕ}
    (hr : 0 < R) (hl : 1 ≤ L) (hg : 0 < g) (hg' : g ≤ R^12)
    (hc : ∀ n ∈ S, ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) :
    (S.card:ℝ) ≤ (72*(L+16)+1)*(15556*L*(R:ℝ)^12) := by
  have hL : 0<L := by linarith
  apply count_layer (fun (h n : ℕ) => ∃ y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) (by positivity) hc
  · intro I hi
    apply (tight_card (by positivity : 0<R^3) hg hL.le I _).trans
    · apply add_le_add _ le_rfl
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by rw [Nat.cast_pow,← pow_mul];exact_mod_cast hg') (by positivity)
    intro h hh
    obtain ⟨_,_,_,ht,_⟩ := hi h hh
    exact ht
  intro h T ht
  apply ent_card_image (fun y => localBox g h L ((g:ℝ)*R^12) y x) (fun y => g*y*(h*x))
  · intro n hn
    obtain ⟨y,he,_,hy⟩ := ht n hn
    exact ⟨y,hy,he⟩
  intro I hi
  have hb : (g:ℝ)*1 ≤ g*(R:ℝ)^12 := by
    gcongr
    exact_mod_cast Nat.one_le_pow 12 R hr
  have hh := local_count (h:=h) (y:=x) (T:=I) (by positivity) one_pos hl hb
    (fun i h => by rw [one_mul];exact hi i h)
  exact hh.trans (le_of_eq (by field_simp))

lemma local_narrow_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L)
    (hc : ∀ n ∈ S, localNarrow R L n) :
    (S.card:ℝ) ≤ ↑(R^24)*((72*(L+16)+1)*(15556*L*(R:ℝ)^12))*(1+Real.log ↑(R^24)) := by
  have hL : 0<L := by linarith
  apply ent_hyper_two (R^24) (R^24)
    (fun g x n => 0<g ∧ g ≤ R^12 ∧ ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) _ (by positivity) le_rfl
  · intro n hn
    obtain ⟨g,x,hg,hx,hg',he,h⟩ := hc n hn
    exact ⟨g,x,hg,hx,he,hg,hg',h⟩
  intro g x T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact local_narrow_row hr hl (ht n hn).1 (ht n hn).2.1 fun n hn => (ht n hn).2.2
