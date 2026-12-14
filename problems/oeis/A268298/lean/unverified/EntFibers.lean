import EntCover
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_y_card {R g h x : ℕ} {L : ℝ} (hr : 0 < R) (hl : 0 ≤ L)
    (hg : 1 ≤ g) (hgr : g ≤ R^2)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair (R^6) L g h x i) :
    (T.card:ℝ) ≤ (12*L+2)*R^2/g := by
  let A := T.filter (fun i => g*(i-x) ≤ R^2)
  let B := T.filter (fun i => ¬g*(i-x) ≤ R^2)
  have h0 : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have h1 : (A.card:ℝ) ≤ (R:ℝ)^2/g := by
    have hs : A ⊆ Ioc x (x+R^2/g) := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      have hu := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rwa [mul_comm] : (i-x)*g ≤ R^2)
      exact mem_Ioc.mpr ⟨(ht i h).xy, by omega⟩
    have hh := card_le_card hs
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hh
    rw [le_div_iff₀ h0]
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp hh
  have h2 : (B.card:ℝ) ≤ 12*L*R^2/g+1 := by
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact (ht i h).y_span (ht j (mem_filter.mp hj).1) hij hr (by omega)
  have he : (T.card:ℝ)=A.card+(B.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=T) (fun i => g*(i-x) ≤ R^2)).symm
  rw [he]
  apply (add_le_add h1 h2).trans
  have hh : (g:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hgr
  field_simp
  linarith

lemma ent_h_card {N g x y : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair N L g i x y) :
    (T.card:ℝ) ≤ 72*L+1 := by
  apply ent_card_size (by positivity)
  exact fun i hi j hj hij => (ht i hi).h_span (ht j hj) hij

