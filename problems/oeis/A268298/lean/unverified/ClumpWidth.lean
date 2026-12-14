import ClumpBase
open Finset OMA.S_oeis_a268298
namespace A268298


lemma clump_width {C D X : ℝ} (hc : 0 < C) (hd : 0 ≤ D) (I : Finset ℕ)
    (hi : ∀ i ∈ I, |X-C*i| ≤ D) :
    (I.card:ℝ) ≤ 2*D/C+1 := by
  apply ent_card_size (by positivity)
  intro i hi' j hj _
  rw [← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith [(abs_le.mp (hi i hi')).2,(abs_le.mp (hi j hj)).1]

lemma clump_u {g r z s : ℕ} {W : ℝ} (hg : 0<g) (hs : 0<s) (hw : 0 ≤ W)
    (I : Finset ℕ) (hi : ∀ i ∈ I, z*r≠g*i ∧ |(z:ℝ)*r-g*i| * s ≤ W) :
    (I.card:ℝ) ≤ 3*W/s := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hs' : (0:ℝ)<s := by positivity
  rcases I.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨i,hi'⟩ := hne
  obtain ⟨hn,hu⟩ := hi i hi'
  have h1 : (1:ℝ) ≤ |(z:ℝ)*r-g*i| := by
    rcases lt_or_gt_of_ne hn with hn|hn
    · have h : (z:ℝ)*r+1 ≤ g*i := by exact_mod_cast hn
      exact le_trans (by linarith) (neg_le_abs _)
    have h : (g:ℝ)*i+1 ≤ z*r := by exact_mod_cast hn
    exact le_trans (by linarith) (le_abs_self _)
  have h2 := (le_div_iff₀ hs').mpr hu
  have h3 := clump_width (C:=(g:ℝ)) (X:=(z:ℝ)*r) (D:=W/s) (by positivity) (by positivity) I
    (fun j hj => (le_div_iff₀ hs').mpr (hi j hj).2)
  have ht := div_le_self (show 0 ≤ 2*(W/s) by positivity) hg'
  linarith [show 3*W/s=3*(W/s) by ring]

lemma clump_t {g r : ℕ} {X D : ℝ} (hg : 0 < g) (hr : 0 < r)
    (hd : (g:ℝ)*r ≤ D) (I : Finset ℕ) (hi : ∀ i ∈ I, |(g:ℝ)*r*i-X| ≤ D) :
    (I.card:ℝ) ≤ 3*D/((g:ℝ)*r) := by
  have h := clump_width (C:=(g:ℝ)*r) (X:=X) (D:=D)
    (by positivity) ((by positivity : (0:ℝ) ≤ g*r).trans hd) I
    (fun i h => by rw [abs_sub_comm];exact hi i h)
  have h1 := (one_le_div (by positivity : 0 < (g:ℝ)*r)).mpr hd
  linarith [show 3*D/((g:ℝ)*r)=2*D/((g:ℝ)*r)+D/((g:ℝ)*r) by ring]

