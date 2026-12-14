import FCWidth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_x_card {C N g h y : ℕ} {R L : ℝ} {T : Finset ℕ}
    (hr : fixedScale C R) (hl : 1 ≤ L)
    (ht : ∀ i ∈ T, EntPair N L g h i y ∧ g ≤ C ∧ y ≤ C*i) :
    (T.card:ℝ) ≤ fcCost R*L+2 := by
  have hL : 0<L := by linarith
  have hR := hr.1
  have hR' : 0<R := by linarith
  have hu : L*R^4+1+(12*(R+18)^2*L*(R^2+1)^2+1) ≤ fcCost R*L+2 := by
    unfold fcCost;linarith
  apply le_trans _ hu
  apply count_split (fun i => EntPair N L g h i y ∧ (g:ℝ)*(y-(i:ℝ)) ≤ L*R^4)
    (fun i => EntPair N L g h i y ∧ y ≤ C*i ∧ (i:ℝ) ≤ R^2*(y-(i:ℝ)))
  · intro i hi
    obtain ⟨e,hg,hc⟩ := ht i hi
    exact (fc_gap hr hl e hg).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,hc,h⟩)
  · intro S hs
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    have hg : (1:ℝ) ≤ g := by exact_mod_cast (hs i hi).1.gpos
    have hh : (j:ℝ)<y := by exact_mod_cast (hs j hj).1.xy
    have hij' : (i:ℝ)≤j := by exact_mod_cast hij
    nlinarith [(hs i hi).2]
  intro S hs
  apply ent_card_size (by positivity)
  intro i hi j hj hij
  obtain ⟨e,hc,_⟩ := hs i hi
  obtain ⟨f,_,hf⟩ := hs j hj
  have hg : (1:ℝ) ≤ g := by exact_mod_cast e.gpos
  have hy : (y:ℝ) ≤ (R+18)*i := by
    exact (by exact_mod_cast hc : (y:ℝ) ≤ (C:ℝ)*i).trans (by gcongr;linarith [hr.2.1])
  have hh := fc_ent_x (by linarith : (0:ℝ)<g) (by exact_mod_cast e.xpos)
    (by exact_mod_cast f.xy) (by exact_mod_cast hij) (by exact_mod_cast e.low) hy
    e.near f.near (fc_far_sq hR (by exact_mod_cast f.xpos) hf)
  have hij' : (i:ℝ)≤j := by exact_mod_cast hij
  nlinarith
