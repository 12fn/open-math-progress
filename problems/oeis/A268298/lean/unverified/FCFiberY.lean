import FCFiber
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_y_card {C N g h x : ℕ} {R L : ℝ} {T : Finset ℕ}
    (hr : fixedScale C R) (hl : 1 ≤ L)
    (ht : ∀ i ∈ T, EntPair N L g h x i ∧ g ≤ C) :
    (T.card:ℝ) ≤ fcCost R*L+2 := by
  have hL : 0<L := by linarith
  have hR := hr.1
  have hR' : 0<R := by linarith
  have hu : L*R^4+1+(12*(R+18)^2*L*(R^2+1)^2+1) ≤ fcCost R*L+2 := by
    unfold fcCost;linarith
  apply le_trans _ hu
  apply count_split (fun i => EntPair N L g h x i ∧ (g:ℝ)*(i-(x:ℝ)) ≤ L*R^4)
    (fun i => EntPair N L g h x i ∧ (x:ℝ) ≤ R^2*(i-(x:ℝ)))
  · intro i hi
    obtain ⟨e,hg⟩ := ht i hi
    exact (fc_gap hr hl e hg).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩)
  · intro S hs
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    have hg : (1:ℝ) ≤ g := by exact_mod_cast (hs i hi).1.gpos
    have hh : (x:ℝ) < i := by exact_mod_cast (hs i hi).1.xy
    have hij' : (i:ℝ)≤j := by exact_mod_cast hij
    nlinarith [(hs j hj).2]
  intro S hs
  apply ent_card_size (by positivity)
  intro i hi j hj hij
  obtain ⟨e,hf⟩ := hs i hi
  obtain ⟨f,_⟩ := hs j hj
  have hg : (1:ℝ) ≤ g := by exact_mod_cast e.gpos
  have hy : (j:ℝ) ≤ (R+18)*i := by
    have hji : j ≤ 18*i := by
      apply (Nat.mul_le_mul_left_iff e.gpos).mp
      nlinarith [e.high,f.low]
    exact (by exact_mod_cast hji : (j:ℝ) ≤ 18*i).trans (by gcongr;linarith)
  have hh := fc_ent_y (by linarith : (0:ℝ)<g) (by exact_mod_cast e.xpos)
    (by exact_mod_cast e.xy) (by exact_mod_cast hij) (by exact_mod_cast f.low) hy
    e.near f.near (fc_far_sq hR (by exact_mod_cast f.xpos) hf)
  have hij' : (i:ℝ)≤j := by exact_mod_cast hij
  nlinarith

lemma fc_card_image {S : Finset ℕ} {U : ℕ} (hu : 0<U) (p : ℕ → Prop) (f : ℕ → ℕ) (a : ℝ)
    (hc : ∀ n ∈ S, ∃ i, p i ∧ U*n=f i)
    (hb : ∀ T : Finset ℕ, (∀ i ∈ T, p i) → (T.card:ℝ) ≤ a) :
    (S.card:ℝ) ≤ a := by
  classical
  choose! j hj using hc
  have hi : Set.InjOn j S := by
    intro n hn m hm h
    have e := (hj n hn).2
    rw [h,← (hj m hm).2] at e
    exact Nat.eq_of_mul_eq_mul_left hu e
  rw [← card_image_of_injOn hi]
  apply hb
  intro i hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  exact (hj n hn).1
