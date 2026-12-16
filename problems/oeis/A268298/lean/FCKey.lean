import FCFiberY
open Finset OMA.S_oeis_a268298
namespace A268298

def fcRow (C N : ℕ) (L : ℝ) (a b c j : ℕ) : Prop :=
  (EntPair N L j a b c ∨ EntPair N L a j b c) ∨
    ((EntPair N L a b j c ∧ a ≤ C ∧ c ≤ C*j) ∨ (EntPair N L a b c j ∧ a ≤ C))

lemma fc_row_card {C N a b c : ℕ} {R L : ℝ} {T : Finset ℕ}
    (hr : fixedScale C R) (hl : 1 ≤ L)
    (ht : ∀ j ∈ T, fcRow C N L a b c j) :
    (T.card:ℝ) ≤ 4*(fcCost R*L+2) := by
  let B := fcCost R*L+2
  have hL : 0<L := by linarith
  have hc : 72*L+1 ≤ B := by
    unfold B; nlinarith [fc_cost_base hr.1]
  rw [show 4*(fcCost R*L+2)=B+B+(B+B) by unfold B;ring]
  apply count_split (fun j => EntPair N L j a b c ∨ EntPair N L a j b c)
    (fun j => (EntPair N L a b j c ∧ a ≤ C ∧ c ≤ C*j) ∨ (EntPair N L a b c j ∧ a ≤ C)) ht
  · intro S hs
    apply count_split (fun j => EntPair N L j a b c) (fun j => EntPair N L a j b c) hs
    · intro V hv
      apply le_trans _ hc
      apply ent_card_size (by positivity)
      exact fun i hi j hj hij => fc_g_size (hv i hi) (hv j hj) hij
    intro V hv
    exact (ent_h_card hL.le V hv).trans hc
  intro S hs
  exact count_split (fun j => EntPair N L a b j c ∧ a ≤ C ∧ c ≤ C*j)
    (fun j => EntPair N L a b c j ∧ a ≤ C) hs
    (fun _ h => fc_x_card hr hl h) (fun _ h => fc_y_card hr hl h)

def fcKey (U C N : ℕ) (L : ℝ) (z : ℕ × ℕ × ℕ) (p : ℕ) : Prop :=
  ∃ j, fcRow C N L z.1 z.2.1 z.2.2 j ∧ U*p=z.1*z.2.1*z.2.2*j

lemma fc_key_card {U C N : ℕ} {R L : ℝ} {S : Finset ℕ}
    (hu : 0<U) (hr : fixedScale C R) (hl : 1 ≤ L)
    (hc : ∀ p ∈ S, ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C N L z p) :
    (S.card:ℝ) ≤ (U.divisors.card:ℝ)^3*(4*(fcCost R*L+2)) := by
  have hL : 0<L := by linarith
  have hR := hr.1
  have hp : 0<fcCost R := by linarith [fc_cost_base hR]
  apply count_layer (fun z p => z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors ∧ fcKey U C N L z p)
    (by positivity) hc
  · intro I hi
    have h := card_le_card (show I ⊆ U.divisors ×ˢ U.divisors ×ˢ U.divisors from
      fun i hi' => (hi i hi').choose_spec.1)
    rw [card_product,card_product,← mul_assoc,← sq,← pow_succ] at h
    exact_mod_cast h
  intro z T ht
  exact fc_card_image hu (fcRow C N L z.1 z.2.1 z.2.2)
    (fun j => z.1*z.2.1*z.2.2*j) _ (fun p hp => (ht p hp).2) (fun _ h => fc_row_card hr hl h)
