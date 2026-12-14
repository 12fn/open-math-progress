import FCEncode
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_key_sharp {U C N : ℕ} {R L : ℝ} {S : Finset ℕ}
    (hu : 0<U) (hr : fixedScale C R) (hl : 1 ≤ L)
    (hc : ∀ p ∈ S, ∃ z ∈ fcBox U C, fcKey U C N L z p) :
    (S.card:ℝ) ≤ (3*(18*(C:ℝ))^2*U.divisors.card)*(4*(fcCost R*L+2)) := by
  have hL : 0<L := by linarith
  have hR := hr.1
  have hp : 0<fcCost R := by linarith [fc_cost_base hR]
  apply count_layer (fun z p => z ∈ fcBox U C ∧ fcKey U C N L z p)
    (by positivity) hc
  · intro I hi
    have h := card_le_card (show I ⊆ fcBox U C from
      fun i hi' => (hi i hi').choose_spec.1)
    exact (Nat.cast_le.mpr h).trans (fc_box_card U C)
  intro z T ht
  exact fc_card_image hu (fcRow C N L z.1 z.2.1 z.2.2)
    (fun j => z.1*z.2.1*z.2.2*j) _ (fun p hp => (ht p hp).2) (fun _ h => fc_row_card hr hl h)
theorem fc_sharp {C : ℕ} (hC : 0<C) : ∃ A : ℝ, 0 < A ∧ ∀ k M : ℕ, ¬3 ∣ M →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1) →
    let U := 3^(k+1)*M
    (S.card:ℝ) ≤ 1+A*U.divisors.card*fcLog U := by
  obtain ⟨R,hR⟩ := fixed_scale_exists C
  have hh : 0 < fcCost R := by linarith [fc_cost_base hR.1]
  refine ⟨3*(18*(C:ℝ))^2*(4*(fcCost R+2)),by positivity,?_⟩
  intro k M hm S hs U
  have hM : 0<M := Nat.pos_of_ne_zero (by intro h;rw [h] at hm;simp at hm)
  have hu : 0 < U := by unfold U;positivity
  have hl := fc_log_pos hu
  apply count_split (fun p => p=3) (fun p => ∃ z ∈ fcBox U C,
    fcKey U C (18*U^2) (fcLog U) z p)
  · intro p hp
    by_cases h : p=3
    · exact .inl h
    obtain ⟨hp',hc,he⟩ := hs p hp
    obtain ⟨i,j,hh'⟩ := fc_sequence_close hm hp' h he
    exact .inr (fc_box_close hp' hu hc hh')
  · intro T ht
    exact_mod_cast card_le_one.mpr (fun i hi j hj => (ht i hi).trans (ht j hj).symm)
  intro T ht
  apply (fc_key_sharp hu hR hl ht).trans
  calc
    _ ≤ (3*(18*(C:ℝ))^2*U.divisors.card)*(4*(fcCost R*fcLog U+2*fcLog U)) := by gcongr;linarith
    _ = _ := by ring
