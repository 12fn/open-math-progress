import TzEncode
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tz_key_card {U C N : ℕ} {R L : ℝ} {S : Finset ℕ}
    (hu : 0<U) (hr : fixedScale C R) (hl : 1 ≤ L)
    (hc : ∀ p ∈ S, ∃ z ∈ tzBox U C, fcKey U C N L z p) :
    (S.card:ℝ) ≤ (2*((C:ℝ)+1)^3)*(4*(fcCost R*L+2)) := by
  have hL : 0<L := by linarith
  have hR := hr.1
  have hp : 0<fcCost R := by linarith [fc_cost_base hR]
  apply count_layer (fun z p => z ∈ tzBox U C ∧ fcKey U C N L z p)
    (by positivity) hc
  · intro I hi
    have h := Finset.card_le_card (show I ⊆ tzBox U C from
      fun i hi' => (hi i hi').choose_spec.1)
    exact (Nat.cast_le.mpr h).trans (tz_box_card U C)
  intro z T ht
  exact fc_card_image hu (fcRow C N L z.1 z.2.1 z.2.2)
    (fun j => z.1*z.2.1*z.2.2*j) _ (fun p hp => (ht p hp).2) (fun _ h => fc_row_card hr hl h)

open Filter
theorem tz_uniform {C d : ℕ} (hC : 0<C) (hd : 1<d) :
    ∃ A : ℝ, 0<A ∧ ∀ k M : ℕ, ¬3 ∣ M → (3^(k+1)=d ∨ d.Prime ∧ d∣M) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1) →
    (S.card:ℝ) ≤ A := by
  obtain ⟨B,hB,hout⟩ := ((eventually_gt_atTop (18*d)).and (tz_out hC hd)).exists
  obtain ⟨R,hR⟩ := fixed_scale_exists (B*C)
  have hr : 0 < fcCost R := by linarith [fc_cost_base hR.1]
  let L : ℝ := 20*↑(B*C+2*B:ℕ)+30
  have hL : 1≤L := by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) (B*C+2*B)]
  have hL' : 0<L := by linarith
  refine ⟨(B:ℝ)+2*(↑(B*C:ℕ)+1)^3*(4*(fcCost R*L+2)),by positivity,?_⟩
  intro k M hm hf S hs
  let U := 3^(k+1)*M
  have hM : 0<M := Nat.pos_of_ne_zero (by intro h;rw [h] at hm;simp at hm)
  have hu : 0 < U := by unfold U;positivity
  apply count_split (fun p => p<B) (fun p => ∃ z ∈ tzBox U (B*C),
    fcKey U (B*C) (18*U^2) L z p)
  · intro p hp
    by_cases h : p<B
    · exact .inl h
    obtain ⟨hp',hc,he⟩ := hs p hp
    have hp3 : p≠3 := by omega
    obtain ⟨i,j,hij⟩ := fc_sequence_close hm hp' hp3 he
    have hpU : p≤18*U := fc_upper hp' hij
    have h3 : ¬3 ∣ M*p := by
      rw [Nat.prime_three.dvd_mul]
      exact not_or.mpr ⟨hm,fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp h).symm⟩
    have hm' := hp'.one_lt.trans_le (Nat.le_mul_of_pos_left p hM)
    let r : TmRow k (tmTerms (M*p)).card := ⟨M*p,hm',h3,he,(Finset.equivFin _).symm⟩
    have hf' : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M :=
      hf.imp_right fun h => ⟨h.1,dvd_mul_of_dvd_left h.2 _⟩
    have hw := hout r (le_of_not_gt h) (by omega) hc hpU rfl rfl hf'
    obtain ⟨g,a,x,y,h1,h2,h3'⟩ := tz_extract r hp' hc rfl (mul_assoc _ _ _).symm hpU hw
    exact .inr (tz_box_extract hu hp' h1 h2 h3')
  · intro T ht
    have hh := Finset.card_le_card (show T ⊆ Finset.range B from
      fun i hi => Finset.mem_range.mpr (ht i hi))
    rw [Finset.card_range] at hh
    exact_mod_cast hh
  intro T ht
  exact tz_key_card hu hR hL ht
