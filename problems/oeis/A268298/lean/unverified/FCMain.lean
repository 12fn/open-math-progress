import FCUpper
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_sequence_close {k M p : ℕ} (hm : ¬3 ∣ M) (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*(M*p))=1) : ∃ i j, magClose (3^(k+1)*M*p) i j := by
  have hM : 0<M := Nat.pos_of_ne_zero (by intro h;rw [h] at hm;simp at hm)
  have h3 : ¬3 ∣ M*p := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨hm,fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm⟩
  rw [pow_succ',mul_assoc,mul_assoc]
  exact mag_needed (hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hM)) h3 he

theorem fc_uniform (C : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ k M : ℕ, ¬3 ∣ M →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1) →
    let U := 3^(k+1)*M
    (S.card:ℝ) ≤ 1+A*(U.divisors.card:ℝ)^3*fcLog U := by
  obtain ⟨R,hR⟩ := fixed_scale_exists C
  have hh : 0 < fcCost R := by linarith [fc_cost_base hR.1]
  refine ⟨4*(fcCost R+2),by positivity,?_⟩
  intro k M hm S hs U
  have hM : 0<M := Nat.pos_of_ne_zero (by intro h;rw [h] at hm;simp at hm)
  have hu : 0 < U := by unfold U;positivity
  have hl := fc_log_pos hu
  apply count_split (fun p => p=3) (fun p => ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors,
    fcKey U C (18*U^2) (fcLog U) z p)
  · intro p hp
    by_cases h : p=3
    · exact .inl h
    obtain ⟨hp',hc,he⟩ := hs p hp
    obtain ⟨i,j,hh'⟩ := fc_sequence_close hm hp' h he
    exact .inr (fc_of_close hp' hu hc hh')
  · intro T ht
    exact_mod_cast card_le_one.mpr (fun i hi j hj => (ht i hi).trans (ht j hj).symm)
  intro T ht
  apply (fc_key_card hu hR hl ht).trans
  calc
    _ ≤ (U.divisors.card:ℝ)^3*(4*(fcCost R*fcLog U+2*fcLog U)) := by gcongr;linarith
    _ = _ := by ring
