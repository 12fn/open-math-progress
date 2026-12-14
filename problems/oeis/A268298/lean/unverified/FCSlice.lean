import FCSum
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_sequence_prime {U n p : ℕ} (hu : 0<U) (hp : p.Prime) (hp3 : p≠3)
    (hf : 3*n=U*p) (he : a n=1) : ∃ i j, magClose (U*p) i j := by
  have hp0 := hp.pos
  have hn : n≠0 := by intro h;rw [h,mul_zero] at hf;exact (by positivity : 0<U*p).ne hf
  obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
  have hM : M≠1 := by
    intro h
    rw [hnM,h,mul_one,← pow_succ'] at hf
    have hd : p ∣ 3^(k+1) := hf ▸ dvd_mul_left _ _
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd))
  rw [← hf,hnM]
  exact mag_needed (by omega) h3 (by rwa [← hnM])

def fcMatch (U C n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ 3*n=U*p ∧ U≤C*p ∧ a n=1

lemma fc_slice {U C : ℕ} {R : ℝ} {S : Finset ℕ}
    (hu : 0<U) (hr : fixedScale C R)
    (ht : ∀ n ∈ S, fcMatch U C n) :
    (S.card:ℝ) ≤ (3*(18*(C:ℝ))^2*U.divisors.card)*(4*(fcCost R*fcLog U+2)) := by
  apply ent_card_image (fun p => ∃ z ∈ fcBox U C, fcKey U C (18*U^2) (fcLog U) z p)
    (fun p => U*p)
  · intro n hn
    obtain ⟨p,hp,h3,hf,hc,he⟩ := ht n hn
    obtain ⟨i,j,hm⟩ := fc_sequence_prime hu hp h3 hf he
    exact ⟨p,fc_box_close hp hu hc hm,hf⟩
  exact fun _ h => fc_key_sharp hu hr (fc_log_pos hu) h
