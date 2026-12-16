import TuUniform
open Finset OMA.S_oeis_a268298
namespace A268298

theorem large_prime_sqrt {C : ℕ} (hC : 0<C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℕ), 0<T → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0<n ∧ a n=1 ∧ 3*C*n ≤ T^2 ∧
        ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p ∣ n ∧ 3*n ≤ C*p^2) →
      (S.card:ℝ) ≤ A*T := by
  obtain ⟨A,hA,ha⟩ := prime_uniform hC
  refine ⟨A,hA,?_⟩
  intro T _ S hs
  apply (ent_cover (Finset.Icc 1 T) (fun U n => fcMatch U C n) (fun _ => A) ?_ ?_).trans
  · simp [mul_comm]
  · intro n hn
    obtain ⟨hn0,he,hb,p,hp,h3,hd,hg⟩ := hs n hn
    obtain ⟨U,hU⟩ := (dvd_mul_of_dvd_right hd 3 : p ∣ 3*n)
    rw [mul_comm p] at hU
    have h0 : 0<U := Nat.pos_of_mul_pos_right (hU ▸ (by positivity : 0<3*n) : 0<U*p)
    have hl : U ≤ C*p := by
      apply (Nat.mul_le_mul_right_iff hp.pos).mp
      rw [← hU,mul_assoc,← sq];exact hg
    have hu : U ≤ T := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [sq]
      apply (Nat.mul_le_mul_left U hl).trans
      rwa [mul_left_comm,← hU,← mul_assoc,mul_comm C]
    exact ⟨U,Finset.mem_Icc.mpr ⟨h0,hu⟩,p,hp,h3,hU,hl,he⟩
  intro U hu V hv
  rcases V.eq_empty_or_nonempty with hh|⟨n,hn⟩
  · rw [hh,Finset.card_empty,Nat.cast_zero];exact hA.le
  obtain ⟨p,hp,hp3,he,_⟩ := hv n hn
  have hd : 3∣U := by
    have h3p : ¬3∣p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    exact (Nat.prime_three.dvd_or_dvd (show 3∣U*p by rw [←he];exact dvd_mul_right _ _)).resolve_right h3p
  obtain ⟨u,rfl⟩ := hd
  have hu' := (Finset.mem_Icc.mp hu).1
  obtain ⟨k,M,h3,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show u≠0 by omega) 3 (by decide)
  apply ent_card_image (fun p : ℕ => p.Prime ∧ 3^(k+1)*M ≤ C*p ∧ a (3^k*(M*p))=1)
    (fun p => 3*(3^k*M)*p)
  · intro n hn
    obtain ⟨p,hp,_,hf,hg,he⟩ := hv n hn
    refine ⟨p,⟨hp,by rw [pow_succ',mul_assoc];exact hg,?_⟩,hf⟩
    rw [mul_assoc 3,mul_assoc (3^k)] at hf
    rwa [←Nat.mul_left_cancel (by decide : 0<3) hf]
  exact ha k M h3
theorem semiprime_sqrt :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℕ), 0<T → ∀ S : Finset ℕ,
      (∀ n ∈ S, 3*n ≤ T^2 ∧ a n=1 ∧ ∃ k p q : ℕ,
        p.Prime ∧ q.Prime ∧ p<q ∧ ¬3 ∣ p*q ∧ n=3^k*(p*q)) →
      (S.card:ℝ) ≤ 2*T+1 + A*T := by
  obtain ⟨A,hA,ha⟩ := large_prime_sqrt (by decide : 0<1024)
  refine ⟨A*32,by positivity,?_⟩
  intro T ht S hs
  apply count_split (fcTop T) (fun n => 0<n ∧ a n=1 ∧ 3*1024*n ≤ (32*T)^2 ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ n ∧ 3*n ≤ 1024*p^2)
  · intro n hn
    obtain ⟨hu,he,k,p,q,hp,hq,hpq,h3,rfl⟩ := hs n hn
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hq3 : q ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_left _ _)
    exact (fc_top_or_large hp hq hpq h3 he hu).imp_right (fun h =>
      ⟨by positivity,he,by nlinarith,q,hq,hq3,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,h⟩)
  · exact fun _ h => fc_top_card h
  intro V hv
  have h := ha (32*T) (by positivity) V hv
  push_cast at h
  exact h.trans (le_of_eq (by ring))
