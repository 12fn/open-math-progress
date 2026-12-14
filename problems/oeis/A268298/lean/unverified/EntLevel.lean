import EntBoth
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_needed {n : ℕ} (hn : 0 < n) (he : a n = 1) (h : ¬∃ k : ℕ, n=3^k) :
    ∃ i j, magClose (3*n) i j := by
  obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  have hM1 : M ≠ 1 := by intro h1;exact h ⟨k,by rw [hnM,h1,mul_one]⟩
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
  rw [hnM] at he ⊢
  exact mag_needed (by omega) h3 he

open Classical in
theorem level_power_bound {N R : ℕ} (hr : 0 < R) (hn : 3*N ≤ R^6) :
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤ 1200*R^5*(1+Real.log (18*R^6))^3 := by
  let S := (range N).filter (fun n => a n = 1)
  let p (n : ℕ) := 0 < n ∧ ¬∃ k : ℕ, n=3^k
  have hmain : (↑(S.filter p).card:ℝ) ≤ 1189*R^5*(1+Real.log (18*R^6))^3 := by
    have h1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hr)
    have h2 := Real.log_nonneg (show 1 ≤ (18:ℝ)*R^6 by linarith [one_le_pow₀ h1 (n:=6)])
    apply ent_estimate hr
    intro n hn'
    obtain ⟨hs,hp⟩ := mem_filter.mp hn'
    obtain ⟨hn',he⟩ := mem_filter.mp hs
    obtain ⟨i,j,hij⟩ := ent_needed hp.1 he hp.2
    have hn0 := mem_range.mp hn'
    have h3 : 0 < 3*n := by have := hp.1;omega
    apply ent_from_close h3 (by omega) _ hij
    gcongr
    · norm_num
    · have ht : (↑(3*n):ℝ) ≤ (R:ℝ)^6 := by exact_mod_cast (show 3*n ≤ R^6 by omega)
      linarith
  have htail : (S.filter (fun n => ¬p n)).card ≤ 6*R+2 := by
    have hsub : S.filter (fun n => ¬p n) ⊆ insert 0 ((range (6*R+1)).image (fun i => 3^i)) := by
      intro n hu
      obtain ⟨hs,hp⟩ := mem_filter.mp hu
      have h := mem_range.mp (mem_filter.mp hs).1
      by_cases h0 : n=0
      · exact mem_insert.mpr (.inl h0)
      obtain ⟨k,hk⟩ := (not_not.mp (fun hh => hp ⟨by omega,hh⟩) : ∃ k : ℕ, n=3^k)
      have hk' : 3^k ≤ 3^(6*R) := by
        rw [mul_comm 6,pow_mul,← hk]
        apply le_trans (b:=R^6) (by omega)
        exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 3)).le _
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨k,mem_range.mpr (by
        have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hk';omega),hk.symm⟩))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans
      (by have h := card_image_le (f:=fun i => (3:ℕ)^i) (s:=range (6*R+1));rw [card_range] at h;omega))
  have htail' : (↑(S.filter (fun n => ¬p n)).card:ℝ) ≤ 6*(R:ℝ)+2 := by exact_mod_cast htail
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hr)
  have h2 := Real.log_nonneg (show 1 ≤ (18:ℝ)*R^6 by linarith [one_le_pow₀ h1 (n:=6)])
  have h3 : (R:ℝ) ≤ (R:ℝ)^5*(1+Real.log (18*R^6))^3 :=
    (le_self_pow₀ h1 (by decide : 5 ≠ 0)).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith)))
  change (↑S.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  linarith

