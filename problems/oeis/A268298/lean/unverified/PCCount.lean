import PCSpan
open Finset OMA.S_oeis_a268298
namespace A268298

theorem pure_level_card {D : ℕ} {S : Finset ℕ}
    (hs : ∀ n ∈ S, n ≤ 2^D ∧ a n=1 ∧ ∃ k p r : ℕ, p.Prime ∧ 0<r ∧ n=3^k*p^r) :
    S.card ≤ (D+1)^3*263 := by
  let I := range (D+1) ×ˢ range (D+1) ×ˢ range (D+1)
  have hh : (S.card:ℝ) ≤ (I.card:ℝ)*263 := by
    apply count_layer (fun (z : ℕ × ℕ × ℕ) n => z ∈ I ∧ 0<z.2.2 ∧ ∃ p : ℕ,
      (p<256 ∨ pcBand (3^(z.1+1)) z.2.2 p) ∧ n=3^z.1*p^z.2.1) (by norm_num)
    · intro n hn
      obtain ⟨hu,he,k,p,r,hp,hr,rfl⟩ := hs n hn
      have hp0 := hp.pos
      have hk : k ≤ D := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_le_pow_left (by decide : 2≤3) k).trans
          ((Nat.le_mul_of_pos_right _ (by positivity : 0<p^r)).trans hu))
      have hr' : r ≤ D := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_le_pow_left hp.two_le r).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hu))
      obtain ⟨b,hb,hb',hc⟩ : ∃ b, 0<b ∧ b≤r ∧ (p<256 ∨ pcBand (3^(k+1)) b p) := by
        by_cases hp' : p<256
        · exact ⟨1,by decide,hr,.inl hp'⟩
        obtain ⟨b,h⟩ := pc_band hp (by omega) hr he
        exact ⟨b,h.1,h.2.1,.inr h.2.2⟩
      exact ⟨(k,r,b),by simp [I];omega,hb,p,hc,rfl⟩
    · intro T ht
      exact_mod_cast card_le_card (show T ⊆ I from fun i hi => (ht i hi).choose_spec.1)
    intro z T ht
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨n,hn⟩ := hne
    apply fc_card_image (by decide : 0<1) (fun p => p<256 ∨ pcBand (3^(z.1+1)) z.2.2 p)
      (fun p => 3^z.1*p^z.2.1)
    · intro m hm
      simpa only [one_mul] using (ht m hm).2.2
    exact fun V hv => pc_row (ht n hn).2.1 hv
  have hi : I.card=(D+1)^3 := by simp only [I,card_product,card_range];ring
  rw [hi] at hh
  exact_mod_cast hh
