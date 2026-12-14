import J95
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem clean_limit (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (hd : 0 < D) (hsp : sparse A (blocked Y) D)
    (ha : tax Y D M < A.card) :
    Y ≤ factor Y*(Asymmetric.hits Y d M).card := by
  obtain ⟨U,hu,h₀,hc',V,hv,h,h₁⟩ := gather hy he hc hd hsp ha
  let s := rank (order Y)
  have hs : 1 ≤ s := rank_pos _
  obtain ⟨_,hz',hx⟩ := scale_window hy hk
  have hz := (Collision.parameters hk).2.1
  have h₃ : 8 ≤ Collision.cutoff s ∧ 2*s ≤ Collision.cutoff s := by
    unfold Collision.cutoff
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    omega
  have h₂ := tidy h₃.1 hz hz' (by rw [h₀];exact rank_pos _)
    (by rw [h₀];exact h₃.2) (U:=U) (V:=V) (by
      intro T ht ht'
      refine Triple.removed_from_weight (fun _ hp => (prime_info.mp (ht hp)).1)
        (Collision.combined hs h₀ ht ht' ?_)
      intro x h₁ y h₂
      exact Collision.not_bad ((Nat.sub_le _ _).trans (hc x (hu h₁)).1) (hc' _ h₁ _ h₂))
    (by rwa [h₀]) (hv.trans (filter_subset ..))
    (fun t ht x hx => (mem_filter.mp (h t ht hx)).2)
  rw [h₀] at h₂
  have ht := compression hy hk he h₁ (Collision.cutoff_log hs) h₂
  rw [Coarse.base_eight] at ht
  unfold s at ht
  push_cast at ht
  have hh : (Y:ℝ) ≤ 2^40*order Y*rank (order Y)*rank (rank (order Y))*
      (Asymmetric.hits Y d M).card := by
    linarith only [ht,show 0 ≤ (Y:ℝ) by positivity]
  unfold factor
  exact_mod_cast hh

theorem blocked_size (hk : 160*rank (order Y)^2 ≤ order Y) :
    (blocked Y).card*(order Y)^16 ≤ 3*Y := by
  obtain ⟨ha,hb,_⟩ := Collision.parameters hk
  have ht := Collision.bad_count ha hb Y (rank (order Y))
  apply le_trans _ (ht.trans (le_of_eq (mul_comm ..)))
  rw [mul_comm 16,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank _) _)

end
end A239428.Thin
