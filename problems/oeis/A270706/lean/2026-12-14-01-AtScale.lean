import Align
namespace A270706.Average
open Finset Real Filter Smooth
noncomputable section
open scoped Classical

open Fine A270706.Fourier
open A270706.Moment (magnify magnify_ge)
set_option exponentiation.threshold 5000

theorem sparse_local {m T : ℕ} (hu : 12000 ≤ room m) (hm : 12000 ≤ m)
    (hs : room m^500 ≤ m) (h : rangeFits m T) (ht : 2 ≤ T)
    (hT : stable (T^100)) (E : Finset ℕ) (he : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m)
    (hf : ∀ n ∈ E, few n) :
    E.card*width T ≤ 20000001440*m*room m^6 := by
  obtain ⟨hr,hr'⟩ := radius_fits hu hs h
  obtain ⟨s,hsc,hss⟩ := hT m hr hr'
  have hu1 : 0 < room m := by omega
  have hk : 2 ≤ width T := ht.trans (width_lt _)
  have hk' : width T ≤ m := (Nat.le_self_pow (by decide) _).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos hu1 _)).trans h.1)
  have hn : 1 ≤ m := by omega
  have hd := boundD_sq hm
  have h1 : 1 ≤ 6*boundD m := by by_contra! hh;rw [show boundD m = 0 by omega] at hd;omega
  have h2 : 6*boundD m ≤ 12*m := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (boundD m)
    omega
  have h3 : 1+log (6*(boundD m:ℝ)) ≤ room m := by
    have hl := log_bounded hn h1 h2
    push_cast at hl
    linarith [room_lower hn,Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hn)]
  obtain ⟨hl,hL⟩ := cover_room hu hs h
  have ht1 : 2 ≤ (T^100)^400 := ht.trans ((Nat.le_self_pow (by decide) _).trans
    (Nat.le_self_pow (by decide) _))
  have ht2 : (T^100)^400 ≤ width T := Nat.pow_le_pow_left (magnify_ge _) _
  have hp := penalty_room hn (by omega : 1 ≤ (T^100)^400) (by omega)
  have hh := window_count hu hk (penalty_room hn h1 h2)
    (penalty_room hn (by omega : 1 ≤ width T) (by omega)) hl h3 hL (E:=E \ s)
    (fun n hn => he n (mem_sdiff.mp hn).1)
    (fun n hn => few_window (he n (mem_sdiff.mp hn).1).1 (he n (mem_sdiff.mp hn).1).2
      hu h (hf n (mem_sdiff.mp hn).1))
    (fun n hn => le_trans (one_div_le_one_div_of_le
      (mul_pos (by norm_num : (0:ℝ)<4) (penalty_pos ht1)) (by linarith))
      (hss n (he n (mem_sdiff.mp hn).1).2 (mem_sdiff.mp hn).2))
  have hi := card_le_card (inter_subset_right (s₁ := E) (s₂ := s))
  have hd' := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := E) (s₂ := s))
  rw [show E \ (E ∩ s) = E \ s by ext; simp] at hd'
  have h4 := (Nat.mul_le_mul_right (width T) hi).trans
    (hsc.trans (Nat.le_mul_of_pos_right _ (pow_pos hu1 6)))
  rw [←hd',add_mul]
  exact (Nat.add_le_add hh h4).trans_eq (by ring)

theorem quarter_window : ∀ᶠ m : ℕ in atTop,
    ∀ E : Finset ℕ, (∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) → (∀ n ∈ E, few n) →
    E.card^4 ≤ 20000001440^4*m^3*room m^49 := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (stable_large.and (eventually_ge_atTop 2))
  filter_upwards [aligned t₀,room_grows.eventually (eventually_ge_atTop 12000),
    eventually_ge_atTop 12000,room_small 500] with m h hu hm hs
  obtain ⟨T,hT,h⟩ := h
  obtain ⟨ht',ht''⟩ := ht T hT
  intro E he hf
  have hw := sparse_local hu hm hs h ht'' ht' E he hf
  have h0 := ht''.trans (width_lt _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < width T^4)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left hw 4).trans
  rw [mul_pow,mul_pow,←pow_mul,show m^4 = m^3*m by ring]
  apply le_trans _ (le_of_eq (by ring : 20000001440^4*(m^3*(width T^4*room m^25))*room m^(6*4) = _))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.2))
#print axioms quarter_window

end
end A270706.Average
