import SixSpan
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h
theorem word_total {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = K b t ∧
      distance l+a t+(t-(b+1))=X b ∧
      ∀ r ∈ l, ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp [K],by simp [reset h.pos h.start],by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,hh,he⟩ := ih (by omega)
    have hs := h.advance ht hi
    have hg := h.pos_g ht hi
    have hj := jmono ht
    by_cases he' : 1 < g t
    · have hx : (X t).Coprime 10 := by
        rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,K,K,J.eq_2 t,if_pos he']; omega
      · rw [distance_cons];omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,K,K,J.eq_2 t,if_neg he',add_zero]
      · omega
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem large_displacement (hc : ¬(X n).Prime) :
    ∃ l, Word (C n) l ∧ l.length=K b n ∧ (∀ x ∈ l, x ∈ sizes b n) ∧
      2^220 < distance l := by
  obtain ⟨l,hw,hl,hd,he⟩ := h.word_total h.lt le_rfl
  refine ⟨l,hw,hl,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hj,hg,rfl⟩ := he x hx
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)
  have ht := h.time501 hc
  have hp : 2^222 ≤ X b := (Nat.pow_le_pow_right (by decide : 0<2) (h.log_lower hc)).trans
    (Nat.pow_log_le_self _ (by unfold X;omega))
  rw [h.stop] at hd
  unfold T at ht
  omega

theorem seven_sizes (hc : ¬(X n).Prime) : 7 ≤ (sizes b n).card := by
  have h6 := h.six_sizes hc
  by_contra! hh
  have he : (sizes b n).card=6 := by omega
  have hk := h.sizes_product hc
  rw [he] at hk
  obtain ⟨l,hw,hl,hv,hd⟩ := h.large_displacement hc
  have hm := hw.six_span hv he (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp hi).2) (by omega)
  omega

end Cycle
end ZeroSpacing

