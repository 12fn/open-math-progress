import NineScale
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


theorem cube_le_exp (hu : 18 ≤ u) : 12*(u+1)*u^2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ 2]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have h1 := Nat.mul_le_mul_right (u+1) (show (u+2)*(u+1) ≤ 2*u^2 by nlinarith)
    linarith only [h1]

theorem sum_cuts_product (he : E ⊆ events b n) : 2^E.card ≤ ∏ i ∈ E, g i := by
  have hv := prod_le_prod' (s:=E) (fun i hi => show 2 ≤ g i from (mem_events.mp (he hi)).2)
  rwa [prod_const] at hv

theorem heavy_cuts (he : CutCover b n E (B b)) : fast b n 12 ⊆ E := by
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨⟨hl,hr⟩,ha⟩ := mem_events.mp hi
  by_contra hv
  obtain ⟨m,hp,hm,hf⟩ := he i (i+1) hl (by omega) hr
    (fun j hu hv' => by rw [show j=i by omega];exact hv)
  have := Nat.le_of_dvd hp (hf i le_rfl (by omega) ha)
  omega

theorem cut_contains (he : CutCover b n E (B b)) : CutCover b n E (panel b 12) := by
  intro i j hi hj hl hf
  obtain ⟨m,hp,hm,hd⟩ := he i j hi hj hl hf
  exact ⟨m,hp,hm.trans (panel_fits b 12 (by decide)).1.le,hd⟩

theorem fast_product (he : CutCover b n E (B b)) (hm : 0 < (fast b n 12).card) :
    X b ^ (fast b n 12).card < (∏ i ∈ E, g i)^2 := by
  have hh (i : ℕ) (hi : i ∈ fast b n 12) : X b < (g i)^2 := by
    have hl := (mem_filter.mp hi).2
    have hv : 11*X b+10 < (B b+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
    exact (show X b < (B b+1)^2 by omega).trans_le (Nat.pow_le_pow_left (by omega) _)
  have h1 := prod_lt_prod_of_nonempty (fun _ _ => show 0 < X b by unfold X;omega)
    hh (card_pos.mp hm)
  rw [prod_const,←prod_pow] at h1
  have h2 : 0 < ∏ i ∈ E \ fast b n 12, g i := prod_pos fun i _ => g_positive i
  rw [←prod_sdiff (heavy_cuts he)]
  exact h1.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ h2) _)

end ZeroSpacing

