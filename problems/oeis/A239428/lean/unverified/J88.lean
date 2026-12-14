import J87
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def fee (Y M : ℕ) := 128*(order Y)^2*(M+rank (order Y))

def ratio (Y : ℕ) := 2^40 * order Y * rank (order Y)^2

theorem select_many (hy : 0 < Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (ha : fee Y M < A.card) :
    ∃ U ⊆ A, U.card = rank (order Y) ∧ ∃ V ⊆ hits Y d M,
      (∀ t ∈ V, U ⊆ witnesses A Y t) ∧
      (enters Y).card^(rank (order Y)+1) ≤
        4*(8*(hits Y d M).card)^rank (order Y)*V.card := by
  have hb : 0 < (enters Y).card := Nat.pos_of_mul_pos_left (hy.trans_le he)
  have hs := retained hy hc M
  have ht : (hits Y d M).card ≤ 2*Y :=
    (card_le_card (show hits Y d M ⊆ Ioc Y (3*Y) from filter_subset ..)).trans
      (by rw [Nat.card_Ioc];omega)
  unfold fee at ha
  apply rectangle (R:=witnesses A Y) (fun _ _ => filter_subset ..) _ _ (by omega) hb
  · linarith only [hs,Nat.mul_le_mul_right (enters Y).card ha.le,Nat.mul_le_mul_right M he,
      Nat.zero_le (Y*M),Nat.zero_le ((order Y)^2*rank (order Y)*(enters Y).card)]
  · linarith only [Nat.mul_le_mul_right (enters Y).card ha.le,
      Nat.mul_le_mul_right (rank (order Y)) ht,Nat.mul_le_mul_right (rank (order Y)) he,
      Nat.zero_le ((order Y)^2*M*(enters Y).card)]

theorem limit (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (ha : fee Y M < A.card) :
    Y ≤ ratio Y*(hits Y d M).card := by
  obtain ⟨U,hu,h₀,V,hv,h,h₁⟩ := select_many hy he hc ha
  obtain ⟨hz,hz',hx⟩ := scale_window hy hk
  obtain ⟨h₃,h₄,h₅⟩ := allowed_size hy hk
  have h₂ := many_residues h₃ hz hz' (by rw [h₀];exact rank_pos _)
    (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₀])
    (fun x hx => ((hc _ (hu hx)).1.trans (by omega : Y ≤ 2*Y)))
    (hv.trans (filter_subset ..)) (fun t ht x hx => (mem_filter.mp (h t ht hx)).2)
  rw [h₀] at h₂
  have ht := compression hy hk he h₁ (scale_logs hk).2 h₂
  rw [Coarse.base_eight] at ht
  have hh : (Y:ℝ) ≤ 2^40*order Y*(rank (order Y):ℝ)^2*(hits Y d M).card := by
    linarith only [ht,show 0 ≤ (Y:ℝ) by positivity]
  unfold ratio
  exact_mod_cast hh

end
end A239428.Asymmetric
