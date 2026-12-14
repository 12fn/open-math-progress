import J90
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem sum_hits (hy : 0 < Y) (hn : X ≤ N) (hu : 2*N+3*Y ≤ 3*X) :
    ∑ q ∈ groups N Y, (hits Y (q*Y) M).card ≤ (goodTotals X M).card*4 := by
  rw [← Finset.card_sigma,← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun z => (z.1*Y+z.2,(z.1*Y+z.2)/Y-z.1))
  · rintro ⟨q,t⟩ h
    change Sigma.mk q t ∈ (groups N Y).sigma (fun q => hits Y (q*Y) M) at h
    rw [mem_sigma] at h
    obtain ⟨hq,ht⟩ := h
    have hh := (group_spec hy).mp hq
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    have he := mem_Ioc.mp ht
    dsimp only at hh he hm
    have ha : (q*Y+t)/Y < q+4 := (Nat.div_lt_iff_lt_mul hy).mpr (by rw [add_mul];omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp;omega),hm⟩,
      mem_range.mpr (by dsimp;omega)⟩
  · rintro ⟨q,t⟩ _ ⟨p,u⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨he,he'⟩ := he
    have ha : q ≤ (q*Y+t)/Y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
    have hb : p ≤ (p*Y+u)/Y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
    rw [he] at ha he'
    have : p=q := by omega
    subst p
    rw [show u=t by omega]

theorem global_count (hj : 0 < J) (hh : 0 < H) (hu : 2*(J*H) ≤ N)
    (hk : 160*rank (order (J*H))^2 ≤ order (J*H))
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X)
    (hf : 2^128*fee (J*H) M*H ≤ J*H)
    (hc : 2*N ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^126*ratio (J*H)*(goodTotals X M).card := by
  have hy : 0 < J*H := by positivity
  have hp : 0 < N := by omega
  have ht := sum_le_sum (s:=groups N (J*H)) fun q _ => local_loss hp hj hh hu hk he q M
  rw [← sum_mul,← batch_total hp hj hh,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at ht
  have hw := Nat.mul_le_mul_left (ratio (J*H)) (sum_hits (M:=M) hy hn hx)
  have hg := group_count (show J*H ≤ N by omega)
  have ha := Nat.mul_le_mul_left (groups N (J*H)).card hf
  linarith only [ht,hw,hg,ha,hc,hn,Nat.zero_le N]

end
end A239428.Asymmetric
