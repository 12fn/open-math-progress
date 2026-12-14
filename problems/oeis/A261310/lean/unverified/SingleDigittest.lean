import TrioLift
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H s i j : ℕ} {S F : Finset ℕ}

theorem small_period (hf : F ⊆ bases b n) (hr : 1 ≤ R) (hs : F.card ≤ s) :
    0 < periodMass F (fun _ => R) ∧ periodMass F (fun _ => R) ≤ R^s := by
  refine ⟨prod_pos (fun _ hp => pow_pos (bases_prime (hf hp)).1.pos _),?_⟩
  apply le_trans (b:=∏ _p ∈ F, R)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega : R ≠ 0)
  rw [prod_const];exact Nat.pow_le_pow_right hr hs

theorem digit_dvd_part (hf : F ⊆ bases b n) (hr : 1 ≤ R)
    (he : ∀ p ∈ F, blockDigit R p (g i) = blockDigit R p (g j))
    (hl : ∀ p ∉ F, (g i).factorization p ≤ (g j).factorization p) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass F (fun _ => R) := by
  have hg := (Nat.gcd_pos_of_pos_left (g j) (g_positive i)).ne'
  have hh := (small_period hf hr le_rfl).1.ne'
  apply (Nat.factorization_le_iff_dvd (g_positive i).ne' (mul_ne_zero hg hh)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_mul hg hh,Nat.factorization_gcd (g_positive i).ne' (g_positive j).ne',
    Finsupp.add_apply,Finsupp.inf_apply]
  by_cases hp : p ∈ F
  · apply (digit_order (R:=R) (p:=p) (a:=(g i).factorization p)
      (c:=(g j).factorization p) (he p hp)).trans
    apply Nat.add_le_add_left
    have hd : p^(Nat.log p R) ∣ periodMass F (fun _ => R) :=
      dvd_prod_of_mem (fun t => t^(Nat.log t R)) hp
    have hu := (Nat.factorization_le_iff_dvd
      (pow_ne_zero _ (bases_prime (hf hp)).1.ne_zero) hh).mpr hd
    simpa only [Nat.factorization_pow_self (bases_prime (hf hp)).1] using Finsupp.le_def.mp hu p
  · rw [min_eq_left (hl _ hp)];omega

theorem order_outside {p : ℕ} (ha : usesPrimes (insert p F) (g i))
    (hp : (g i).factorization p ≤ (g j).factorization p) :
    ∀ q ∉ F, (g i).factorization q ≤ (g j).factorization q := by
  intro q hq
  by_cases h : q=p
  · rwa [h]
  by_cases hv : q.Prime
  · have hh : ¬ q ∣ g i := fun hd => h ((mem_insert.mp (ha _ hv hd)).resolve_right hq)
    rw [Nat.factorization_eq_zero_of_not_dvd hh]; omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hv];omega


theorem fewer_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hf : F ⊆ bases b n) (hb : F.card ≤ s+1)
    (hS : ∀ i ∈ S, i ∈ regularTimes b n D ∧ usesPrimes F (g i) ∧ D*R^s < g i) :
    S.card ≤ H^s := by
  have hp : 1 ≤ R := by
    by_contra! h
    rw [show R=0 by omega,zero_pow (by omega : H ≠ 0)] at hr
    omega
  obtain ⟨p,hp'⟩ : ∃ p, (F.erase p).card ≤ s := by
    by_cases he : F.Nonempty
    · obtain ⟨p,hp'⟩ := he
      exact ⟨p,by rw [card_erase_of_mem hp'];omega⟩
    exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp he]⟩
  have hu := (erase_subset p F).trans hf
  have hk {a : ℕ} (ha : a ∈ S) : a ∈ events b n := (mem_sdiff.mp (hS a ha).1).1
  have key {a b' : ℕ} (ha : a ∈ S) (hb' : b' ∈ S) (hne : a ≠ b')
      (he : ∀ q ∈ F.erase p, blockDigit R q (g a) = blockDigit R q (g b'))
      (hl : (g a).factorization p ≤ (g b').factorization p) : False := by
    have hv : usesPrimes (insert p (F.erase p)) (g a) := by
      intro q hq hd
      have h' := (hS a ha).2.1 q hq hd
      by_cases he' : q=p
      · simp [he']
      exact mem_insert_of_mem (mem_erase.mpr ⟨he',h'⟩)
    have hd' := digit_dvd_part hu hp he (order_outside hv hl)
    have hh' := small_period hu hp hp'
    have ha' := span_gcd hs hd (hk ha) (hk hb') hne
    exact not_le_of_gt (hS a ha).2.2 ((Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (g_positive a)) hh'.1) hd').trans
      (Nat.mul_le_mul ha' hh'.2))
  apply vector_card hh hp' (fun i p => blockDigit R p (g i))
  · intro i hi q hq
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (base_small (hS i hi).1 (hu hq) hd hh hr)
  intro i hi j hj he
  by_contra hne
  rcases le_total ((g i).factorization p) ((g j).factorization p) with h|h
  · exact key hi hj hne he h
  · exact key hj hi (Ne.symm hne) (fun q hq => (he q hq).symm) h

end ZeroSpacing

