import PayLarge
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {k : ℕ}

theorem Cycle.paid_expense (h : Cycle b n) (hs : S ⊆ bases b n) (ha : S.card ≤ 3)
    (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hk : 1 ≤ k) (hb : D ≤ 2^k) (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i)) :
    ∃ U : Finset ℕ, U.card ≤ 2*E.card+4+3*H ∧
      expense U b n ≤ (31+3*(1+3*(k+2))^2+3*k*R)*D := by
  let V := cleanTimes b n D S E
  let F := V.filter (fun i => D*R < g i)
  let L := V.filter (fun i => D*2 < g i)
  let U := omissions b n D S E ∪ F
  let W := events b n \ U
  have h1 : F.card ≤ 3*H := by
    have hh' := h.paid_large hs (s:=1) ha ht hd hh hr hf
    rw [pow_one,pow_one] at hh'
    exact hh'.trans (Nat.mul_le_mul_right H ha)
  have h2 : L.card ≤ 3*k := by
    have hh' := h.paid_large hs (s:=1) ha ht hd hk hb hf
    rw [pow_one,pow_one] at hh'
    exact hh'.trans (Nat.mul_le_mul_right k ha)
  refine ⟨U,?_,?_⟩
  · have := card_union_le (omissions b n D S E) F
    have := omissions_card (E:=E) hs ht
    unfold U
    omega
  have hw : W ⊆ V := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi,fun h => hj (mem_union_left _ h)⟩
  have h3 : ∑ i ∈ W ∩ L, g i ≤ 3*k*(D*R) := by
    apply le_trans (b:=∑ _i ∈ W ∩ L, D*R)
    · apply sum_le_sum
      intro i hi
      have hw' := (mem_inter.mp hi).1
      by_contra! h
      exact (mem_sdiff.mp hw').2 (mem_union_right _ (mem_filter.mpr ⟨hw hw',h⟩))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans h2)
  have h4 := h.paid_low ha ht hb hf (W:=W \ L) (sdiff_subset.trans hw) (by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => hj (mem_filter.mpr ⟨hw hi,h⟩))
  unfold T at ht
  unfold expense
  rw [kept_complement]
  change 20+11*(n-(b+1))+∑ i ∈ W, g i ≤ _
  rw [←sum_inter_add_sum_sdiff W L g]
  linarith only [hd,ht,h3,h4]

theorem Cycle.paid_drop (h : Cycle b n) (hs : S ⊆ bases b n) (ha : S.card ≤ 3)
    (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hk : 1 ≤ k) (hb : D ≤ 2^k) (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i)) :
    X b < 2^(5*(max (2*E.card+4+3*H).sqrt 2+1)+1)*
      ((31+3*(1+3*(k+2))^2+3*k*R)*D) := by
  obtain ⟨U,hu,hv⟩ := h.paid_expense hs ha ht hd hh hr hk hb hf
  have := Nat.sqrt_le_sqrt hu
  exact (h.precise_drop U).trans_le
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hv)
end ZeroSpacing

