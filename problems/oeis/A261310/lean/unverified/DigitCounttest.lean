import DigitSpan
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem vector_card {S F : Finset ℕ} {m s : ℕ} (hm : 1 ≤ m)
    (hf : F.card ≤ s) (v : ℕ → ℕ → ℕ)
    (hb : ∀ i ∈ S, ∀ p ∈ F, v i p < m)
    (hu : ∀ i ∈ S, ∀ j ∈ S, (∀ p ∈ F, v i p = v j p) → i=j) :
    S.card ≤ m^s := by
  let c : S → (F → Fin m) := fun i p => ⟨v i.val p.val,hb _ i.property _ p.property⟩
  have hi : Function.Injective c := by
    intro i j h
    apply Subtype.ext
    apply hu _ i.property _ j.property
    exact fun p hp => congrArg Fin.val (congrFun h ⟨p,hp⟩)
  have hh := Fintype.card_le_of_injective c hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hh
  exact hh.trans (Nat.pow_le_pow_right hm hf)

variable {b n D R H s i : ℕ}

theorem digit_large_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).filter (fun i => D*R^s < g i)).card ≤ H^s := by
  have hp : 0 < R := Nat.pos_of_ne_zero fun hv => by
    rw [hv,zero_pow (by omega : H ≠ 0)] at hr;omega
  apply vector_card hh hb (fun i p => blockDigit R p (g i))
  · intro i hi p h
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (base_small (mem_filter.mp hi).1 h hd hh hr)
  · intro i hi j hj he
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have h₁ := (mem_sdiff.mp hi).1
    have h₂ := (mem_sdiff.mp (mem_filter.mp hj).1).1
    by_contra hn
    have ha := span_gcd hs hd h₁ h₂ hn
    have hv := digit_dvd (R:=R) (j:=j) h₁ he
    have hh := Nat.gcd_pos_of_pos_left (g j) (g_positive i)
    exact not_le_of_gt hg ((Nat.le_of_dvd (Nat.mul_pos hh period_pos) hv).trans
      (Nat.mul_le_mul ha (period_limit hp hb)))


theorem same_factors {j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (he : ∀ p ∈ bases b n, (g i).factorization p = (g j).factorization p) :
    g i = g j := by
  have hh : ∀ p ∈ bases b n, blockDigit 1 p (g i) = blockDigit 1 p (g j) := by
    intro p hp;unfold blockDigit;rw [he p hp]
  have ha := digit_dvd (R:=1) (j:=j) hi hh
  have hc := digit_dvd (R:=1) (j:=i) hj (fun p hp => (hh p hp).symm)
  have hu : periodMass (bases b n) (fun _ => 1) = 1 := by
    simp [periodMass]
  rw [hu,mul_one] at ha hc
  exact Nat.dvd_antisymm (ha.trans (Nat.gcd_dvd_right _ _)) (hc.trans (Nat.gcd_dvd_right _ _))

theorem size_kinds (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).image g).card ≤ (H*R)^s := by
  have hp : 0 < R := Nat.pos_of_ne_zero fun hv => by
    rw [hv,zero_pow (by omega : H ≠ 0)] at hr;omega
  apply vector_card (Nat.mul_pos hh hp) hb (fun i p => i.factorization p)
  · intro u hu p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hv : radix R p ≤ R := Nat.log_lt_self p hp.ne'
    exact (base_small hi h hd hh hr).trans_le (Nat.mul_le_mul_left _ hv)
  · intro u hu v hv he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact same_factors (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 he

end ZeroSpacing

