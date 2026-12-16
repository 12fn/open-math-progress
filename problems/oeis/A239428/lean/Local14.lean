import Local13
namespace A239428.Sift
open OMA.S_oeis_a239428
open Nat Finset Filter

def hits (b D M : ℕ) := (Ioc b (b+D)).filter (fun n => M < a n)

theorem average_windows {N D : ℕ} (hn : 0 < N) (hd : D ≤ N) (M : ℕ) :
    ∃ b ≥ N, (high N M).card * D ≤ 3*N*(hits b D M).card := by
  let I := Ioc N (4*N)
  let T := high N M ×ˢ Icc 1 D
  let f := fun z : ℕ × ℕ => z.1 - z.2
  have ht : Set.MapsTo f T I := by
    rintro ⟨n,j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have ha := mem_Ioc.mp (mem_filter.mp h₁).1
    have hb := mem_Icc.mp h₂
    change n-j ∈ I
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hc : I.card=3*N := by unfold I; rw [Nat.card_Ioc]; omega
  obtain ⟨b,hb,hm⟩ := exists_max_image I (fun b => (hits b D M).card)
    (card_pos.mp (by rw [hc];omega))
  refine ⟨b,(mem_Ioc.mp hb).1.le,?_⟩
  have he : T.card = (high N M).card * D := by simp [T,Nat.card_Icc]
  rw [← he,card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _i ∈ I, (hits b D M).card := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hm i hi)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨n,j⟩ h
        obtain ⟨h,he⟩ := mem_filter.mp h
        obtain ⟨h₁,h₂⟩ := mem_product.mp h
        have ha := mem_Ioc.mp (mem_filter.mp h₁).1
        have hb := mem_Icc.mp h₂
        change n-j=i at he
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,(mem_filter.mp h₁).2⟩
      · rintro ⟨n,j⟩ h ⟨m,k⟩ h' he
        obtain ⟨h,hf⟩ := mem_filter.mp h
        obtain ⟨h',hf'⟩ := mem_filter.mp h'
        have h₁ := mem_Icc.mp (mem_product.mp h).2
        have h₂ := mem_Icc.mp (mem_product.mp h').2
        have h₃ := mem_Ioc.mp (mem_filter.mp (mem_product.mp h).1).1
        change n-j=i at hf
        change m-k=i at hf'
        change n=m at he
        exact Prod.ext he (show j=k by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,hc]

theorem uniform_windows :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M D B : ℕ, ∃ b > B, δ*D ≤ ((hits b D M).card:ℝ) := by
  by_cases hh : Runs
  · refine ⟨1,one_pos,?_⟩
    intro M D B
    obtain ⟨b,hb,he⟩ := many_adjacent hh B D M
    refine ⟨b,hb,?_⟩
    rw [hits,filter_eq_self.mpr he,Nat.card_Ioc, Nat.add_sub_cancel_left,one_mul]
  obtain ⟨d,hd,hm⟩ := dense_of_no_runs hh
  refine ⟨d/3,by positivity,?_⟩
  intro M D B
  obtain ⟨Y,hY,hB,hD⟩ := ((hm M).and ((eventually_gt_atTop B).and
    (eventually_ge_atTop D))).exists
  have hn := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  obtain ⟨b,hb,hc⟩ := average_windows (by omega : 0 < Y^100) (hD.trans hn) M
  refine ⟨b,by omega,?_⟩
  have hc' : ((high (Y^100) M).card:ℝ) * D ≤ 3*(Y:ℝ)^100*(hits b D M).card :=
    by exact_mod_cast hc
  have h₀ : 0 < Y := by omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Y:ℝ)^100)
  linarith only [hc',mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg (α := ℝ) D)]
end A239428.Sift
