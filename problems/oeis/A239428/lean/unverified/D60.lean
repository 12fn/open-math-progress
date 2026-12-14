import D59
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Sift OMA.S_oeis_a239428

theorem large_gate {H Y N : ℕ} (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime)
    (hH : 0 < H) (hy : 2*H+8 ≤ Y) (hn : N = Y^200)
    (hm : (N:ℝ)/2 ≤ (enters N).card * log N ^ 2) :
    ∃ A : Finset ℕ, ∃ v ≤ 2*H+1, Gate A N Y v ∧
      (1/(160000*(H:ℝ)))*N ≤ A.card * log Y ^ 2 := by
  let J := Icc 1 H ×ˢ (univ : Finset Bool)
  let C := fun z : ℕ × Bool => (enters N).filter (gateAt z.1 z.2)
  have hY : Y ≤ N := hn.symm ▸ Nat.le_self_pow (by decide) Y
  have hj : J.card = H*2 := by simp [J,Nat.card_Icc]
  have hs : enters N ⊆ J.biUnion C := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_of_gap (by omega) hh hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (enters N).card ≤ ∑ z ∈ J, (C z).card :=
    (card_le_card hs).trans card_biUnion_le
  obtain ⟨z,hz,hmx⟩ := exists_max_image J (fun z => (C z).card)
    (card_pos.mp (by rw [hj];omega))
  have ht := hc.trans (sum_le_card_nsmul J _ _ hmx)
  rw [smul_eq_mul,hj] at ht
  have hj' := mem_Icc.mp (mem_product.mp hz).1
  refine ⟨C z,offset z.1 z.2,by unfold offset;split <;> omega,
    ⟨(filter_subset ..).trans (filter_subset ..),hY,by unfold offset;split <;> omega,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info (by omega) hx
    exact ⟨he.2.2.2,affine (by omega) hg⟩
  · have he : ((enters N).card:ℝ) ≤ (H:ℝ)*2*(C z).card := by exact_mod_cast ht
    have hl : log N = 200*log Y := by rw [hn,Nat.cast_pow,Real.log_pow]; norm_num
    rw [hl] at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_le_mul_of_nonneg_right he (sq_nonneg (log Y))]

theorem eventual_gate (hh : ¬Sift.Runs) :
    ∃ (H : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ A : Finset ℕ, ∃ v ≤ H, Gate A (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ A.card * log Y ^ 2 := by
  unfold Sift.Runs at hh
  push Not at hh
  obtain ⟨H,hH⟩ := hh
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hH 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  refine ⟨2*H+1,1/(160000*(H:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*H+8),
    (tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually enter_many] with Y hy he
  exact large_gate hH hp hy rfl he

end

end A239428.Spectrum
