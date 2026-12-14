import Core

namespace ArchimedesCount

theorem alpha_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem alpha_irrational : Irrational α := by
  rintro ⟨q,hq⟩
  have hqpos : 0 ≤ q := Rat.cast_nonneg.mp (hq.trans_ge alpha_pos.le)
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hqpos)
  have hn : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast hnum
  rw [Rat.cast_def] at hq
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hl : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have he : (q.den:ℝ)*Real.log 10 = (q.num.toNat:ℝ)*Real.log 4 := by
    change (q.num:ℝ)/(q.den:ℝ) = Real.log 10 / Real.log 4 at hq
    rw [div_eq_div_iff hd hl] at hq
    rw [hn]
    linarith
  have hp := congrArg Real.exp he
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)] at hp
  have hnat : (10:ℕ)^q.den = 4^q.num.toNat := by exact_mod_cast hp
  have hdiv : 5 ∣ (10:ℕ)^q.den := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self _ q.den_ne_zero)
  rw [hnat] at hdiv
  exact (by decide : ¬ 5 ∣ 4) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdiv)

theorem visit_open_interval (N : ℕ) (t l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) :
    ∃ n ≥ N, Int.fract ((n:ℝ)*α+t) ∈ Set.Ioo l u := by
  let T := AddCircle (1:ℝ)
  let φ : ℝ → T := fun x => (x : AddCircle (1:ℝ))
  have hD : DenseRange (fun m : ℕ => m • φ α) := denseRange_zsmul_iff_nsmul.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using alpha_irrational))
  let e := Homeomorph.addRight (φ ((N:ℝ)*α+t))
  have hT := e.surjective.denseRange.comp hD e.continuous
  have hopen : IsOpen (φ '' Set.Ioo l u) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨m,x,hx,he⟩ := hT.exists_mem_open hopen ((Set.nonempty_Ioo.mpr hlu).image φ)
  refine ⟨m+N, by omega, ?_⟩
  have heq : φ x = φ ((↑(m+N:ℕ):ℝ)*α+t) := by
    change φ x = m • φ α + φ ((N:ℝ)*α+t) at he
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add] at he
    convert he using 2 <;> push_cast <;> simp [φ,nsmul_eq_mul] <;> ring
  let y := ((m+N:ℕ):ℝ)*α+t
  have hxy : φ x = φ (Int.fract y) := heq.trans (AddCircle.coe_fract y).symm
  have hx0 : x ∈ Set.Ico 0 (0+(1:ℝ)) := ⟨hl.trans hx.1.le, by simpa using hx.2.trans_le hu⟩
  have hy0 : Int.fract y ∈ Set.Ico 0 (0+(1:ℝ)) :=
    ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one y⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx0 hy0).mp hxy ▸ hx

end ArchimedesCount
