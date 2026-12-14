import Exception
namespace A270706
open Finset
noncomputable section

def hit (P A Y j x d : ℕ) : ℝ := if (d:ℤ) ∣ term P A Y j x then 1 else 0

lemma hits {P A Y x d N D : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N) (hd : D < d) (hc : d.Coprime P) :
    (∑ j ∈ E, hit P A Y j x d) ≤ 3*(N:ℝ)/D := by
  unfold hit
  rw [sum_boole]
  set s := E.filter (fun j => (d:ℤ) ∣ term P A Y j x)
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hs : s ⊆ (range (N+1)).filter (fun j => j ≡ a [MOD d]) := by
    intro j hj
    have hh := (mem_Icc.mp (hE (mem_filter.mp hj).1)).2
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [Nat.modEq_iff_dvd]
    have h := Int.dvd_sub (mem_filter.mp ha).2 (mem_filter.mp hj).2
    convert h using 1
    unfold term
    push_cast
    ring
  have hh := card_le_card hs
  rw [progression_card _ _ _ (by omega)] at hh
  have ht : s.card ≤ (N+1)/d+1 := by split at hh <;> omega
  have hb : s.card*D ≤ 3*N := by
    have hk := Nat.div_mul_le_self (N+1) d
    nlinarith [Nat.mul_le_mul_right D ht, Nat.mul_le_mul_left ((N+1)/d) hd.le]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hb

lemma den_mono {D T P : ℕ} (ht : D ≤ T) : denoms P D ⊆ denoms P T := by
  intro q hq
  obtain ⟨⟨hq0,hqD⟩,hc⟩ := mem_den.mp hq
  exact mem_den.mpr ⟨⟨hq0,hqD.trans ht⟩,hc⟩


lemma wave_change {P A Y j x D H T : ℕ} (ht : D ≤ T) (ht' : T ≤ D+H)
    (hz : divisorWave P T (term P A Y j x) = 0) :
    ‖(divisorWave P D (term P A Y j x) : ℂ)‖ ≤
      ∑ d ∈ denoms P (D+H) \ denoms P D, hit P A Y j x d := by
  let m := term P A Y j x
  have he : ∑ d ∈ denoms P T \ denoms P D, (if (d:ℤ) ∣ m then chi d else 0) =
      -divisorWave P D m := by
    rw [sum_sdiff_eq_sub (den_mono ht)]
    change divisorWave P T m - divisorWave P D m = _
    rw [show divisorWave P T m = 0 from hz,zero_sub]
  rw [←norm_neg,←Int.cast_neg,←he,Int.cast_sum]
  apply (norm_sum_le _ _).trans
  have hs : denoms P T \ denoms P D ⊆ denoms P (D+H) \ denoms P D :=
    fun _ h => mem_sdiff.mpr ⟨den_mono ht' (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; unfold hit; split <;> norm_num))
  apply sum_le_sum
  intro d _
  unfold hit
  by_cases h : (d:ℤ) ∣ m
  · simp only [if_pos h,show term P A Y j x = m from rfl]
    simpa only [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] using
      (show ‖(chi d:ℂ)‖ ≤ 1 by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]; exact chi_abs d)
  · simp [show term P A Y j x = m from rfl,h]


theorem block_change {P A Y D H X N : ℕ} {E : Finset ℕ} {T : ℕ → ℕ}
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N)
    (ht : ∀ j ∈ E, D ≤ T j ∧ T j ≤ D+H)
    (hz : ∀ j ∈ E, ∀ x ∈ range X, divisorWave P (T j) (term P A Y j x) = 0) :
    ‖block P D X A Y E‖ ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
  let s := denoms P (D+H) \ denoms P D
  have hs (d) (hd : d ∈ s) : D < d ∧ d ≤ D+H ∧ d.Coprime P := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hd
    rw [mem_den] at h1 h2
    exact ⟨lt_of_not_ge fun h => h2 ⟨⟨h1.1.1,h⟩,h1.2⟩,h1.1.2,h1.2⟩
  have hk : s.card ≤ H := by
    have hi : s ⊆ Ioc D (D+H) := fun d hd => mem_Ioc.mpr ⟨(hs d hd).1,(hs d hd).2.1⟩
    simpa using card_le_card hi
  calc
    _ ≤ ∑ j ∈ E, ∑ x ∈ range X, ∑ d ∈ s, hit P A Y j x d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
        (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_))
      exact wave_change (ht j hj).1 (ht j hj).2 (hz j hj x hx)
    _ ≤ ∑ _x ∈ range X, ∑ _d ∈ s, 3*(N:ℝ)/D := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun d hd => hits hE hD hN (hs d hd).1 (hs d hd).2.2
    _ ≤ _ := by
      rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc]
      gcongr


lemma deduce_rare {P D N H X A Y : ℕ} {w δ : ℝ} {E : Finset ℕ} {T : ℕ → ℕ}
    (hw : 0 < w)
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N)
    (hx : 0 < X)
    (ht : ∀ j ∈ E, D ≤ T j ∧ T j ≤ D+H)
    (hz : ∀ j ∈ E, ∀ x ∈ range X, divisorWave P (T j) (term P A Y j x) = 0)
    (hh : 6*(H:ℝ) ≤ δ*w*D)
    (hr : ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N) :
    (E.card:ℝ) ≤ δ*N := by
  by_contra! he
  refine he.not_ge (hr ((block_change hE hD hN ht hz).trans ?_))
  have h : (0:ℝ)<D := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right he.le (show 0 ≤ w*D by positivity)]


end
end A270706
