import StageStep
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

def calm (n Z X : ℕ) (δ : ℝ) := ∀ a b : ℕ, Z≤a → b≤X →
  |∑ p ∈ (Ioc a b).filter Nat.Prime,stepB n p| ≤ δ

theorem calm.nn (hc : calm n Z X δ) : 0≤δ := by
  exact (abs_nonneg _).trans (hc Z X le_rfl le_rfl)

theorem calm.interval (hc : calm n Z X δ) (hu : D≤X) (i d : ℕ) :
    |∑ p ∈ (recent Z D d).filter (fun p => i*(d*p)≤D),stepB n p| ≤ δ := by
  let S := (recent Z D d).filter (fun p => i*(d*p)≤D)
  have hm (p : ℕ) : p∈S ↔ ((Z<p ∧ p≤D) ∧ p.Prime ∧ d∣stock (p-1)) ∧ i*(d*p)≤D := by
    simp only [S,mem_filter,recent,mem_Ioc]
  rcases S.eq_empty_or_nonempty with he|hne
  · change |∑ p ∈ S,stepB n p| ≤ δ
    simpa [he] using hc.nn
  have ha := (hm _).mp (min'_mem S hne)
  have hb := (hm _).mp (max'_mem S hne)
  have hl := ha.1.1.1
  have hr := hb.1.1.2
  have he : S = (Ioc (S.min' hne - 1) (S.max' hne)).filter Nat.Prime := by
    ext p
    conv => rhs; rw [mem_filter,mem_Ioc]
    constructor
    · intro hh
      have := S.min'_le p hh
      exact ⟨⟨by omega,S.le_max' p hh⟩,((hm p).mp hh).1.2.1⟩
    rintro ⟨⟨h₁,h₂⟩,hp⟩
    exact (hm _).mpr ⟨⟨⟨by omega,h₂.trans hr⟩,hp,ha.1.2.2.trans (stock_dvd (by omega))⟩,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)).trans hb.2⟩
  change |∑ p ∈ S,stepB n p| ≤ δ
  rw [he]
  exact hc _ _ (by omega) (hr.trans hu)

theorem series_expand (hd : 0<d) (hp : p.Prime) (D : ℕ) :
    series (D/(d*p)) =
      ∑ i ∈ Icc 1 D,if i*(d*p)≤D then kernelL i else 0 := by
  rw [series,← sum_filter]
  congr 1
  ext i
  have h := Nat.div_le_self D (d*p)
  simp only [mem_Icc,mem_filter,← Nat.le_div_iff_mul_le (Nat.mul_pos hd hp.pos)]
  omega

end
end A262954.Window
