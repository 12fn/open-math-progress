import Collide
namespace A270706.Smooth
open Finset Real
noncomputable section

def longRows (n d j : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 d \ u, row n d j 0 q

def cost (D X B : ℕ) : ℝ := budget D X B * (8*(6*D:ℝ)^2)

lemma cost_pos {D : ℕ} (hd : 0 < D) (X B : ℕ) : 0 ≤ cost D X B := by
  exact mul_nonneg (budget_pos hd X B) (by positivity)

theorem sharp {D d X B j : ℕ} {u E : Finset ℕ} (h : ∀ n ∈ E, window n X D)
    (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (hu : Icc 1 B ⊆ u) :
    (∑ n ∈ E, longRows n d j u)^2 ≤ cost D X B * E.card := by
  obtain ⟨hd1,hd2⟩ := mem_Ico.mp hd
  have hd0 : 0 < D := by omega
  have hw : Within E 0 ((6*D)^2) := by
    intro n hn
    have hh := (h n hn).2.2
    constructor <;> nlinarith
  let v := Icc 1 d \ u
  let J := v.sigma nums
  have hv {q : ℕ} (hq : q ∈ v) : q ∈ Icc 1 d ∧ B < q :=
    ⟨(mem_sdiff.mp hq).1,lt_of_not_ge fun he => (mem_sdiff.mp hq).2
      (hu (mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hq).1).1,he⟩))⟩
  have hJ : J ⊆ band 1 B d := by
    intro w hw'
    obtain ⟨hq,hi⟩ := mem_sigma.mp hw'
    exact mem_band.mpr ⟨mem_sigma.mpr ⟨mem_den.mpr
      ⟨(mem_Icc.mp (hv hq).1),Nat.coprime_one_right _⟩,hi⟩,(hv hq).2⟩
  let A := E.image (offset 0)
  have he : (∑ n ∈ E, longRows n d j u) =
      (oscillation 1 d j (originX 0 j) 0 J A).re := by
    unfold oscillation A
    simp_rw [sum_image hw.inj,mul_sum]
    rw [sum_comm (s := J),Complex.re_sum]
    apply sum_congr rfl
    intro n hn
    rw [show J = v.sigma nums from rfl,sum_sigma,Complex.re_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [Complex.re_sum]
    exact one_row (hw n hn).1.le (lt_of_le_of_lt hb (hv hq).2) d j 0
  have hh := spectral_bound (by positivity : 0 < (6*D)^2)
    (show d^2 ≤ (6*D)^2 by gcongr) hw.sub
    (show J ⊆ freqs 1 d from fun w hw' => (mem_band.mp (hJ hw')).1)
    (coeff 1 d j (originX 0 j) 0)
  rw [show A.card = E.card from card_image_of_injOn hw.inj,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_ofNat] at hh
  rw [he,←sq_abs,cost,mul_assoc (budget ..)]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [originX,zero_mul,zero_add]
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (energy hd hb hj 0)

lemma to_abs {E : Finset ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ⊆ E, (∑ n ∈ s, f n)^2 ≤ C*s.card) :
    ∑ n ∈ E, |f n| ≤ 2 * Real.sqrt (C*E.card) := by
  have ha (s : Finset ℕ) (hs : s ⊆ E) : |∑ n ∈ s, f n| ≤ Real.sqrt (C*E.card) := by
    rw [←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact (h s hs).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hs) hc)
  rw [←sum_filter_add_sum_filter_not E (fun n => 0 ≤ f n),two_mul]
  apply add_le_add
  · rw [sum_congr rfl (fun n hn => abs_of_nonneg (mem_filter.mp hn).2 :
      ∀ n ∈ E.filter (fun n => 0 ≤ f n), |f n| = f n)]
    exact (le_abs_self _).trans (ha _ (filter_subset ..))
  · rw [sum_congr rfl (fun n hn => abs_of_neg (lt_of_not_ge (mem_filter.mp hn).2) :
      ∀ n ∈ E.filter (fun n => ¬ 0 ≤ f n), |f n| = -f n),sum_neg_distrib]
    exact (neg_le_abs _).trans (ha _ (filter_subset ..))

end
end A270706.Smooth
