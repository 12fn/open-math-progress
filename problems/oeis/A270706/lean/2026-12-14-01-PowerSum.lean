import Power
namespace A270706.Pocket
open Finset Real Filter Smooth Curve
noncomputable section

def capacity (D X B : ℕ) : ℝ := power D X B * (8*(6*D:ℝ)^2)

lemma capacity_pos {D : ℕ} (hd : 0 < D) (X : ℕ) {B : ℕ} (hb : 2 ≤ B) : 0 ≤ capacity D X B := by
  exact mul_nonneg (power_pos hd X hb) (by positivity)

theorem power_sharp {D d X B j : ℕ} {u E : Finset ℕ} (h : ∀ n ∈ E, window n X D)
    (hd : d ∈ mid D) (hb : 0 < B) (hS : Scope B X) (hj : j ≤ X) (hu : Icc 1 B ⊆ u) :
    (∑ n ∈ E, longRows n d j u)^2 ≤ capacity D X B * E.card := by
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
  rw [he,←sq_abs,capacity,mul_assoc (power ..)]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [originX,zero_mul,zero_add]
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (power_bound hd hb hj hS 0)

theorem gap {E : Finset ℕ} {D X K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hx : X ≤ D) (hb : 0 < B) (hS : Scope B X)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D) :
    ∑ n ∈ E, |half n X - X*lead D u n| ≤
      480 * (2*Real.sqrt (capacity D X B * E.card) + E.card*(8*K*penalty K)) := by
  have hd0 : 0 < D := by omega
  have hp := penalty_pos hk
  apply aggregate _ h (by positivity)
  intro d hd j hj
  have hsub := hv.trans (Icc_subset_Icc le_rfl (hK.trans (mem_Ico.mp hd).1))
  have hl (n : ℕ) : |rect n d j - j*lead D u n| ≤ |longRows n d j u| + 8*K*penalty K := by
    rw [rect,←sum_sdiff hsub,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add le_rfl (rect_low hd hj hx hv hk hK n))
  apply (sum_le_sum (s := E) fun n _ => hl n).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (to_abs (capacity_pos hd0 X hS.hb) (fun s hs =>
    power_sharp (fun n hn => h n (hs hn)) hd hb hS hj hu)) le_rfl

end
end A270706.Pocket
