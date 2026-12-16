import Pooled
namespace A270706.Average
open Finset Real Filter Smooth Curve
noncomputable section

def volume (D X B : ℕ) : ℝ := pool D X B * (8*(6*D:ℝ)^2)

lemma volume_pos {D : ℕ} (hd : 0 < D) (X B : ℕ) : 0 ≤ volume D X B := by
  exact mul_nonneg (pool_pos hd X B) (by positivity)

theorem pool_sharp {D d X B j : ℕ} {u E : Finset ℕ} (h : ∀ n ∈ E, window n X D)
    (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (hu : Icc 1 B ⊆ u) :
    (∑ n ∈ E, longRows n d j u)^2 ≤ volume D X B * E.card := by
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
  rw [he,←sq_abs,volume,mul_assoc (pool ..)]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [originX,zero_mul,zero_add]
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (pool_bound hd hb hj 0)

theorem average_discrepancy {E : Finset ℕ} {D X K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hx : X ≤ D) (hb : 0 < B)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D) :
    ∑ n ∈ E, |half n X - X*lead D u n| ≤
      480 * (2*Real.sqrt (volume D X B * E.card) + E.card*(8*K*penalty K)) := by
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
  exact add_le_add (to_abs (volume_pos hd0 X B) (fun s hs =>
    pool_sharp (fun n hn => h n (hs hn)) hd hb hj hu)) le_rfl
lemma half_le {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
     : half n X ≤ (score n:ℝ)/2 + Smooth.loss X L := by
  have hs : side 1 X ⊆ center X := subset_union_left
  have hh : ∑ x ∈ side 1 X, total (shift n x).toNat ≤ plainSum n X := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro x hx _
    have h := (mem_filter.mp (center_active hn hx)).2.2
    have := shift_mod n x
    rw [←half_card (show (shift n x).toNat % 8 = 1 by omega)]
    positivity
  have hs := score_subset (center_active hn)
  rw [sum_sub_distrib] at hs
  have hax := center_axis hn hl hL
  have hb := hh.trans (show plainSum n X ≤ score n + 6*((X/L:ℕ)+1:ℤ) by unfold plainSum;omega)
  have hb' := Int.cast_le (R := ℝ) |>.mpr hb
  rw [side,pointsIn_sum] at hb'
  simp only [start,if_true,zero_add,Int.cast_sum] at hb'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hb'
  unfold half Smooth.loss remN
  linarith

theorem sparse {E : Finset ℕ} {D X L K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hn : ∀ n ∈ E, 3*X^4 ≤ n)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hx : X ≤ D) (hb : 0 < B)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    {g : ℝ} (hg : 0 < g) (hf : ∀ n ∈ E, (score n:ℝ) ≤ g) (hm : ∀ n ∈ E, g + debit X L K ≤ X*lead D u n) :
    E.card*g^2 ≤ 1920^2 * volume D X B := by
  have hc := volume_pos (show 0 < D by omega) X B
  rcases E.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  have he' : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hh := average_discrepancy h hx hb hu hv hk hK
  have hp := sum_le_sum (s := E) (f := fun _ => g/2 + 3840*K*penalty K)
    (g := fun n => |half n X - X*lead D u n|) (by
      intro n hn'
      have h₁ := hm n hn'
      unfold debit at h₁
      linarith [half_le (hn n hn') hl hL,hf n hn',neg_le_abs (half n X - X*lead D u n)])
  rw [sum_const,nsmul_eq_mul] at hp
  have hv' : E.card*g ≤ 1920*Real.sqrt (volume D X B*E.card) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right _ he'
  linarith

end
end A270706.Average
